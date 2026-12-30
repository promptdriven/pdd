// Prompt: prompts/cli/verification-records.prompt.md

use crate::discovery::{
    contract_refs_from_text, discover_project, prompt_markdown_targets, DiscoveredProject,
    MatchedTest,
};
use crate::ownership::{explicit_code_owners, is_test_owned_path};
use pdd_infra::fs_safe::{
    open_options_nofollow, read_regular_bytes, sha256_lf, sha256_regular_file, ReadStatus,
    DEFAULT_MAX_FILE_BYTES,
};
use pdd_infra::git::git_exec;
use pdd_infra::path::{is_canonical_repo_path, sanitize_one_line};
use pdd_infra::project_ignore::ensure_project_ignore;
use pdd_infra::subprocess::write_stderr_safe;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use tempfile::NamedTempFile;

const SCHEMA_VERSION: u32 = 1;
const MAX_RECORD_BYTES: usize = 16 * 1024 * 1024;
type Hashes = BTreeMap<String, String>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum VerificationScope {
    Prompt,
    Code,
    Both,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
struct FileHashes {
    code_files: Hashes,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    config_files: Option<Hashes>,
    contracts: Hashes,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    dependency_prompts: Option<Hashes>,
    prompt_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    scenarios: Option<Hashes>,
    stories: Hashes,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    unowned_code: Option<Hashes>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
struct FailureCache {
    schema_version: u32,
    #[serde(default)]
    failures: BTreeMap<String, BTreeSet<VerificationScope>>,
}

const FAILURE_CACHE_PATH: &str = ".pdd/cache/verification-failures.json";
const FAILURE_LOCK_PATH: &str = ".pdd/cache/verification-failures.lock";
const TEST_CACHE_STORIES_PATH: &str = ".pdd/cache/test/stories.json";
const TEST_CACHE_LASTFAILED_PATH: &str = ".pdd/cache/test/lastfailed.json";
const MAX_TEST_CACHE_BYTES: u64 = 1024 * 1024;

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
struct Snapshot {
    #[serde(flatten)]
    hashes: FileHashes,
    verification_scope: VerificationScope,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
struct Record {
    #[serde(skip_serializing_if = "Option::is_none")]
    code_verification: Option<Snapshot>,
    prompt: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    prompt_verification: Option<Snapshot>,
    schema_version: u32,
}

#[derive(Clone, Debug, Serialize)]
pub struct StalenessWarning {
    prompt: String,
    kind: &'static str,
    paths: Vec<String>,
    message: &'static str,
}

fn repo_path(path: &str) -> bool {
    is_canonical_repo_path(path)
        && (!cfg!(windows)
            || !path
                .split('/')
                .any(|part| part.contains(':') || part.ends_with(['.', ' '])))
}

fn record_path(prompt: &str) -> Option<String> {
    if !repo_path(prompt) {
        return None;
    }
    let stem = prompt.strip_suffix(".prompt.md")?;
    Some(format!(".pdd/records/{stem}.json"))
}

pub(crate) fn read(root: &Path, path: &str) -> Option<Vec<u8>> {
    if !repo_path(path) {
        return None;
    }
    match read_regular_bytes(root, path, DEFAULT_MAX_FILE_BYTES, false) {
        ReadStatus::Ok(bytes) => Some(bytes),
        _ => None,
    }
}

fn read_record(root: &Path, path: &str, prompt: &str) -> io::Result<Option<Record>> {
    match metadata_path(root, path, false) {
        Ok(_) => {}
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(err),
    }
    let bytes = match read_regular_bytes(root, path, MAX_RECORD_BYTES, false) {
        ReadStatus::Ok(bytes) => bytes,
        ReadStatus::Missing => return Ok(None),
        _ => {
            return Err(io::Error::other(
                "could not read the existing verification record",
            ))
        }
    };
    if bytes
        .split(|byte| *byte == b'\n')
        .any(|line| line.starts_with(b"<<<<<<<"))
    {
        return Err(io::Error::other(
            "verification record has Git conflict markers",
        ));
    }
    let Ok(value) = serde_json::from_slice::<serde_json::Value>(&bytes) else {
        return Ok(None);
    };
    if value["schema_version"]
        .as_f64()
        .is_some_and(|version| version > f64::from(SCHEMA_VERSION))
    {
        return Err(io::Error::other(
            "verification record uses a newer schema version",
        ));
    }
    let Ok(record) = serde_json::from_value::<Record>(value) else {
        return Ok(None);
    };
    let valid_prompt = |snapshot: &Snapshot| {
        matches!(
            snapshot.verification_scope,
            VerificationScope::Prompt | VerificationScope::Both
        ) && snapshot.hashes.code_files.is_empty()
            && valid_hashes(&snapshot.hashes)
    };
    let valid_code = |snapshot: &Snapshot| {
        matches!(
            snapshot.verification_scope,
            VerificationScope::Code | VerificationScope::Both
        ) && valid_hashes(&snapshot.hashes)
    };
    Ok((record.schema_version == SCHEMA_VERSION
        && record.prompt == prompt
        && record.prompt_verification.as_ref().is_none_or(valid_prompt)
        && record.code_verification.as_ref().is_none_or(valid_code))
    .then_some(record))
}

fn valid_hashes(hashes: &FileHashes) -> bool {
    fn valid_digest(value: &str) -> bool {
        value.len() == 64
            && value
                .bytes()
                .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
    }

    valid_digest(&hashes.prompt_sha256)
        && [
            Some(&hashes.code_files),
            hashes.config_files.as_ref(),
            Some(&hashes.contracts),
            hashes.dependency_prompts.as_ref(),
            hashes.scenarios.as_ref(),
            Some(&hashes.stories),
            hashes.unowned_code.as_ref(),
        ]
        .into_iter()
        .flatten()
        .flatten()
        .all(|(path, hash)| repo_path(path) && valid_digest(hash))
}

#[derive(Debug, PartialEq, Eq)]
struct ScenarioInputs {
    prompts: BTreeSet<String>,
    sha256: String,
}

#[derive(Debug)]
pub struct VerificationRun {
    root: PathBuf,
    scenarios: BTreeMap<String, ScenarioInputs>,
    scenario_stories: BTreeMap<String, BTreeSet<String>>,
    prompts: BTreeMap<String, FileHashes>,
    required_scenarios: BTreeMap<String, BTreeSet<String>>,
    tracks_code: bool,
    exclude_fixture_projects: bool,
}

pub fn scenario_prompts(test: &MatchedTest) -> BTreeSet<String> {
    let mut prompts = BTreeSet::new();
    if let Some(doc) = test.doc() {
        for step in doc["steps"].as_array().into_iter().flatten() {
            if let Some(entry) = step["entry_path"]
                .as_str()
                .or_else(|| doc["entry_path"].as_str())
            {
                prompts.insert(entry.to_string());
            }
        }
    }
    prompts.retain(|path| record_path(path).is_some());
    prompts
}

fn related_stories<'a>(
    found: &'a DiscoveredProject,
    paths: &BTreeSet<String>,
) -> BTreeMap<String, BTreeSet<&'a str>> {
    let mut related = BTreeMap::<_, BTreeSet<_>>::new();
    if paths.is_empty() {
        return related;
    }
    for test in found.tests() {
        let Some(story) = test.story_path().filter(|_| test.problem().is_none()) else {
            continue;
        };
        for prompt in scenario_prompts(test).intersection(paths) {
            related.entry(prompt.clone()).or_default().insert(story);
        }
    }
    related
}

fn code_candidates(visible: &[String]) -> Vec<String> {
    visible
        .iter()
        .filter(|p| {
            !p.starts_with(".pdd/")
                && !p.ends_with(".prompt.md")
                && !is_test_owned_path(p)
                && !crate::discovery::is_story_path(p)
        })
        .cloned()
        .collect()
}

/// Per-file membership for local execution. Never read a team verdict as a grant.
pub(crate) fn jit_files(
    found: &DiscoveredProject,
    owner: &str,
) -> (BTreeSet<String>, BTreeSet<String>, BTreeSet<String>) {
    let paths = BTreeSet::from([owner.to_owned()]);
    let related = related_stories(found, &paths);
    let mut stories: BTreeSet<_> = related
        .get(owner)
        .into_iter()
        .flatten()
        .map(|s| s.to_string())
        .collect();
    for test in found.tests() {
        if test.story_paths().iter().any(|s| stories.contains(s))
            || scenario_prompts(test).contains(owner)
        {
            stories.insert(test.path().to_owned());
        }
    }
    let contracts = read(found.root(), owner)
        .map(|bytes| {
            contract_refs_from_text(&String::from_utf8_lossy(&bytes), owner, found.visible_set())
                .into_iter()
                .collect()
        })
        .unwrap_or_default();
    let visible = found.discovery_visible();
    let candidates = code_candidates(visible);
    let owned = explicit_code_owners(found.root(), visible, &candidates)
        .filter_map(|(file, owners)| owners.iter().any(|o| o == owner).then_some(file))
        .collect();
    (contracts, owned, stories)
}

fn collect_transitive_prompt_deps(
    found: &DiscoveredProject,
    root_prompt: &str,
    prompt_bytes_cache: &mut BTreeMap<String, Option<Vec<u8>>>,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut visited = BTreeSet::<String>::new();
    let mut deps = BTreeSet::<String>::new();
    let mut contracts = BTreeSet::<String>::new();
    let mut queue = VecDeque::<String>::new();
    visited.insert(root_prompt.to_string());
    queue.push_back(root_prompt.to_string());

    while let Some(cur) = queue.pop_front() {
        let Some(bytes) = prompt_bytes_cache
            .entry(cur.clone())
            .or_insert_with(|| read(found.root(), &cur))
            .as_ref()
        else {
            continue;
        };
        let text = String::from_utf8_lossy(bytes);
        for c in contract_refs_from_text(&text, &cur, found.visible_set()) {
            contracts.insert(c);
        }
        for linked in prompt_markdown_targets(&text, &cur, found.visible_set()) {
            if linked.ends_with(".prompt.md") && visited.insert(linked.clone()) {
                deps.insert(linked.clone());
                queue.push_back(linked);
            }
        }
        if let Ok(pr) = crate::discovery::read_prompt(
            found.root(),
            found.visible_set(),
            &cur,
            found.workspace(),
        ) {
            if let Some(calls) = pr
                .interface_obj()
                .and_then(|o| o.get("calls"))
                .and_then(serde_json::Value::as_array)
            {
                let dir = pdd_infra::path::posix_dirname(&cur);
                for c in calls {
                    if let Some(t) = c.get("target").and_then(serde_json::Value::as_str) {
                        let dep = if t.starts_with("prompts/") {
                            t.to_string()
                        } else {
                            pdd_infra::path::join_posix(dir, t)
                        };
                        if dep.ends_with(".prompt.md")
                            && found.visible_set().contains(&dep)
                            && visited.insert(dep.clone())
                        {
                            deps.insert(dep.clone());
                            queue.push_back(dep);
                        }
                    }
                }
            }
        }
    }
    (deps, contracts)
}

fn collect_hashes(
    found: &DiscoveredProject,
    paths: &BTreeSet<String>,
    code_paths: &BTreeSet<String>,
    related: &BTreeMap<String, BTreeSet<&str>>,
) -> BTreeMap<String, FileHashes> {
    if paths.is_empty() {
        return BTreeMap::new();
    }
    let mut story_cache = BTreeMap::new();
    let mut contract_cache = BTreeMap::new();
    let mut scenario_cache = BTreeMap::new();
    let mut prompt_bytes_cache = BTreeMap::new();
    let mut tests_by_story = BTreeMap::<&str, BTreeSet<&str>>::new();
    let mut tests_by_prompt = BTreeMap::<String, BTreeSet<&str>>::new();
    for test in found.tests() {
        for story in test.story_paths() {
            tests_by_story
                .entry(story.as_str())
                .or_default()
                .insert(test.path());
        }
        if test.problem().is_none() {
            for prompt in scenario_prompts(test).intersection(paths) {
                tests_by_prompt
                    .entry(prompt.clone())
                    .or_default()
                    .insert(test.path());
            }
        }
    }
    let config_files: Option<Hashes> = if found.visible_set().contains("pdd.json") {
        sha256_regular_file(found.root(), "pdd.json").map(|h| {
            let mut m = BTreeMap::new();
            m.insert("pdd.json".to_string(), h);
            m
        })
    } else {
        None
    };

    let mut result: BTreeMap<_, _> = paths
        .iter()
        .filter_map(|path| {
            let bytes = prompt_bytes_cache
                .entry(path.clone())
                .or_insert_with(|| read(found.root(), path))
                .clone()?;
            let (dep_prompt_paths, contract_refs) =
                collect_transitive_prompt_deps(found, path, &mut prompt_bytes_cache);
            let contracts = contract_refs
                .into_iter()
                .filter_map(|contract| {
                    let hash = contract_cache
                        .entry(contract.clone())
                        .or_insert_with(|| sha256_regular_file(found.root(), &contract))
                        .clone()?;
                    Some((contract, hash))
                })
                .collect();
            let dep_hashes: Hashes = dep_prompt_paths
                .into_iter()
                .filter_map(|dep| {
                    let dep_bytes = prompt_bytes_cache
                        .entry(dep.clone())
                        .or_insert_with(|| read(found.root(), &dep))
                        .as_ref()?;
                    let hash = sha256_lf(dep_bytes.as_slice()).ok()?;
                    Some((dep, hash))
                })
                .collect();
            let dependency_prompts = (!dep_hashes.is_empty()).then_some(dep_hashes);
            let stories = related
                .get(path)
                .into_iter()
                .flatten()
                .filter_map(|story| {
                    let hash = story_cache
                        .entry(*story)
                        .or_insert_with(|| sha256_regular_file(found.root(), story))
                        .clone()?;
                    Some((story.to_string(), hash))
                })
                .collect();
            let mut scenario_paths = BTreeSet::<&str>::new();
            for story in related.get(path).into_iter().flatten() {
                if let Some(tests) = tests_by_story.get(story) {
                    scenario_paths.extend(tests.iter().copied());
                }
            }
            if let Some(direct) = tests_by_prompt.get(path) {
                scenario_paths.extend(direct.iter().copied());
            }
            let scenarios: Hashes = scenario_paths
                .into_iter()
                .filter_map(|scenario| {
                    let hash = scenario_cache
                        .entry(scenario)
                        .or_insert_with(|| sha256_regular_file(found.root(), scenario))
                        .clone()?;
                    Some((scenario.to_string(), hash))
                })
                .collect();
            Some((
                path.clone(),
                FileHashes {
                    prompt_sha256: sha256_lf(bytes.as_slice()).ok()?,
                    config_files: config_files.clone(),
                    contracts,
                    dependency_prompts,
                    scenarios: Some(scenarios),
                    stories,
                    ..FileHashes::default()
                },
            ))
        })
        .collect();

    if !code_paths.is_empty() {
        let visible = found.discovery_visible();
        let candidates = code_candidates(visible);
        let mut owned_any = BTreeSet::<String>::new();
        for (code, owners) in explicit_code_owners(found.root(), visible, &candidates) {
            if !owners.is_empty() {
                owned_any.insert(code.clone());
            }
            let mut owners = owners
                .iter()
                .filter(|owner| code_paths.contains(*owner))
                .peekable();
            if owners.peek().is_some() {
                // The existing owner reader deliberately reads only the header. Hash the full file.
                if let Some(hash) = sha256_regular_file(found.root(), &code) {
                    for owner in owners {
                        if let Some(hashes) = result.get_mut(owner) {
                            hashes.code_files.insert(code.clone(), hash.clone());
                        }
                    }
                }
            }
        }
        let unowned: Hashes = candidates
            .into_iter()
            .filter(|code| !owned_any.contains(code))
            .filter_map(|code| {
                let hash = sha256_regular_file(found.root(), &code)?;
                Some((code, hash))
            })
            .collect();
        if !unowned.is_empty() {
            for owner in code_paths {
                if let Some(hashes) = result.get_mut(owner) {
                    hashes.unowned_code = Some(unowned.clone());
                }
            }
        }
    }
    result
}

impl VerificationRun {
    /// Capture the working-tree inputs before any verification starts.
    pub fn capture(
        found: &DiscoveredProject,
        selected: &[MatchedTest],
        tracks_code: bool,
        exclude_fixture_projects: bool,
    ) -> Self {
        let scenarios: BTreeMap<_, _> = selected
            .iter()
            .filter_map(|test| {
                let bytes = read(found.root(), test.path())?;
                let sha256 = sha256_lf(bytes.as_slice()).ok()?;
                let prompts = scenario_prompts(test);
                (!prompts.is_empty())
                    .then(|| (test.path().to_string(), ScenarioInputs { prompts, sha256 }))
            })
            .collect();
        let scenario_stories: BTreeMap<String, BTreeSet<String>> = selected
            .iter()
            .map(|test| {
                (
                    test.path().to_string(),
                    test.story_paths().iter().cloned().collect(),
                )
            })
            .collect();
        let paths: BTreeSet<String> = scenarios
            .values()
            .flat_map(|entry| entry.prompts.iter().cloned())
            .collect();
        let related = related_stories(found, &paths);
        let mut tests_by_story = BTreeMap::<_, BTreeSet<_>>::new();
        for test in found.tests() {
            for story in test.story_paths() {
                tests_by_story
                    .entry(story.as_str())
                    .or_default()
                    .insert(test.path());
            }
        }
        let required_scenarios = related
            .iter()
            .map(|(prompt, stories)| {
                let tests = stories
                    .iter()
                    .flat_map(|story| &tests_by_story[story])
                    .map(|test| (*test).to_string())
                    .collect();
                (prompt.clone(), tests)
            })
            .collect();
        let empty = BTreeSet::new();
        let prompts = collect_hashes(
            found,
            &paths,
            if tracks_code { &paths } else { &empty },
            &related,
        );
        Self {
            root: found.root().to_path_buf(),
            scenarios,
            scenario_stories,
            prompts,
            required_scenarios,
            tracks_code,
            exclude_fixture_projects,
        }
    }

    /// Save only entries verified by this passing invocation and whose inputs still match.
    pub fn save_passed(self, scope: VerificationScope, tests: &BTreeSet<String>) {
        if tests.is_empty() || self.prompts.is_empty() {
            return;
        }
        if let Err(err) = self.save(scope, tests) {
            write_stderr_safe(&format!(
                "Warning: could not save verification records: {}\n",
                sanitize_one_line(&err.to_string(), 300),
            ));
        }
    }

    /// Record a failed verification run under gitignored `.pdd/cache/verification-failures.json`
    /// without mutating committed `.pdd/records/` snapshots, and invalidate any stale passing
    /// cache entry for the failed Stories under `.pdd/cache/test/stories.json` so neither
    /// `pdd test` nor `pdd test --stale` can replay an outdated pass after a fresh failure.
    pub fn save_failed(self, scope: VerificationScope, failed_tests: &BTreeSet<String>) {
        self.save_failed_with_stories(scope, failed_tests, &BTreeSet::new());
    }

    /// Same as [`Self::save_failed`], accepting explicit failed Story paths (e.g. from the
    /// runtime runner) to ensure `.pdd/cache/test/stories.json` invalidation targets the exact
    /// failed Stories.
    pub fn save_failed_with_stories(
        self,
        scope: VerificationScope,
        failed_tests: &BTreeSet<String>,
        explicit_failed_stories: &BTreeSet<String>,
    ) {
        let mut failed_stories = explicit_failed_stories.clone();
        if failed_stories.is_empty() {
            if failed_tests.is_empty() {
                for stories in self.scenario_stories.values() {
                    failed_stories.extend(stories.iter().cloned());
                }
            } else {
                for test in failed_tests {
                    if let Some(stories) = self.scenario_stories.get(test) {
                        failed_stories.extend(stories.iter().cloned());
                    }
                }
            }
        }
        if !failed_stories.is_empty() {
            let _ = invalidate_failed_story_test_cache(&self.root, &failed_stories);
        }
        if self.prompts.is_empty() {
            return;
        }
        let mut prompts = BTreeSet::<String>::new();
        if failed_tests.is_empty() {
            prompts.extend(self.prompts.keys().cloned());
        } else {
            for test in failed_tests {
                if let Some(entry) = self.scenarios.get(test) {
                    prompts.extend(entry.prompts.iter().cloned());
                }
            }
            if prompts.is_empty() {
                prompts.extend(self.prompts.keys().cloned());
            }
        }
        let _ = record_failure_scopes(&self.root, &prompts, scope);
    }

    fn verified_inputs(
        &self,
        root: &Path,
        tests: &BTreeSet<String>,
    ) -> io::Result<BTreeMap<String, FileHashes>> {
        let found = discover_project(root, self.exclude_fixture_projects)
            .map_err(|err| io::Error::other(err.message()))?;
        let selected: Vec<_> = found
            .tests()
            .iter()
            .filter(|test| tests.contains(test.path()))
            .cloned()
            .collect();
        let current = Self::capture(
            &found,
            &selected,
            self.tracks_code,
            self.exclude_fixture_projects,
        );
        Ok(current
            .prompts
            .into_iter()
            .filter(|(prompt, hashes)| {
                let Some(required) = self.required_scenarios.get(prompt) else {
                    return false;
                };
                !required.is_empty()
                    && current.required_scenarios.get(prompt) == Some(required)
                    && self.prompts.get(prompt) == Some(hashes)
                    && required.iter().all(|test| {
                        tests.contains(test)
                            && self
                                .scenarios
                                .get(test)
                                .is_some_and(|before| current.scenarios.get(test) == Some(before))
                    })
            })
            .collect())
    }

    fn save(self, scope: VerificationScope, tests: &BTreeSet<String>) -> io::Result<()> {
        let root = fs::canonicalize(&self.root)?;
        if self.verified_inputs(&root, tests)?.is_empty() {
            return Ok(());
        }
        let _lock = lock_metadata(&root)?;
        // Recheck after waiting for any other writer so an older run cannot replace newer evidence.
        let verified = self.verified_inputs(&root, tests)?;
        if verified.is_empty() {
            return Ok(());
        }
        ensure_project_ignore(&root, false)?;

        let mut first_error = None;
        let mut ignored = false;
        let mut passed_prompts = BTreeSet::new();
        for (prompt, hashes) in verified {
            let path = record_path(&prompt).expect("captured prompt path is canonical");
            if let Err(err) = save_record(&root, &path, &prompt, scope, &hashes) {
                first_error.get_or_insert(err);
            } else {
                passed_prompts.insert(prompt.clone());
            }
            ignored |= git_exec(
                &root,
                &["check-ignore", "--no-index", "--quiet", "--", &path],
            )
            .ok();
        }
        let _ = clear_failure_scopes(&root, &passed_prompts, scope);
        if ignored {
            write_stderr_safe("Warning: Git ignores verification records under .pdd/records/. Update your Git ignore rules so the records can be committed.\n");
        }
        first_error.map_or(Ok(()), Err)
    }
}

fn save_record(
    root: &Path,
    path: &str,
    prompt: &str,
    scope: VerificationScope,
    hashes: &FileHashes,
) -> io::Result<()> {
    let previous = read_record(root, path, prompt)?;
    let mut record = previous.clone().unwrap_or_else(|| Record {
        code_verification: None,
        prompt: prompt.to_string(),
        prompt_verification: None,
        schema_version: SCHEMA_VERSION,
    });
    if scope != VerificationScope::Prompt {
        record.code_verification = Some(Snapshot {
            hashes: hashes.clone(),
            verification_scope: scope,
        });
    }
    if scope != VerificationScope::Code {
        record.prompt_verification = Some(Snapshot {
            hashes: FileHashes {
                code_files: BTreeMap::new(),
                ..hashes.clone()
            },
            verification_scope: scope,
        });
    }
    if previous.as_ref() == Some(&record) {
        return Ok(());
    }

    let target = metadata_path(root, path, true)?;
    let cache = metadata_path(root, ".pdd/cache/verification-records.lock", true)?;
    let mut temp = NamedTempFile::new_in(cache.parent().expect("lock has a parent"))?;
    // Serializing the JSON value sorts object keys, including keys in the flattened snapshot.
    serde_json::to_writer_pretty(&mut temp, &serde_json::to_value(record)?)?;
    temp.write_all(b"\n")?;
    if temp.as_file().metadata()?.len() > MAX_RECORD_BYTES as u64 {
        return Err(io::Error::other(
            "verification record exceeds the supported size",
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        temp.as_file()
            .set_permissions(fs::Permissions::from_mode(0o644))?;
    }
    temp.as_file().sync_all()?;
    metadata_path(root, path, false)?;
    temp.persist(&target)?;
    Ok(())
}

/// Resolve a destination below .pdd without following links. The root must be canonical.
fn metadata_path(root: &Path, relative: &str, create_dirs: bool) -> io::Result<PathBuf> {
    if !is_canonical_repo_path(relative) || !relative.starts_with(".pdd/") {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "invalid .pdd path",
        ));
    }
    let mut path = root.to_path_buf();
    let mut parts = relative.split('/').peekable();
    while let Some(part) = parts.next() {
        if cfg!(windows) && (part.contains(':') || part.ends_with(['.', ' '])) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "invalid Windows path",
            ));
        }
        path.push(part);
        let is_parent = parts.peek().is_some();
        let metadata = match fs::symlink_metadata(&path) {
            Ok(meta) => meta,
            Err(err) if err.kind() == io::ErrorKind::NotFound => {
                if !is_parent {
                    return Ok(path);
                }
                if !create_dirs {
                    return Err(err);
                }
                match fs::create_dir(&path) {
                    Ok(()) => {}
                    Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(err) => return Err(err),
                }
                fs::symlink_metadata(&path)?
            }
            Err(err) => return Err(err),
        };
        if (is_parent && !metadata.is_dir())
            || (!is_parent && !metadata.is_file())
            || !fs::canonicalize(&path)?.starts_with(root)
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "symlink or unexpected file type in .pdd path",
            ));
        }
    }
    Ok(path)
}

fn lock_file_at(root: &Path, rel: &str) -> io::Result<File> {
    let path = metadata_path(root, rel, true)?;
    let mut options = OpenOptions::new();
    options.read(true).write(true).create(true).truncate(false);
    open_options_nofollow(&mut options);
    let file = options.open(path)?;
    file.lock()?;
    Ok(file)
}

fn lock_metadata(root: &Path) -> io::Result<File> {
    lock_file_at(root, ".pdd/cache/verification-records.lock")
}

/// Invalidate stale passing cache entries for failed Stories in `.pdd/cache/test/stories.json`
/// and keep `.pdd/cache/test/lastfailed.json` synchronized (same `epoch` and bumped `generation`).
/// Returns the number of invalidated Story entries. Never creates `.pdd/cache/test/` if absent,
/// never follows symlinks, and ignores oversized or malformed cache files.
pub fn invalidate_failed_story_test_cache(
    root: &Path,
    failed_stories: &BTreeSet<String>,
) -> io::Result<usize> {
    if failed_stories.is_empty() {
        return Ok(0);
    }
    let root = fs::canonicalize(root)?;
    let Ok(stories_path) = metadata_path(&root, TEST_CACHE_STORIES_PATH, false) else {
        return Ok(0);
    };
    let Ok(meta) = fs::symlink_metadata(&stories_path) else {
        return Ok(0);
    };
    if !meta.file_type().is_file() || meta.len() > MAX_TEST_CACHE_BYTES {
        return Ok(0);
    }
    let raw = fs::read_to_string(&stories_path)?;
    let Ok(mut doc) = serde_json::from_str::<serde_json::Value>(&raw) else {
        return Ok(0);
    };
    if doc
        .get("schema_version")
        .and_then(serde_json::Value::as_u64)
        != Some(1)
    {
        return Ok(0);
    }
    let Some(epoch) = doc
        .get("epoch")
        .and_then(serde_json::Value::as_str)
        .map(str::to_string)
    else {
        return Ok(0);
    };
    let Some(generation) = doc.get("generation").and_then(serde_json::Value::as_u64) else {
        return Ok(0);
    };
    let next_generation = generation.saturating_add(1);

    let mut invalidated = 0usize;
    {
        let Some(stories_map) = doc
            .get_mut("stories")
            .and_then(serde_json::Value::as_object_mut)
        else {
            return Ok(0);
        };
        for story in failed_stories {
            let Some(entry) = stories_map
                .get_mut(story)
                .and_then(serde_json::Value::as_object_mut)
            else {
                continue;
            };
            let had_pass = entry.contains_key("pass")
                || entry.get("outcome").and_then(serde_json::Value::as_str) == Some("passed");
            if had_pass {
                entry.remove("pass");
                entry.insert(
                    "outcome".to_string(),
                    serde_json::Value::String("failed".to_string()),
                );
                entry.insert(
                    "generation".to_string(),
                    serde_json::Value::from(next_generation),
                );
                invalidated += 1;
            }
        }
    }
    if invalidated == 0 {
        return Ok(0);
    }

    doc["generation"] = serde_json::Value::from(next_generation);
    let failed_map: serde_json::Map<String, serde_json::Value> = doc
        .get("stories")
        .and_then(serde_json::Value::as_object)
        .into_iter()
        .flatten()
        .filter(|(_, row)| row.get("outcome").and_then(serde_json::Value::as_str) == Some("failed"))
        .map(|(k, _)| (k.clone(), serde_json::Value::Bool(true)))
        .collect();
    let lastfailed_doc = serde_json::json!({
        "schema_version": 1,
        "epoch": epoch,
        "generation": next_generation,
        "stories": failed_map,
    });

    let Some(cache_dir) = stories_path.parent() else {
        return Ok(0);
    };
    let lastfailed_path = metadata_path(&root, TEST_CACHE_LASTFAILED_PATH, false)?;
    if let Ok(lf_meta) = fs::symlink_metadata(&lastfailed_path) {
        if lf_meta.file_type().is_symlink() || !lf_meta.file_type().is_file() {
            return Ok(0);
        }
    }

    let write_atomic = |dest: &Path, val: &serde_json::Value| -> io::Result<()> {
        let mut temp = NamedTempFile::new_in(cache_dir)?;
        let mut json = serde_json::to_string(val)?;
        json.push('\n');
        if json.len() as u64 > MAX_TEST_CACHE_BYTES {
            return Err(io::Error::other("oversized test cache"));
        }
        temp.write_all(json.as_bytes())?;
        temp.flush()?;
        temp.persist(dest).map_err(|e| e.error)?;
        Ok(())
    };
    write_atomic(&lastfailed_path, &lastfailed_doc)?;
    write_atomic(&stories_path, &doc)?;
    Ok(invalidated)
}

fn read_failure_cache(root: &Path) -> FailureCache {
    let Ok(path) = metadata_path(root, FAILURE_CACHE_PATH, false) else {
        return FailureCache {
            schema_version: SCHEMA_VERSION,
            failures: BTreeMap::new(),
        };
    };
    let Ok(bytes) = fs::read(path) else {
        return FailureCache {
            schema_version: SCHEMA_VERSION,
            failures: BTreeMap::new(),
        };
    };
    serde_json::from_slice::<FailureCache>(&bytes).unwrap_or(FailureCache {
        schema_version: SCHEMA_VERSION,
        failures: BTreeMap::new(),
    })
}

fn write_failure_cache_locked(root: &Path, cache: &FailureCache) -> io::Result<()> {
    let dest = metadata_path(root, FAILURE_CACHE_PATH, true)?;
    let Some(parent) = dest.parent() else {
        return Ok(());
    };
    let mut temp = NamedTempFile::new_in(parent)?;
    let mut json = serde_json::to_string_pretty(cache)?;
    json.push('\n');
    temp.write_all(json.as_bytes())?;
    temp.flush()?;
    temp.persist(&dest).map_err(|e| e.error)?;
    Ok(())
}

fn record_failure_scopes(
    root: &Path,
    prompts: &BTreeSet<String>,
    scope: VerificationScope,
) -> io::Result<()> {
    if prompts.is_empty() {
        return Ok(());
    }
    let root = fs::canonicalize(root)?;
    // Only record failure markers for prompts that already have a saved passing
    // record under `.pdd/records/`; unrecorded prompts are already unproved and
    // failed runs without prior evidence must not create `.pdd/cache/` locks/files.
    let recorded_prompts: Vec<&String> = prompts
        .iter()
        .filter(|prompt| {
            record_path(prompt)
                .and_then(|rel| metadata_path(&root, &rel, false).ok())
                .is_some_and(|path| path.is_file())
        })
        .collect();
    if recorded_prompts.is_empty() {
        return Ok(());
    }
    let _lock = lock_file_at(&root, FAILURE_LOCK_PATH)?;
    let mut cache = read_failure_cache(&root);
    cache.schema_version = SCHEMA_VERSION;
    let mut changed = false;
    for prompt in recorded_prompts {
        if cache
            .failures
            .entry(prompt.clone())
            .or_default()
            .insert(scope)
        {
            changed = true;
        }
    }
    if changed {
        write_failure_cache_locked(&root, &cache)?;
    }
    Ok(())
}

fn clear_failure_scopes(
    root: &Path,
    prompts: &BTreeSet<String>,
    scope: VerificationScope,
) -> io::Result<()> {
    if prompts.is_empty() {
        return Ok(());
    }
    let Ok(dest) = metadata_path(root, FAILURE_CACHE_PATH, false) else {
        return Ok(());
    };
    if !dest.exists() {
        return Ok(());
    }
    let _lock = lock_file_at(root, FAILURE_LOCK_PATH)?;
    let mut cache = read_failure_cache(root);
    let mut changed = false;
    for prompt in prompts {
        if let Some(scopes) = cache.failures.get_mut(prompt) {
            let before_len = scopes.len();
            match scope {
                VerificationScope::Both => {
                    scopes.remove(&VerificationScope::Both);
                    scopes.remove(&VerificationScope::Code);
                    scopes.remove(&VerificationScope::Prompt);
                }
                VerificationScope::Code => {
                    scopes.remove(&VerificationScope::Code);
                    scopes.remove(&VerificationScope::Both);
                }
                VerificationScope::Prompt => {
                    scopes.remove(&VerificationScope::Prompt);
                    scopes.remove(&VerificationScope::Both);
                }
            }
            if scopes.len() != before_len {
                changed = true;
            }
            if scopes.is_empty() {
                cache.failures.remove(prompt);
            }
        }
    }
    if changed {
        write_failure_cache_locked(root, &cache)?;
    }
    Ok(())
}

fn has_recorded_failure(cache: &FailureCache, prompt: &str, scope: VerificationScope) -> bool {
    let Some(scopes) = cache.failures.get(prompt) else {
        return false;
    };
    match scope {
        VerificationScope::Code => {
            scopes.contains(&VerificationScope::Code) || scopes.contains(&VerificationScope::Both)
        }
        VerificationScope::Prompt => {
            scopes.contains(&VerificationScope::Prompt) || scopes.contains(&VerificationScope::Both)
        }
        VerificationScope::Both => !scopes.is_empty(),
    }
}

pub(crate) fn changed_paths(before: &Hashes, after: &Hashes) -> Vec<String> {
    before
        .keys()
        .chain(after.keys())
        .filter(|path| before.get(*path) != after.get(*path))
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

pub(crate) fn inspect_staleness(
    found: &DiscoveredProject,
    paths: impl IntoIterator<Item = String>,
) -> Vec<StalenessWarning> {
    let Ok(root) = fs::canonicalize(found.root()) else {
        return Vec::new();
    };
    let records: BTreeMap<_, _> = paths
        .into_iter()
        .filter_map(|prompt| {
            let path = record_path(&prompt)?;
            let record = read_record(&root, &path, &prompt).ok()??;
            Some((prompt, record))
        })
        .collect();
    let paths = records.keys().cloned().collect();
    let code_paths = records
        .iter()
        .filter(|(_, record)| record.code_verification.is_some())
        .map(|(prompt, _)| prompt.clone())
        .collect();
    let related = related_stories(found, &paths);
    let current = collect_hashes(found, &paths, &code_paths, &related);
    let mut warnings = Vec::new();
    for (prompt, record) in records {
        let code = record.code_verification.is_some();
        let Some(before) = record.code_verification.or(record.prompt_verification) else {
            continue;
        };
        let empty = FileHashes::default();
        let after = current.get(&prompt).unwrap_or(&empty);
        let before = before.hashes;
        let mut warn = |kind, paths: Vec<String>, message| {
            if !paths.is_empty() {
                warnings.push(StalenessWarning {
                    prompt: prompt.clone(),
                    kind,
                    paths,
                    message,
                });
            }
        };
        let empty_map = Hashes::new();
        let mut prompt_paths = Vec::new();
        if before.prompt_sha256 != after.prompt_sha256 {
            prompt_paths.push(prompt.clone());
        }
        if let Some(ref before_deps) = before.dependency_prompts {
            for dep in changed_paths(
                before_deps,
                after.dependency_prompts.as_ref().unwrap_or(&empty_map),
            ) {
                if !prompt_paths.contains(&dep) {
                    prompt_paths.push(dep);
                }
            }
        }
        if !prompt_paths.is_empty() {
            warn(
                "prompt",
                prompt_paths,
                if code {
                    "prompt changed -> update code & re-run pdd test --target code"
                } else {
                    "prompt changed -> re-run pdd test"
                },
            );
        }
        if code {
            warn(
                "code",
                changed_paths(&before.code_files, &after.code_files),
                "code changed -> verify prompt matches & re-run pdd test",
            );
        }
        warn(
            "contract",
            changed_paths(&before.contracts, &after.contracts),
            "contract changed -> verify prompt & code, re-run pdd test",
        );
        warn(
            "story",
            changed_paths(&before.stories, &after.stories),
            "Story changed -> check tests",
        );
        if let Some(ref before_scenarios) = before.scenarios {
            warn(
                "scenario",
                changed_paths(
                    before_scenarios,
                    after.scenarios.as_ref().unwrap_or(&empty_map),
                ),
                if code {
                    "scenario changed -> re-run pdd test --target code"
                } else {
                    "scenario changed -> re-run pdd test"
                },
            );
        }
    }
    warnings
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StaleCheckScope {
    /// Prefer `code_verification` when present, otherwise `prompt_verification`.
    Auto,
    /// Require fresh `prompt_verification` evidence (e.g. `--no-jit` / `--interpreter-only`).
    PromptOnly,
    /// Require fresh `code_verification` evidence (`--target code`).
    CodeOnly,
    /// Require both `code_verification` and `prompt_verification` (`--target both`).
    Both,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StaleStoryEntry {
    pub story: String,
    pub tests: Vec<String>,
    pub prompts: Vec<String>,
    pub reasons: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StaleSelectionPlan {
    pub total_stories: usize,
    pub proved_stories: usize,
    pub outstanding_stories: usize,
    pub stale_stories: Vec<StaleStoryEntry>,
    pub stale_tests: Vec<String>,
}

fn snapshot_diff_reasons(
    prompt: &str,
    before: &FileHashes,
    after: &FileHashes,
    check_code: bool,
) -> Vec<String> {
    let empty = Hashes::new();
    let mut reasons = Vec::new();
    if before.prompt_sha256 != after.prompt_sha256 {
        reasons.push(format!("prompt changed: {prompt}"));
    }
    let dep_diff = changed_paths(
        before.dependency_prompts.as_ref().unwrap_or(&empty),
        after.dependency_prompts.as_ref().unwrap_or(&empty),
    );
    if !dep_diff.is_empty() {
        reasons.push(format!(
            "dependency prompt changed: {}",
            dep_diff.join(", ")
        ));
    }
    let cfg_diff = changed_paths(
        before.config_files.as_ref().unwrap_or(&empty),
        after.config_files.as_ref().unwrap_or(&empty),
    );
    if !cfg_diff.is_empty() {
        reasons.push(format!("config changed: {}", cfg_diff.join(", ")));
    }
    if check_code {
        let code_diff = changed_paths(&before.code_files, &after.code_files);
        if !code_diff.is_empty() {
            reasons.push(format!("code changed: {}", code_diff.join(", ")));
        }
        let unowned_diff = changed_paths(
            before.unowned_code.as_ref().unwrap_or(&empty),
            after.unowned_code.as_ref().unwrap_or(&empty),
        );
        if !unowned_diff.is_empty() {
            reasons.push(format!("unowned code changed: {}", unowned_diff.join(", ")));
        }
    }
    let contract_diff = changed_paths(&before.contracts, &after.contracts);
    if !contract_diff.is_empty() {
        reasons.push(format!("contract changed: {}", contract_diff.join(", ")));
    }
    let story_diff = changed_paths(&before.stories, &after.stories);
    if !story_diff.is_empty() {
        reasons.push(format!("Story changed: {}", story_diff.join(", ")));
    }
    match before.scenarios {
        Some(ref before_scenarios) => {
            let scenario_diff =
                changed_paths(before_scenarios, after.scenarios.as_ref().unwrap_or(&empty));
            if !scenario_diff.is_empty() {
                reasons.push(format!("scenario changed: {}", scenario_diff.join(", ")));
            }
        }
        None => {
            reasons.push(format!(
                "legacy verification record lacks scenario hashes for {prompt}"
            ));
        }
    }
    reasons
}

/// Evaluate content-hash verification records under `.pdd/records/` offline and select
/// only complete Stories that are missing, stale (including scenario-only edits), or unproved.
pub fn plan_stale_stories(
    found: &DiscoveredProject,
    candidates: &[MatchedTest],
    scope: StaleCheckScope,
) -> StaleSelectionPlan {
    plan_stale_stories_with_options(found, candidates, scope, &BTreeSet::new(), true)
}

/// Full stale-story planner supporting explicit code-required prompts (e.g. ready local-code
/// targets), untested Story accounting, strict `Both` parity checks, failure-history invalidation,
/// and sibling Story expansion for shared stale prompts.
pub fn plan_stale_stories_with_options(
    found: &DiscoveredProject,
    candidates: &[MatchedTest],
    scope: StaleCheckScope,
    code_required_prompts: &BTreeSet<String>,
    include_untested: bool,
) -> StaleSelectionPlan {
    let Ok(root) = fs::canonicalize(found.root()) else {
        return StaleSelectionPlan {
            total_stories: 0,
            proved_stories: 0,
            outstanding_stories: 0,
            stale_stories: Vec::new(),
            stale_tests: Vec::new(),
        };
    };

    let failure_cache = read_failure_cache(&root);

    // Map each Story path to all of its sibling companion scenarios from discovery so
    // a complete Story unit never splits across proved/stale boundaries.
    let mut all_tests_by_story = BTreeMap::<&str, Vec<&MatchedTest>>::new();
    for test in found.tests() {
        if let Some(story) = test.story_path() {
            all_tests_by_story.entry(story).or_default().push(test);
        }
    }

    let mut story_units = BTreeMap::<String, Vec<&MatchedTest>>::new();
    for test in candidates {
        if let Some(story) = test.story_path() {
            story_units.entry(story.to_string()).or_insert_with(|| {
                all_tests_by_story
                    .get(story)
                    .cloned()
                    .unwrap_or_else(|| vec![test])
            });
        } else {
            story_units
                .entry(test.path().to_string())
                .or_default()
                .push(test);
        }
    }

    let mut all_prompts = BTreeSet::<String>::new();
    let mut unit_prompts = BTreeMap::<String, BTreeSet<String>>::new();
    for (story_key, tests) in &story_units {
        let mut prompts = BTreeSet::new();
        for test in tests {
            prompts.extend(scenario_prompts(test));
        }
        all_prompts.extend(prompts.iter().cloned());
        unit_prompts.insert(story_key.clone(), prompts);
    }

    let related = related_stories(found, &all_prompts);
    let current = collect_hashes(found, &all_prompts, &all_prompts, &related);

    let mut prompt_reasons = BTreeMap::<String, Vec<String>>::new();
    let empty_hashes = FileHashes::default();
    let empty_map = Hashes::new();
    for prompt in &all_prompts {
        let Some(rec_path) = record_path(prompt) else {
            prompt_reasons.insert(
                prompt.clone(),
                vec![format!("invalid prompt path: {prompt}")],
            );
            continue;
        };
        let record = match read_record(&root, &rec_path, prompt) {
            Ok(Some(rec)) => rec,
            Ok(None) => {
                prompt_reasons.insert(
                    prompt.clone(),
                    vec![format!("missing verification record for {prompt}")],
                );
                continue;
            }
            Err(_) => {
                prompt_reasons.insert(
                    prompt.clone(),
                    vec![format!("unreadable verification record for {prompt}")],
                );
                continue;
            }
        };
        let after = current.get(prompt).unwrap_or(&empty_hashes);
        let effective_scope = match scope {
            StaleCheckScope::Auto if code_required_prompts.contains(prompt) => {
                StaleCheckScope::CodeOnly
            }
            other => other,
        };
        let reasons = match effective_scope {
            StaleCheckScope::CodeOnly => {
                let mut rs = match record.code_verification {
                    Some(ref snap) => snapshot_diff_reasons(prompt, &snap.hashes, after, true),
                    None => vec![format!("missing code verification record for {prompt}")],
                };
                if has_recorded_failure(&failure_cache, prompt, VerificationScope::Code) {
                    rs.push(format!("last code verification run failed for {prompt}"));
                }
                rs
            }
            StaleCheckScope::PromptOnly => {
                let mut rs = match record.prompt_verification {
                    Some(ref snap) => snapshot_diff_reasons(prompt, &snap.hashes, after, false),
                    None => vec![format!("missing prompt verification record for {prompt}")],
                };
                if has_recorded_failure(&failure_cache, prompt, VerificationScope::Prompt) {
                    rs.push(format!("last prompt verification run failed for {prompt}"));
                }
                rs
            }
            StaleCheckScope::Both => {
                let mut combined = Vec::new();
                match record.code_verification {
                    Some(ref snap) if snap.verification_scope == VerificationScope::Both => {
                        combined.extend(snapshot_diff_reasons(prompt, &snap.hashes, after, true));
                    }
                    Some(_) | None => {
                        combined.push(format!(
                            "missing parity (both) code verification record for {prompt}"
                        ));
                    }
                }
                match record.prompt_verification {
                    Some(ref snap) if snap.verification_scope == VerificationScope::Both => {
                        for r in snapshot_diff_reasons(prompt, &snap.hashes, after, false) {
                            if !combined.contains(&r) {
                                combined.push(r);
                            }
                        }
                    }
                    Some(_) | None => {
                        combined.push(format!(
                            "missing parity (both) prompt verification record for {prompt}"
                        ));
                    }
                }
                if has_recorded_failure(&failure_cache, prompt, VerificationScope::Both) {
                    combined.push(format!("last verification run failed for {prompt}"));
                }
                combined
            }
            StaleCheckScope::Auto => {
                let code_failed =
                    has_recorded_failure(&failure_cache, prompt, VerificationScope::Code);
                let prompt_failed =
                    has_recorded_failure(&failure_cache, prompt, VerificationScope::Prompt);
                let code_reasons = record
                    .code_verification
                    .as_ref()
                    .map(|snap| snapshot_diff_reasons(prompt, &snap.hashes, after, true));
                let prompt_reasons_opt = record
                    .prompt_verification
                    .as_ref()
                    .map(|snap| snapshot_diff_reasons(prompt, &snap.hashes, after, false));
                let code_fresh = code_reasons.as_ref().is_some_and(Vec::is_empty) && !code_failed;
                let prompt_fresh =
                    prompt_reasons_opt.as_ref().is_some_and(Vec::is_empty) && !prompt_failed;
                let code_files_changed = record.code_verification.as_ref().is_some_and(|snap| {
                    !changed_paths(&snap.hashes.code_files, &after.code_files).is_empty()
                        || !changed_paths(
                            snap.hashes.unowned_code.as_ref().unwrap_or(&empty_map),
                            after.unowned_code.as_ref().unwrap_or(&empty_map),
                        )
                        .is_empty()
                });
                if code_fresh || (prompt_fresh && !code_files_changed && !code_failed) {
                    Vec::new()
                } else {
                    let mut rs = code_reasons.or(prompt_reasons_opt).unwrap_or_else(|| {
                        vec![format!("missing verification record for {prompt}")]
                    });
                    if code_failed && record.code_verification.is_some() {
                        rs.push(format!("last code verification run failed for {prompt}"));
                    }
                    if prompt_failed && record.prompt_verification.is_some() {
                        rs.push(format!("last prompt verification run failed for {prompt}"));
                    }
                    rs
                }
            }
        };
        if !reasons.is_empty() {
            prompt_reasons.insert(prompt.clone(), reasons);
        }
    }

    let mut stale_by_story = BTreeMap::<String, StaleStoryEntry>::new();
    let mut stale_test_set = BTreeSet::<String>::new();
    let mut stale_prompts = BTreeSet::<String>::new();
    let mut proved_story_keys = BTreeSet::<String>::new();

    for (story_key, tests) in &story_units {
        let prompts = unit_prompts.get(story_key).cloned().unwrap_or_default();
        let mut reasons = Vec::new();
        if tests.iter().any(|t| t.problem().is_some()) {
            reasons.push("scenario has validation problem".to_string());
        }
        if prompts.is_empty() {
            reasons.push("unproved scenario (no canonical entry_path prompt)".to_string());
        }
        for prompt in &prompts {
            if let Some(rs) = prompt_reasons.get(prompt) {
                stale_prompts.insert(prompt.clone());
                for r in rs {
                    if !reasons.contains(r) {
                        reasons.push(r.clone());
                    }
                }
            }
        }
        if reasons.is_empty() {
            proved_story_keys.insert(story_key.clone());
        } else {
            let mut test_paths: Vec<String> = tests.iter().map(|t| t.path().to_string()).collect();
            test_paths.sort();
            test_paths.dedup();
            stale_test_set.extend(test_paths.iter().cloned());
            stale_by_story.insert(
                story_key.clone(),
                StaleStoryEntry {
                    story: story_key.clone(),
                    tests: test_paths,
                    prompts: prompts.into_iter().collect(),
                    reasons,
                },
            );
        }
    }

    // Expand stale prompts to every sibling Story required by `VerificationRun::verified_inputs`
    // so re-running the selected set actually saves refreshed verification records.
    for prompt in &stale_prompts {
        if let Some(stories) = related.get(prompt) {
            for &sibling_story in stories {
                let sibling_key = sibling_story.to_string();
                proved_story_keys.remove(&sibling_key);
                if stale_by_story.contains_key(&sibling_key) {
                    continue;
                }
                let mut test_paths: Vec<String> = all_tests_by_story
                    .get(sibling_story)
                    .into_iter()
                    .flatten()
                    .map(|t| t.path().to_string())
                    .collect();
                test_paths.sort();
                test_paths.dedup();
                stale_test_set.extend(test_paths.iter().cloned());
                stale_by_story.insert(
                    sibling_key.clone(),
                    StaleStoryEntry {
                        story: sibling_key,
                        tests: test_paths,
                        prompts: vec![prompt.clone()],
                        reasons: vec![format!(
                            "required sibling Story to refresh verification record for {prompt}"
                        )],
                    },
                );
            }
        }
    }

    // Include Stories with no scenario JSON when running unrestricted so deleting a Story's
    // last scenario or adding an untested Story never falsely reports "all proved".
    if include_untested {
        for untested in found.untested() {
            let story_key = untested.story_path().to_string();
            proved_story_keys.remove(&story_key);
            stale_by_story
                .entry(story_key.clone())
                .or_insert_with(|| StaleStoryEntry {
                    story: story_key,
                    tests: Vec::new(),
                    prompts: Vec::new(),
                    reasons: vec!["Story has no scenario test".to_string()],
                });
        }
    }

    let stale_stories: Vec<StaleStoryEntry> = stale_by_story.into_values().collect();
    let stale_tests: Vec<String> = found
        .tests()
        .iter()
        .map(|t| t.path().to_string())
        .filter(|p| stale_test_set.contains(p))
        .collect();
    let proved_stories = proved_story_keys.len();
    let outstanding_stories = stale_stories.len();
    let total_stories = proved_stories + outstanding_stories;

    StaleSelectionPlan {
        total_stories,
        proved_stories,
        outstanding_stories,
        stale_stories,
        stale_tests,
    }
}

impl std::fmt::Display for StalenessWarning {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}: {} ({})",
            self.prompt,
            self.message,
            self.paths.join(", ")
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changed_paths_lists_each_added_removed_or_modified_path_once() {
        let options = [None, Some("first"), Some("second")];
        for a_before in options {
            for a_after in options {
                for b_before in options {
                    for b_after in options {
                        let make = |a: Option<&str>, b: Option<&str>| -> Hashes {
                            [("src/a.rs", a), ("src/b.rs", b)]
                                .into_iter()
                                .filter_map(|(path, value)| Some((path.into(), value?.into())))
                                .collect()
                        };
                        let expected: Vec<_> = [
                            ("src/a.rs", a_before != a_after),
                            ("src/b.rs", b_before != b_after),
                        ]
                        .into_iter()
                        .filter_map(|(path, changed)| changed.then_some(path))
                        .collect();
                        assert_eq!(
                            changed_paths(&make(a_before, b_before), &make(a_after, b_after)),
                            expected
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn rejects_noncanonical_prompt_record_paths() {
        assert_eq!(
            record_path("prompts/cli/example.prompt.md").as_deref(),
            Some(".pdd/records/prompts/cli/example.json")
        );
        for path in [
            "../example.prompt.md",
            "prompts/../example.prompt.md",
            "prompts\\example.prompt.md",
            "/example.prompt.md",
            "C:/example.prompt.md",
            r"\\?\C:\example.prompt.md",
        ] {
            assert_eq!(record_path(path), None, "{path}");
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_symlinked_record_directory_cannot_write_outside_the_project() {
        let repo = tempfile::tempdir().unwrap();
        let outside = tempfile::tempdir().unwrap();
        let root = fs::canonicalize(repo.path()).unwrap();
        fs::create_dir(root.join(".pdd")).unwrap();
        std::os::unix::fs::symlink(outside.path(), root.join(".pdd/records")).unwrap();
        assert!(save_record(
            &root,
            ".pdd/records/prompts/quote.json",
            "prompts/quote.prompt.md",
            VerificationScope::Code,
            &FileHashes::default()
        )
        .is_err());
        assert_eq!(fs::read_dir(outside.path()).unwrap().count(), 0);
    }

    #[test]
    fn scenario_only_edit_marks_story_stale_and_legacy_records_still_deserialize() {
        let repo = tempfile::tempdir().unwrap();
        let root = fs::canonicalize(repo.path()).unwrap();
        assert!(git_exec(&root, &["init", "-q"]).ok());
        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::create_dir_all(root.join("user_stories")).unwrap();
        fs::create_dir_all(root.join("tests")).unwrap();
        fs::write(
            root.join("prompts/a.prompt.md"),
            "# A

## Interface
| Operation | Takes | Returns |
|---|---|---|
| run | `{}` | `{ ok: bool }` |
",
        )
        .unwrap();
        fs::write(
            root.join("prompts/b.prompt.md"),
            "# B

## Interface
| Operation | Takes | Returns |
|---|---|---|
| run | `{}` | `{ ok: bool }` |
",
        )
        .unwrap();
        fs::write(
            root.join("user_stories/a.md"),
            "# A

## Acceptance criteria

1. Returns ok.
",
        )
        .unwrap();
        fs::write(
            root.join("user_stories/b.md"),
            "# B

## Acceptance criteria

1. Returns ok.
",
        )
        .unwrap();
        let scen_a = r#"{"entry_path":"prompts/a.prompt.md","steps":[{"id":"s1","op":"run","input":{},"checks":{"1":[["result","/ok","=",true]]}}]}"#;
        let scen_b = r#"{"entry_path":"prompts/b.prompt.md","steps":[{"id":"s1","op":"run","input":{},"checks":{"1":[["result","/ok","=",true]]}}]}"#;
        fs::write(root.join("tests/a.json"), scen_a).unwrap();
        fs::write(root.join("tests/b.json"), scen_b).unwrap();

        let files = vec![
            "prompts/a.prompt.md".to_string(),
            "prompts/b.prompt.md".to_string(),
            "user_stories/a.md".to_string(),
            "user_stories/b.md".to_string(),
            "tests/a.json".to_string(),
            "tests/b.json".to_string(),
        ];
        let found =
            crate::discovery::discover_project_with_files(&root, Some(&files), true).unwrap();

        // Before saving records, both Stories are outstanding.
        let initial = plan_stale_stories(&found, found.tests(), StaleCheckScope::Auto);
        assert_eq!(initial.total_stories, 2);
        assert_eq!(initial.proved_stories, 0);
        assert_eq!(initial.outstanding_stories, 2);

        // Save records for both prompts (simulating a passing Prompt Space run).
        let run = VerificationRun::capture(&found, found.tests(), false, true);
        let passed: BTreeSet<String> =
            ["tests/a.json".to_string(), "tests/b.json".to_string()].into();
        run.save_passed(VerificationScope::Prompt, &passed);

        // Verify scenario hashes were persisted on disk.
        let rec_b: serde_json::Value = serde_json::from_str(
            &fs::read_to_string(root.join(".pdd/records/prompts/b.json")).unwrap(),
        )
        .unwrap();
        assert!(
            rec_b["prompt_verification"]["scenarios"]["tests/b.json"].is_string(),
            "expected persisted scenario hash in record: {rec_b}"
        );

        // Clean right after pass.
        let clean = plan_stale_stories(&found, found.tests(), StaleCheckScope::Auto);
        assert_eq!(clean.proved_stories, 2);
        assert_eq!(clean.outstanding_stories, 0);
        assert!(inspect_staleness(
            &found,
            ["prompts/a.prompt.md".into(), "prompts/b.prompt.md".into()]
        )
        .is_empty());

        // Edit ONLY tests/b.json expected value; prompt, story, code, contracts untouched.
        let scen_b_edited = r#"{"entry_path":"prompts/b.prompt.md","steps":[{"id":"s1","op":"run","input":{},"checks":{"1":[["result","/ok","=",false]]}}]}"#;
        fs::write(root.join("tests/b.json"), scen_b_edited).unwrap();
        let found2 =
            crate::discovery::discover_project_with_files(&root, Some(&files), true).unwrap();

        let warnings = inspect_staleness(
            &found2,
            ["prompts/a.prompt.md".into(), "prompts/b.prompt.md".into()],
        );
        assert_eq!(warnings.len(), 1, "{warnings:?}");
        assert_eq!(warnings[0].prompt, "prompts/b.prompt.md");
        assert_eq!(warnings[0].kind, "scenario");
        assert_eq!(warnings[0].paths, vec!["tests/b.json"]);

        let stale = plan_stale_stories(&found2, found2.tests(), StaleCheckScope::Auto);
        assert_eq!(stale.total_stories, 2);
        assert_eq!(stale.proved_stories, 1);
        assert_eq!(stale.outstanding_stories, 1);
        assert_eq!(stale.stale_stories[0].story, "user_stories/b.md");
        assert_eq!(stale.stale_tests, vec!["tests/b.json"]);

        // Backward compatibility: a legacy v1 record without `scenarios` still deserializes cleanly.
        let mut legacy = rec_b;
        legacy["prompt_verification"]
            .as_object_mut()
            .unwrap()
            .remove("scenarios");
        fs::write(
            root.join(".pdd/records/prompts/b.json"),
            serde_json::to_string_pretty(&legacy).unwrap(),
        )
        .unwrap();
        let parsed = read_record(&root, ".pdd/records/prompts/b.json", "prompts/b.prompt.md")
            .unwrap()
            .expect("legacy v1 record without scenarios must deserialize");
        assert!(parsed
            .prompt_verification
            .unwrap()
            .hashes
            .scenarios
            .is_none());
        let status_legacy = inspect_staleness(&found2, ["prompts/b.prompt.md".to_string()]);
        assert!(
            status_legacy.iter().all(|w| w.kind != "scenario"),
            "legacy record without scenarios must not trigger false scenario staleness in pdd status: {status_legacy:?}"
        );
        let stale_legacy = plan_stale_stories(&found2, found2.tests(), StaleCheckScope::PromptOnly);
        assert_eq!(stale_legacy.outstanding_stories, 1);
        assert!(stale_legacy.stale_stories[0]
            .reasons
            .iter()
            .any(|r| r.contains("legacy verification record lacks scenario hashes")));
    }

    #[test]
    fn invalidate_failed_story_test_cache_clears_stale_pass_and_syncs_lastfailed() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let cache_dir = root.join(".pdd/cache/test");
        fs::create_dir_all(&cache_dir).unwrap();
        let initial = serde_json::json!({
            "schema_version": 1,
            "epoch": "epoch-abc",
            "generation": 3,
            "stories": {
                "user_stories/snake.md": {
                    "generation": 2,
                    "outcome": "passed",
                    "pass": {
                        "fingerprint": "fp-snake",
                        "engine_sha": "sha-1",
                        "requested_model": "m1",
                        "passed_at": "2026-12-29T00:00:00.000Z",
                        "tests": ["tests/snake.json"],
                        "rows": {}
                    }
                },
                "user_stories/2048.md": {
                    "generation": 3,
                    "outcome": "passed",
                    "pass": {
                        "fingerprint": "fp-2048",
                        "engine_sha": "sha-1",
                        "requested_model": "m1",
                        "passed_at": "2026-12-29T00:00:00.000Z",
                        "tests": ["tests/2048.json"],
                        "rows": {}
                    }
                }
            }
        });
        fs::write(cache_dir.join("stories.json"), format!("{initial}\n")).unwrap();

        let failed: BTreeSet<String> = ["user_stories/snake.md".to_string()].into_iter().collect();
        let count = invalidate_failed_story_test_cache(root, &failed).unwrap();
        assert_eq!(count, 1);

        let updated: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(cache_dir.join("stories.json")).unwrap())
                .unwrap();
        assert_eq!(updated["generation"], 4);
        assert_eq!(updated["epoch"], "epoch-abc");
        assert_eq!(
            updated["stories"]["user_stories/snake.md"]["outcome"],
            "failed"
        );
        assert!(
            updated["stories"]["user_stories/snake.md"]
                .get("pass")
                .is_none(),
            "stale pass must be removed for failed Story: {updated}"
        );
        assert_eq!(
            updated["stories"]["user_stories/2048.md"]["outcome"],
            "passed"
        );
        assert!(
            updated["stories"]["user_stories/2048.md"]
                .get("pass")
                .is_some(),
            "unrelated passing Story must stay intact: {updated}"
        );

        let lastfailed: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(cache_dir.join("lastfailed.json")).unwrap())
                .unwrap();
        assert_eq!(lastfailed["schema_version"], 1);
        assert_eq!(lastfailed["epoch"], "epoch-abc");
        assert_eq!(lastfailed["generation"], 4);
        assert_eq!(lastfailed["stories"]["user_stories/snake.md"], true);
        assert!(lastfailed["stories"].get("user_stories/2048.md").is_none());
    }

    #[test]
    fn invalidate_failed_story_test_cache_is_noop_when_absent_or_symlinked() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let failed: BTreeSet<String> = ["user_stories/snake.md".to_string()].into_iter().collect();
        assert_eq!(
            invalidate_failed_story_test_cache(root, &failed).unwrap(),
            0
        );
        assert!(
            !root.join(".pdd/cache/test").exists(),
            "invalidation must never create .pdd/cache/test/ when absent"
        );

        #[cfg(unix)]
        {
            let outside = tempfile::tempdir().unwrap();
            let outside_file = outside.path().join("stories.json");
            fs::write(&outside_file, r#"{"schema_version":1,"epoch":"e","generation":1,"stories":{"user_stories/snake.md":{"outcome":"passed","pass":{}}}}"#).unwrap();
            fs::create_dir_all(root.join(".pdd/cache/test")).unwrap();
            std::os::unix::fs::symlink(&outside_file, root.join(".pdd/cache/test/stories.json"))
                .unwrap();
            assert_eq!(
                invalidate_failed_story_test_cache(root, &failed).unwrap(),
                0
            );
            assert!(
                fs::read_to_string(&outside_file)
                    .unwrap()
                    .contains("\"passed\""),
                "symlinked cache target must never be mutated"
            );
        }
    }
}
