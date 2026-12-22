// Prompt: prompts/cli/verification-records.prompt.md

use crate::discovery::{contract_refs_from_text, discover_project, DiscoveredProject, MatchedTest};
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
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use tempfile::NamedTempFile;

const SCHEMA_VERSION: u32 = 1;
const MAX_RECORD_BYTES: usize = 16 * 1024 * 1024;
type Hashes = BTreeMap<String, String>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum VerificationScope {
    Prompt,
    Code,
    Both,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
struct FileHashes {
    code_files: Hashes,
    contracts: Hashes,
    prompt_sha256: String,
    stories: Hashes,
}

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
        && [&hashes.code_files, &hashes.contracts, &hashes.stories]
            .into_iter()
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
    let mut result: BTreeMap<_, _> = paths
        .iter()
        .filter_map(|path| {
            let bytes = read(found.root(), path)?;
            let refs = contract_refs_from_text(
                &String::from_utf8_lossy(&bytes),
                path,
                found.visible_set(),
            );
            let contracts = refs
                .into_iter()
                .filter_map(|contract| {
                    let hash = contract_cache
                        .entry(contract.clone())
                        .or_insert_with(|| sha256_regular_file(found.root(), &contract))
                        .clone()?;
                    Some((contract, hash))
                })
                .collect();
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
            Some((
                path.clone(),
                FileHashes {
                    prompt_sha256: sha256_lf(bytes.as_slice()).ok()?,
                    contracts,
                    stories,
                    ..FileHashes::default()
                },
            ))
        })
        .collect();

    if !code_paths.is_empty() {
        let visible = found.discovery_visible();
        let candidates = code_candidates(visible);
        for (code, owners) in explicit_code_owners(found.root(), visible, &candidates) {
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
        for (prompt, hashes) in verified {
            let path = record_path(&prompt).expect("captured prompt path is canonical");
            if let Err(err) = save_record(&root, &path, &prompt, scope, &hashes) {
                first_error.get_or_insert(err);
            }
            ignored |= git_exec(
                &root,
                &["check-ignore", "--no-index", "--quiet", "--", &path],
            )
            .ok();
        }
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

fn lock_metadata(root: &Path) -> io::Result<File> {
    let path = metadata_path(root, ".pdd/cache/verification-records.lock", true)?;
    let mut options = OpenOptions::new();
    options.read(true).write(true).create(true).truncate(false);
    open_options_nofollow(&mut options);
    let file = options.open(path)?;
    file.lock()?;
    Ok(file)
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
        if before.prompt_sha256 != after.prompt_sha256 {
            warn(
                "prompt",
                vec![prompt.clone()],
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
    }
    warnings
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
}
