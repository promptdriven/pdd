// Prompt: prompts/cli/verification-records.prompt.md

use crate::discovery::{contract_refs_from_text, discover_project, DiscoveredProject, MatchedTest};
use crate::ownership::{explicit_code_owners, is_test_owned_path};
use pdd_infra::fs_safe::{
    read_regular_bytes, sha256_regular_file, ReadStatus, DEFAULT_MAX_FILE_BYTES,
};
use pdd_infra::git::git_exec;
use pdd_infra::path::{is_canonical_repo_path, sanitize_one_line};
use pdd_infra::project_metadata::{ensure_project_metadata_ignore, lock_metadata, metadata_path};
use pdd_infra::subprocess::write_stderr_safe;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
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

fn digest(value: &[u8]) -> String {
    format!("{:x}", Sha256::digest(value))
}

fn read(root: &Path, path: &str) -> Option<Vec<u8>> {
    if !repo_path(path) {
        return None;
    }
    match read_regular_bytes(root, path, DEFAULT_MAX_FILE_BYTES, false) {
        ReadStatus::Ok(bytes) => Some(bytes),
        _ => None,
    }
}

fn read_record(root: &Path, prompt: &str) -> Option<Record> {
    let path = record_path(prompt)?;
    metadata_path(root, &path, false).ok()?;
    let ReadStatus::Ok(bytes) = read_regular_bytes(root, &path, MAX_RECORD_BYTES, false) else {
        return None;
    };
    let record: Record = serde_json::from_slice(&bytes).ok()?;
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
    (record.schema_version == SCHEMA_VERSION
        && record.prompt == prompt
        && record.prompt_verification.as_ref().is_none_or(valid_prompt)
        && record.code_verification.as_ref().is_none_or(valid_code))
    .then_some(record)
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
    tracks_code: bool,
}

fn scenario_prompts(test: &MatchedTest) -> BTreeSet<String> {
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

fn related_stories(
    found: &DiscoveredProject,
    paths: &BTreeSet<String>,
) -> BTreeMap<String, Hashes> {
    let mut related: BTreeMap<String, Hashes> = BTreeMap::new();
    let mut story_cache = BTreeMap::new();
    for test in found.tests() {
        if test.problem().is_some() {
            continue;
        }
        let entries = scenario_prompts(test);
        for prompt in entries.intersection(paths) {
            if let Some(story) = test.story_path() {
                if let Some(hash) = story_cache
                    .entry(story)
                    .or_insert_with(|| sha256_regular_file(found.root(), story))
                {
                    related
                        .entry(prompt.clone())
                        .or_default()
                        .insert(story.to_string(), hash.clone());
                }
            }
        }
    }
    related
}

fn collect_hashes(
    found: &DiscoveredProject,
    paths: &BTreeSet<String>,
    code_paths: &BTreeSet<String>,
) -> BTreeMap<String, FileHashes> {
    if paths.is_empty() {
        return BTreeMap::new();
    }
    let mut stories = related_stories(found, paths);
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
            Some((
                path.clone(),
                FileHashes {
                    prompt_sha256: digest(&bytes),
                    contracts,
                    stories: stories.remove(path).unwrap_or_default(),
                    ..FileHashes::default()
                },
            ))
        })
        .collect();

    if !code_paths.is_empty() {
        let visible = found.discovery_visible();
        let candidates: Vec<_> = visible
            .iter()
            .filter(|path| {
                !path.starts_with(".pdd/")
                    && !path.ends_with(".prompt.md")
                    && !is_test_owned_path(path)
                    && !crate::discovery::is_story_path(path)
            })
            .cloned()
            .collect();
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
    pub fn capture(found: &DiscoveredProject, selected: &[MatchedTest], tracks_code: bool) -> Self {
        let scenarios: BTreeMap<_, _> = selected
            .iter()
            .filter_map(|test| {
                let bytes = read(found.root(), test.path())?;
                let prompts = scenario_prompts(test);
                (!prompts.is_empty()).then(|| {
                    (
                        test.path().to_string(),
                        ScenarioInputs {
                            prompts,
                            sha256: digest(&bytes),
                        },
                    )
                })
            })
            .collect();
        let paths: BTreeSet<String> = scenarios
            .values()
            .flat_map(|entry| entry.prompts.iter().cloned())
            .collect();
        let empty = BTreeSet::new();
        let prompts = collect_hashes(found, &paths, if tracks_code { &paths } else { &empty });
        Self {
            root: found.root().to_path_buf(),
            scenarios,
            prompts,
            tracks_code,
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

    fn save(self, scope: VerificationScope, tests: &BTreeSet<String>) -> io::Result<()> {
        let root = fs::canonicalize(&self.root)?;
        let _lock = lock_metadata(&root)?;
        let found =
            discover_project(&root, false).map_err(|err| io::Error::other(err.message()))?;
        let selected: Vec<_> = found
            .tests()
            .iter()
            .filter(|test| tests.contains(test.path()))
            .cloned()
            .collect();
        let current = Self::capture(&found, &selected, self.tracks_code);
        let mut verified = BTreeSet::new();
        let mut changed = BTreeSet::new();
        for test in tests {
            match (self.scenarios.get(test), current.scenarios.get(test)) {
                (Some(before), Some(after)) if before == after => {
                    verified.extend(before.prompts.iter().cloned())
                }
                (Some(before), _) => changed.extend(before.prompts.iter().cloned()),
                _ => {}
            }
        }
        verified.retain(|prompt| {
            !changed.contains(prompt) && self.prompts.get(prompt) == current.prompts.get(prompt)
        });
        if verified.is_empty() {
            return Ok(());
        }
        ensure_project_metadata_ignore(&root)?;

        let mut first_error = None;
        let mut ignored = false;
        for prompt in verified {
            let Some(hashes) = current.prompts.get(&prompt) else {
                continue;
            };
            let path = record_path(&prompt).expect("captured prompt path is canonical");
            if let Err(err) = save_record(&root, &path, &prompt, scope, hashes) {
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
    let previous = read_record(root, prompt);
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
    let mut temp = NamedTempFile::new_in(target.parent().expect("record has a parent"))?;
    // Serializing the JSON value sorts object keys, including keys in the flattened snapshot.
    serde_json::to_writer_pretty(&mut temp, &serde_json::to_value(record)?)?;
    temp.write_all(b"\n")?;
    if temp.as_file().metadata()?.len() > MAX_RECORD_BYTES as u64 {
        return Err(io::Error::other(
            "verification record exceeds the supported size",
        ));
    }
    temp.as_file().sync_all()?;
    metadata_path(root, path, false)?;
    temp.persist(&target)?;
    Ok(())
}

fn changed_paths(before: &Hashes, after: &Hashes) -> Vec<String> {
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
        .filter_map(|prompt| read_record(&root, &prompt).map(|record| (prompt, record)))
        .collect();
    let paths = records.keys().cloned().collect();
    let code_paths = records
        .iter()
        .filter(|(_, record)| record.code_verification.is_some())
        .map(|(prompt, _)| prompt.clone())
        .collect();
    let current = collect_hashes(found, &paths, &code_paths);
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
