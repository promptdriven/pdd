//! Story/test selection (`--affected`, `--journeys`, `--explain-bindings`),
//! and inverted native-only dependency detection.

use pdd_core::discovery::{
    discover_project, is_story_path, is_test_folder_json, prompt_markdown_targets, read_prompt,
    DiscoveredProject, MatchedTest,
};
use pdd_core::ownership::find_owners;
use pdd_core::prompt_meta::is_native_only_prompt;
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_exec, merge_base, resolve_default_base_ref, split_null_tokens};
use pdd_infra::path::{is_canonical_repo_path, join_posix, posix_basename, posix_dirname};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::path::Path;
use std::sync::OnceLock;

const EXCLUDED_TEST_DIRS: &[&str] = &[
    "src",
    "node_modules",
    ".git",
    "dist",
    "build",
    "coverage",
    "vendor",
    "fixtures",
    "helpers",
    "examples",
];

fn runnable_test_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\.(?:test|spec)\.(?:m?js|cjs|jsx|m?ts|cts|tsx)$").expect("re")
    })
}

pub fn default_max_calls(doc: &Value) -> u64 {
    let steps = doc
        .get("steps")
        .and_then(Value::as_array)
        .map(Vec::len)
        .unwrap_or(1) as u64;
    let base = steps.saturating_mul(12).saturating_add(12);
    base.clamp(24, 240)
}

fn is_root_journey_story(story_path: &str) -> bool {
    story_path
        .strip_prefix("user_stories/journeys/")
        .is_some_and(|rest| rest.ends_with(".md") && !rest.contains('/') && rest.len() > 3)
}

pub fn select_journeys(tests: &[MatchedTest], selector: Option<&str>) -> Vec<MatchedTest> {
    select_journeys_checked(tests, selector).unwrap_or_default()
}

pub fn select_journeys_checked(
    tests: &[MatchedTest],
    selector: Option<&str>,
) -> Result<Vec<MatchedTest>, String> {
    let candidates: Vec<MatchedTest> = tests
        .iter()
        .filter(|t| t.story_path().is_some_and(is_root_journey_story))
        .cloned()
        .collect();
    let Some(sel) = selector.map(str::trim).filter(|s| !s.is_empty()) else {
        if candidates.is_empty() {
            return Err("No root product journeys found.".to_string());
        }
        return Ok(candidates);
    };
    let clean = sel.trim_start_matches("./");
    let exact: Vec<MatchedTest> = candidates
        .iter()
        .filter(|t| t.path() == clean || t.story_path() == Some(clean))
        .cloned()
        .collect();
    let matches = if !exact.is_empty() {
        exact
    } else {
        candidates
            .iter()
            .filter(|t| {
                let Some(sp) = t.story_path() else {
                    return false;
                };
                let name = posix_basename(sp).strip_suffix(".md").unwrap_or("");
                name == clean
                    || name.starts_with(&format!("{clean}-"))
                    || name.starts_with(&format!("{clean}."))
            })
            .cloned()
            .collect()
    };
    let unique_stories: BTreeSet<&str> =
        matches.iter().filter_map(MatchedTest::story_path).collect();
    if unique_stories.len() != 1 {
        let cand_list: Vec<&str> = candidates
            .iter()
            .filter_map(MatchedTest::story_path)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let cand_str = if cand_list.is_empty() {
            "none".to_string()
        } else {
            cand_list.join(", ")
        };
        let kind = if matches.is_empty() {
            "Unknown"
        } else {
            "Ambiguous"
        };
        return Err(format!("{kind} journey {sel}. Candidates: {cand_str}."));
    }
    Ok(matches)
}

pub fn is_runnable_test_path(raw_path: &str) -> bool {
    let path = raw_path
        .trim()
        .replace('\\', "/")
        .trim_start_matches("./")
        .trim_end_matches('/')
        .to_string();
    if !is_canonical_repo_path(&path) || !runnable_test_re().is_match(posix_basename(&path)) {
        return false;
    }
    let dirs: Vec<&str> = path.split('/').collect();
    if dirs.len() <= 1 {
        return false;
    }
    !dirs[..dirs.len() - 1]
        .iter()
        .any(|d| EXCLUDED_TEST_DIRS.contains(&d.to_ascii_lowercase().as_str()))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GlobalSuiteTrigger {
    pub fallback: bool,
    pub category: Option<String>,
    pub file: Option<String>,
    pub reason: Option<String>,
}

pub fn classify_global_suite_trigger(
    changed_files: Option<&[String]>,
    core_infrastructure: &[String],
) -> GlobalSuiteTrigger {
    let Some(files) = changed_files else {
        return GlobalSuiteTrigger {
            fallback: true,
            category: Some("changed-files-unavailable".to_string()),
            file: None,
            reason: Some("changed files could not be determined safely".to_string()),
        };
    };
    let custom_core: HashSet<String> = core_infrastructure
        .iter()
        .map(|s| {
            s.trim()
                .replace('\\', "/")
                .trim_start_matches("./")
                .trim_end_matches('/')
                .to_string()
        })
        .filter(|s| !s.is_empty())
        .collect();
    for raw in files {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let stripped = trimmed.replace('\\', "/");
        let stripped = stripped.trim_start_matches("./");
        if !is_canonical_repo_path(stripped) {
            return GlobalSuiteTrigger {
                fallback: true,
                category: Some("unsafe-path".to_string()),
                file: Some(trimmed.to_string()),
                reason: Some(format!("unsafe changed path ({trimmed})")),
            };
        }
        let file = stripped.trim_end_matches('/');
        let lower = file.to_ascii_lowercase();
        if lower.starts_with("test/helpers/")
            || lower.starts_with("tests/helpers/")
            || lower.starts_with("__tests__/helpers/")
            || lower.starts_with("test/fixtures/")
            || lower.starts_with("tests/fixtures/")
            || lower.starts_with("__tests__/fixtures/")
        {
            return GlobalSuiteTrigger {
                fallback: true,
                category: Some("global-test-helper".to_string()),
                file: Some(file.to_string()),
                reason: Some(format!("global test helper changed ({file})")),
            };
        }
        if matches!(
            lower.as_str(),
            "package.json"
                | "package-lock.json"
                | "npm-shrinkwrap.json"
                | "pnpm-lock.yaml"
                | "yarn.lock"
                | "bun.lock"
                | "bun.lockb"
                | "pdd.json"
                | "pdd-bindings.json"
                | "tsconfig.json"
                | "jsconfig.json"
                | "cargo.toml"
                | "cargo.lock"
        ) || lower.ends_with("vitest.config.ts")
            || lower.ends_with("vitest.config.js")
            || lower.ends_with("jest.config.js")
        {
            return GlobalSuiteTrigger {
                fallback: true,
                category: Some("package-config".to_string()),
                file: Some(file.to_string()),
                reason: Some(format!("package or runner configuration changed ({file})")),
            };
        }
        if file.starts_with("bin/")
            || file == "crates/pdd-runtime/src/client/mod.rs"
            || file == "prompts/cli/runtime-seam.prompt.md"
            || custom_core.contains(file)
        {
            return GlobalSuiteTrigger {
                fallback: true,
                category: Some("core-shared-infrastructure".to_string()),
                file: Some(file.to_string()),
                reason: Some(format!("core shared infrastructure changed ({file})")),
            };
        }
    }
    GlobalSuiteTrigger {
        fallback: false,
        category: None,
        file: None,
        reason: None,
    }
}

pub fn git_changed_files(root: &Path) -> Option<Vec<String>> {
    let mut changed = BTreeSet::new();
    let base_ref = resolve_default_base_ref(root).unwrap_or_else(|| "HEAD".to_string());
    if let Some(mb) = merge_base(root, "HEAD", &base_ref) {
        let diff = git_exec(
            root,
            &[
                "diff",
                "--no-color",
                "--no-renames",
                "--name-only",
                "-z",
                &mb,
            ],
        );
        if diff.ok() {
            for p in split_null_tokens(&diff.stdout_utf8()) {
                if !p.is_empty() {
                    changed.insert(p);
                }
            }
        }
    }
    for args in [
        &[
            "diff",
            "--no-color",
            "--no-renames",
            "--cached",
            "--name-only",
            "-z",
        ][..],
        &["diff", "--no-color", "--no-renames", "--name-only", "-z"][..],
        &["ls-files", "--others", "--exclude-standard", "-z"][..],
    ] {
        let out = git_exec(root, args);
        if out.ok() {
            for p in split_null_tokens(&out.stdout_utf8()) {
                if !p.is_empty() {
                    changed.insert(p);
                }
            }
        }
    }
    Some(changed.into_iter().collect())
}

/// Select Story scenario tests affected by current Git changes (prompts, Stories, scenarios,
/// or code owned by a prompt via `find_owners`).
pub fn select_affected_stories(root: &Path, found: &DiscoveredProject) -> Vec<MatchedTest> {
    let Some(changed) = git_changed_files(root) else {
        return found.tests().to_vec();
    };
    if changed.is_empty() {
        return found.tests().to_vec();
    }
    let changed_set: HashSet<String> = changed.iter().cloned().collect();

    // Map code changes back to owning prompts.
    let mut touched_prompts: HashSet<String> = changed
        .iter()
        .filter(|p| p.ends_with(".prompt.md"))
        .cloned()
        .collect();
    let code_changes: Vec<String> = changed
        .iter()
        .filter(|p| !p.ends_with(".prompt.md") && !is_story_path(p) && !is_test_folder_json(p))
        .cloned()
        .collect();
    if !code_changes.is_empty() {
        let owners = find_owners(root, &code_changes, None);
        for row in owners.files() {
            if let Some(owner) = row.owner() {
                touched_prompts.insert(owner.to_string());
            }
            for o in row.owners() {
                touched_prompts.insert(o.clone());
            }
        }
    }

    // Build reverse prompt dependency graph so changing a child prompt selects parent entry prompts.
    let mut reverse_prompt_deps: HashMap<String, Vec<String>> = HashMap::new();
    for path in found.visible() {
        if !path.ends_with(".prompt.md") {
            continue;
        }
        if let Ok(pr) = read_prompt(root, found.visible_set(), path, found.workspace()) {
            for dep in prompt_markdown_targets(pr.text(), path, found.visible_set()) {
                reverse_prompt_deps
                    .entry(dep)
                    .or_default()
                    .push(path.clone());
            }
            if let Some(calls) = pr
                .interface_obj()
                .and_then(|o| o.get("calls"))
                .and_then(Value::as_array)
            {
                let dir = posix_dirname(path);
                for c in calls {
                    if let Some(t) = c.get("target").and_then(Value::as_str) {
                        let dep = if t.starts_with("prompts/") {
                            t.to_string()
                        } else {
                            join_posix(dir, t)
                        };
                        if dep.ends_with(".prompt.md") {
                            reverse_prompt_deps
                                .entry(dep)
                                .or_default()
                                .push(path.clone());
                        }
                    }
                }
            }
        }
    }

    let mut queue: VecDeque<String> = touched_prompts.iter().cloned().collect();
    while let Some(cur) = queue.pop_front() {
        if let Some(parents) = reverse_prompt_deps.get(&cur) {
            for p in parents {
                if touched_prompts.insert(p.clone()) {
                    queue.push_back(p.clone());
                }
            }
        }
    }

    // Also include global app-map, bindings, source, or workspace changes as full selection.
    if changed.iter().any(|p| {
        matches!(
            p.as_str(),
            "app-map.json"
                | "app/app-map.json"
                | "pdd-workspace.json"
                | "pdd-bindings.json"
                | "pdd-source.json"
        )
    }) {
        return found.tests().to_vec();
    }

    let mut selected = Vec::new();
    for test in found.tests() {
        let direct_hit = changed_set.contains(test.path())
            || test.story_path().is_some_and(|sp| changed_set.contains(sp));
        let prompt_hit = test.doc().is_some_and(|doc| {
            doc.get("steps")
                .and_then(Value::as_array)
                .is_some_and(|steps| {
                    steps.iter().any(|s| {
                        s.get("entry_path")
                            .and_then(Value::as_str)
                            .is_some_and(|ep| touched_prompts.contains(ep))
                    })
                })
        });
        if direct_hit || prompt_hit {
            selected.push(test.clone());
        }
    }
    selected
}

#[derive(Debug, Clone)]
pub struct InvertedNativeOnlyAdvisory {
    pub test: String,
    pub story: String,
    pub entry_path: String,
    pub native_only_path: String,
}

pub fn find_inverted_native_only_story(
    root: &Path,
    found: &DiscoveredProject,
    selected: &[MatchedTest],
) -> Option<InvertedNativeOnlyAdvisory> {
    for test in selected {
        let Some(doc) = test.doc() else {
            continue;
        };
        let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
            continue;
        };
        let entry_paths: BTreeSet<String> = steps
            .iter()
            .filter_map(|s| s.get("entry_path").and_then(Value::as_str))
            .filter(|p| p.ends_with(".prompt.md"))
            .map(String::from)
            .collect();
        for entry_path in entry_paths {
            if !found.visible_set().contains(&entry_path) {
                continue;
            }
            let Ok(entry_prompt) =
                read_prompt(root, found.visible_set(), &entry_path, found.workspace())
            else {
                continue;
            };
            if entry_prompt.native_only() || is_native_only_prompt(entry_prompt.text()) {
                continue;
            }
            let mut visited: HashSet<String> = HashSet::new();
            visited.insert(entry_path.clone());
            let mut queue: VecDeque<String> = VecDeque::new();
            for t in prompt_markdown_targets(entry_prompt.text(), &entry_path, found.visible_set())
            {
                if !visited.contains(&t) {
                    queue.push_back(t);
                }
            }
            if let Some(calls) = entry_prompt
                .interface_obj()
                .and_then(|o| o.get("calls"))
                .and_then(Value::as_array)
            {
                for c in calls {
                    if let Some(t) = c.get("target").and_then(Value::as_str) {
                        if !visited.contains(t) {
                            queue.push_back(t.to_string());
                        }
                    }
                }
            }
            while let Some(dep_path) = queue.pop_front() {
                if visited.len() >= 64 || !visited.insert(dep_path.clone()) {
                    continue;
                }
                if !found.visible_set().contains(&dep_path) {
                    continue;
                }
                let Ok(dep_prompt) =
                    read_prompt(root, found.visible_set(), &dep_path, found.workspace())
                else {
                    continue;
                };
                if dep_prompt.native_only() || is_native_only_prompt(dep_prompt.text()) {
                    return Some(InvertedNativeOnlyAdvisory {
                        test: test.path().to_string(),
                        story: test.story().to_string(),
                        entry_path,
                        native_only_path: dep_path,
                    });
                }
                for t in prompt_markdown_targets(dep_prompt.text(), &dep_path, found.visible_set())
                {
                    if !visited.contains(&t) {
                        queue.push_back(t);
                    }
                }
            }
        }
    }
    None
}

#[derive(Debug, Clone, Serialize)]
pub struct BindingRow {
    pub prompt: String,
    pub modules: Vec<String>,
    pub source: String,
    pub stories: Vec<String>,
    pub tests: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ExplainBindingsReport {
    pub schema_version: &'static str,
    pub bindings_file: Option<String>,
    pub bindings: Vec<BindingRow>,
    pub warnings: Vec<String>,
}

pub fn explain_bindings(
    root: &Path,
    words: &[String],
) -> Result<ExplainBindingsReport, (i32, String)> {
    let found = discover_project(root, words.is_empty())
        .map_err(|e| (e.exit_code(), e.message().to_string()))?;

    let mut modules_by_prompt: BTreeMap<String, (BTreeSet<String>, BTreeSet<String>)> =
        BTreeMap::new();
    let mut warnings = found.warnings().to_vec();
    let mut bindings_file = None;

    if found.visible_set().contains("pdd-bindings.json") {
        bindings_file = Some("pdd-bindings.json".to_string());
        if let ReadStatus::Ok(bytes) =
            read_regular_bytes(root, "pdd-bindings.json", DEFAULT_MAX_FILE_BYTES, false)
        {
            match serde_json::from_slice::<Value>(&bytes) {
                Ok(val) => {
                    if let Some(mods) = val.get("modules").and_then(Value::as_array) {
                        for item in mods {
                            let Some(p) = item.get("prompt").and_then(Value::as_str) else {
                                continue;
                            };
                            let Some(m) = item.get("module").and_then(Value::as_str) else {
                                continue;
                            };
                            let entry = modules_by_prompt.entry(p.to_string()).or_default();
                            entry.0.insert(m.to_string());
                            entry.1.insert("pdd-bindings.json".to_string());
                        }
                    }
                }
                Err(e) => warnings.push(format!("pdd-bindings.json could not be parsed: {e}")),
            }
        }
    }

    // Also include header-declared owners from visible code files.
    let code_files: Vec<String> = found
        .visible()
        .iter()
        .filter(|p| {
            !p.ends_with(".md")
                && !p.ends_with(".json")
                && (p.starts_with("src/") || p.starts_with("crates/") || p.starts_with("lib/"))
        })
        .cloned()
        .collect();
    if !code_files.is_empty() {
        let report = find_owners(root, &code_files, None);
        for row in report.files() {
            if let Some(owner) = row.owner() {
                let entry = modules_by_prompt.entry(owner.to_string()).or_default();
                entry.0.insert(row.path().to_string());
                entry.1.insert(row.source().unwrap_or("header").to_string());
            }
        }
    }

    // Collect stories and tests referencing each prompt.
    let mut stories_by_prompt: HashMap<String, BTreeSet<String>> = HashMap::new();
    let mut tests_by_prompt: HashMap<String, BTreeSet<String>> = HashMap::new();
    for test in found.tests() {
        if let Some(steps) = test
            .doc()
            .and_then(|d| d.get("steps"))
            .and_then(Value::as_array)
        {
            for st in steps {
                if let Some(ep) = st.get("entry_path").and_then(Value::as_str) {
                    tests_by_prompt
                        .entry(ep.to_string())
                        .or_default()
                        .insert(test.path().to_string());
                    if let Some(sp) = test.story_path() {
                        stories_by_prompt
                            .entry(ep.to_string())
                            .or_default()
                            .insert(sp.to_string());
                    }
                    modules_by_prompt.entry(ep.to_string()).or_default();
                }
            }
        }
    }

    for path in found.visible() {
        if path.ends_with(".prompt.md") {
            modules_by_prompt.entry(path.clone()).or_default();
        }
    }

    let filter_set: HashSet<&str> = words.iter().map(String::as_str).collect();
    let mut bindings = Vec::new();
    for (prompt, (mods, sources)) in modules_by_prompt {
        let stories: Vec<String> = stories_by_prompt
            .remove(&prompt)
            .map(|s| s.into_iter().collect())
            .unwrap_or_default();
        let tests: Vec<String> = tests_by_prompt
            .remove(&prompt)
            .map(|s| s.into_iter().collect())
            .unwrap_or_default();
        if !filter_set.is_empty()
            && !filter_set.iter().any(|w| {
                prompt == *w
                    || prompt.contains(w)
                    || mods.iter().any(|m| m == w || m.contains(w))
                    || stories.iter().any(|s| s == w || s.contains(w))
                    || tests.iter().any(|t| t == w || t.contains(w))
            })
        {
            continue;
        }
        let source = if sources.is_empty() {
            "unmapped".to_string()
        } else {
            sources.into_iter().collect::<Vec<_>>().join(", ")
        };
        bindings.push(BindingRow {
            prompt,
            modules: mods.into_iter().collect(),
            source,
            stories,
            tests,
        });
    }

    Ok(ExplainBindingsReport {
        schema_version: "pdd.bindings.v1",
        bindings_file,
        bindings,
        warnings,
    })
}
