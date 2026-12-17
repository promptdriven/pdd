// Prompt: prompts/cli/scenario-hygiene.prompt.md

use crate::rules::scope::LintScope;
use crate::rules::RawFinding;
use pdd_core::discovery::story_plan::StoryPlan;
use pdd_core::discovery::DiscoveredProject;
use pdd_core::scenario::{
    compile_scenario, criterion_name, extract_negative_probes, extract_story_criteria,
    map_criterion_names, negative_probe_criteria, negative_probe_steps, NegativeProbe,
};
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_exec, git_show};
use pdd_infra::path::{is_canonical_repo_path, join_posix, normalize_posix_path, posix_dirname};
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;
use std::sync::OnceLock;

const PRODUCT_SELECTOR_DOCS: &[&str] = &["product/map.md", "product/plan.md"];

fn scenario_ref_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r#"(?:\]\(([^)\s#?]+\.json)\)|`([^`\s#?]+\.json)`)"#).expect("valid regex")
    })
}

fn format_probe_summary(criteria: &[String], step_ids: &[String]) -> String {
    if !criteria.is_empty() {
        format!("criteria [{}]", criteria.join(", "))
    } else if !step_ids.is_empty() {
        format!("steps [{}]", step_ids.join(", "))
    } else {
        "negative probes".to_string()
    }
}

/// Check explicit single-file lint of a `"phase": "prompt-pr"` companion when
/// an unselected baseline sibling carries negative probes.
pub(crate) fn collect_single_file_delta_probe_findings(
    story_plan: &StoryPlan<'_>,
    single_scenario_target: bool,
) -> Vec<RawFinding> {
    if !single_scenario_target {
        return Vec::new();
    }
    let mut findings = Vec::new();
    for (story_path, planned) in &story_plan.stories {
        if !story_plan.has_selected_prompt_pr(story_path) {
            continue;
        }
        let dropped = story_plan.dropped_negative_probes(story_path);
        if dropped.is_empty() {
            continue;
        }
        let target_path = planned
            .members
            .iter()
            .find(|member| {
                let file = &story_plan.files[*member];
                file.selected && file.phase.is_prompt_pr()
            })
            .map(String::as_str)
            .unwrap_or(story_path.as_str());
        let dropped_list: Vec<String> = dropped
            .iter()
            .map(|src| {
                format!(
                    "{} ({})",
                    src.scenario_path,
                    format_probe_summary(&src.criteria, &src.step_ids)
                )
            })
            .collect();
        findings.push(
            RawFinding::with_fix(
                target_path,
                1,
                12,
                "dropped-negative-probes",
                "Story coverage",
                "warn",
                format!(
                    "Selecting prompt-pr companion {target_path} alone omits baseline negative probes for {story_path}: {}.",
                    dropped_list.join("; ")
                ),
                format!(
                    "Verify the full Story union (for example `pdd test {story_path}` or `pdd lint {story_path}`) so baseline negative probes stay enforced alongside prompt-pr delta checks."
                ),
            )
            .with_rerun("pdd lint"),
        );
    }
    findings
}

fn collect_doc_scenario_refs(
    doc_path: &str,
    text: &str,
    known_scenarios: &BTreeSet<&str>,
) -> Vec<(usize, String)> {
    let mut refs = Vec::new();
    let mut in_fence = false;
    let doc_dir = posix_dirname(doc_path);
    for (idx, line) in text.lines().enumerate() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("```") || trimmed.starts_with("~~~") {
            in_fence = !in_fence;
            continue;
        }
        if in_fence {
            continue;
        }
        for caps in scenario_ref_re().captures_iter(line) {
            let Some(raw) = caps.get(1).or_else(|| caps.get(2)).map(|m| m.as_str()) else {
                continue;
            };
            let raw = raw.trim();
            let repo_norm = normalize_posix_path(raw);
            let resolved = if is_canonical_repo_path(&repo_norm)
                && known_scenarios.contains(repo_norm.as_str())
            {
                Some(repo_norm)
            } else {
                let rel_norm = join_posix(doc_dir, raw);
                (is_canonical_repo_path(&rel_norm) && known_scenarios.contains(rel_norm.as_str()))
                    .then_some(rel_norm)
            };
            if let Some(path) = resolved {
                refs.push((idx + 1, path));
            }
        }
    }
    refs
}

fn scenario_probes_for_path(
    found: &DiscoveredProject,
    story_plan: &StoryPlan<'_>,
    scenario_path: &str,
    cache: &mut HashMap<String, Vec<NegativeProbe>>,
) -> Vec<NegativeProbe> {
    if let Some(cached) = cache.get(scenario_path) {
        return cached.clone();
    }
    if let Some(planned) = story_plan.files.get(scenario_path) {
        cache.insert(scenario_path.to_string(), planned.negative_probes.clone());
        return planned.negative_probes.clone();
    }
    let probes = found
        .tests()
        .iter()
        .find(|t| t.path() == scenario_path)
        .and_then(|t| {
            let doc = t.doc()?;
            let names = map_criterion_names(doc, t.story_source());
            Some(extract_negative_probes(doc, &names))
        })
        .unwrap_or_default();
    cache.insert(scenario_path.to_string(), probes.clone());
    probes
}

/// Check `product/map.md` and `product/plan.md` for narrow companion scenario
/// references that omit a sibling baseline scenario holding negative probes.
pub(crate) fn collect_product_doc_selector_swap_findings(
    root: &Path,
    files: &[String],
    scope: &LintScope,
    found: &DiscoveredProject,
    story_plan: &StoryPlan<'_>,
) -> Vec<RawFinding> {
    let mut members_by_story: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut story_by_scenario: HashMap<&str, &str> = HashMap::new();
    let mut known_scenarios: BTreeSet<&str> = BTreeSet::new();
    for test in found.tests() {
        known_scenarios.insert(test.path());
        if let Some(story) = test.story_path() {
            members_by_story.entry(story).or_default().push(test.path());
            story_by_scenario.insert(test.path(), story);
        }
    }
    if known_scenarios.is_empty() {
        return Vec::new();
    }

    let mut findings = Vec::new();
    let mut probe_cache: HashMap<String, Vec<NegativeProbe>> = HashMap::new();
    for doc_path in PRODUCT_SELECTOR_DOCS {
        if !files.iter().any(|f| f == doc_path) {
            continue;
        }
        let in_scope = scope.is_full_repo()
            || scope.product_plan()
            || scope.direct_files().contains(*doc_path)
            || scope.scoped_files().iter().any(|p| p == doc_path);
        if !in_scope {
            continue;
        }
        let Some(text) = read_safe_utf8(root, doc_path, DEFAULT_MAX_FILE_BYTES) else {
            continue;
        };
        let refs = collect_doc_scenario_refs(doc_path, &text, &known_scenarios);
        if refs.is_empty() {
            continue;
        }
        let mut refs_by_story: BTreeMap<&str, Vec<(usize, String)>> = BTreeMap::new();
        for (line, scen_path) in refs {
            if let Some(&story_path) = story_by_scenario.get(scen_path.as_str()) {
                refs_by_story
                    .entry(story_path)
                    .or_default()
                    .push((line, scen_path));
            }
        }
        for (story_path, story_refs) in refs_by_story {
            let Some(all_members) = members_by_story.get(story_path) else {
                continue;
            };
            if all_members.len() < 2 {
                continue;
            }
            let referenced: BTreeSet<&str> = story_refs.iter().map(|(_, p)| p.as_str()).collect();
            let mut ref_probed_criteria = BTreeSet::new();
            for scen in &referenced {
                let probes = scenario_probes_for_path(found, story_plan, scen, &mut probe_cache);
                ref_probed_criteria.extend(negative_probe_criteria(&probes));
            }
            let mut omitted_baselines = Vec::new();
            for member in all_members {
                if referenced.contains(member) {
                    continue;
                }
                let is_prompt_pr = story_plan
                    .files
                    .get(*member)
                    .map(|f| f.phase.is_prompt_pr())
                    .unwrap_or_else(|| {
                        found
                            .tests()
                            .iter()
                            .find(|t| t.path() == *member)
                            .is_some_and(|t| t.phase().is_prompt_pr())
                    });
                if is_prompt_pr {
                    continue;
                }
                let probes = scenario_probes_for_path(found, story_plan, member, &mut probe_cache);
                if probes.is_empty() {
                    continue;
                }
                let missing_criteria: Vec<String> = negative_probe_criteria(&probes)
                    .into_iter()
                    .filter(|c| !ref_probed_criteria.contains(c))
                    .collect();
                let step_ids: Vec<String> = negative_probe_steps(&probes).into_iter().collect();
                if !missing_criteria.is_empty()
                    || (ref_probed_criteria.is_empty() && !step_ids.is_empty())
                {
                    omitted_baselines.push(format!(
                        "{member} ({})",
                        format_probe_summary(&missing_criteria, &step_ids)
                    ));
                }
            }
            if omitted_baselines.is_empty() {
                continue;
            }
            let (first_line, first_scen) = &story_refs[0];
            findings.push(
                RawFinding::with_fix(
                    *doc_path,
                    *first_line,
                    12,
                    "dropped-negative-probes",
                    "Story coverage",
                    "warn",
                    format!(
                        "{doc_path}:{first_line} selects companion scenario {first_scen} for {story_path} while omitting baseline negative probes in {}.",
                        omitted_baselines.join("; ")
                    ),
                    format!(
                        "Reference the Story ({story_path}) rather than a single companion scenario file so baseline negative probes stay in the Story union."
                    ),
                )
                .with_rerun("pdd lint"),
            );
        }
    }
    findings
}

fn story_stem_from_path(story_path: &str) -> Option<&str> {
    let file = story_path.rsplit('/').next()?;
    file.strip_suffix(".md")
}

fn story_package_prefix(story_path: &str) -> &str {
    for marker in ["user_stories/", "pdd/stories/"] {
        if let Some(pos) = story_path.find(marker) {
            return &story_path[..pos];
        }
    }
    ""
}

fn scenario_matches_story(path: &str, story_path: &str, stem: &str) -> bool {
    let prefix = story_package_prefix(story_path);
    if !prefix.is_empty() && !path.starts_with(prefix) {
        return false;
    }
    if !path.ends_with(".json") {
        return false;
    }
    let in_test_dir = path.split('/').any(|seg| matches!(seg, "test" | "tests"));
    if !in_test_dir {
        return false;
    }
    let Some(file) = path.rsplit('/').next() else {
        return false;
    };
    let Some(name) = file.strip_suffix(".json") else {
        return false;
    };
    name == stem
        || name
            .strip_prefix(stem)
            .is_some_and(|rest| rest.starts_with('.'))
}

fn base_tree_test_paths(root: &Path, base_sha: &str) -> Vec<String> {
    let out = git_exec(root, &["ls-tree", "-r", "--name-only", "-z", base_sha]);
    if !out.ok() {
        return Vec::new();
    }
    out.stdout_utf8()
        .split('\0')
        .filter(|p| {
            !p.is_empty()
                && p.ends_with(".json")
                && p.split('/').any(|seg| matches!(seg, "test" | "tests"))
        })
        .map(str::to_string)
        .collect()
}

/// In `--diff` mode, warn when surviving Story criteria that had negative
/// probes at the base ref lose all negative probes across the Story union on HEAD.
pub(crate) fn collect_diff_dropped_negative_probe_findings(
    root: &Path,
    diff_base_sha: Option<&str>,
    story_plan: &StoryPlan<'_>,
) -> Vec<RawFinding> {
    let Some(base_sha) = diff_base_sha.filter(|s| !s.is_empty()) else {
        return Vec::new();
    };
    if story_plan.stories.is_empty() {
        return Vec::new();
    }
    let base_test_files = base_tree_test_paths(root, base_sha);
    if base_test_files.is_empty() {
        return Vec::new();
    }

    let mut findings = Vec::new();
    for (story_path, planned) in &story_plan.stories {
        let Some(stem) = story_stem_from_path(story_path) else {
            continue;
        };
        let Ok(base_story_text) = git_show(root, &format!("{base_sha}:{story_path}")) else {
            continue;
        };
        let Some(head_story_text) = read_safe_utf8(root, story_path, DEFAULT_MAX_FILE_BYTES) else {
            continue;
        };
        let head_story_criteria: BTreeSet<String> = extract_story_criteria(Some(&head_story_text))
            .into_iter()
            .enumerate()
            .map(|(idx, item)| {
                criterion_name(&item).map_or_else(|| format!("AC{}", idx + 1), str::to_string)
            })
            .collect();
        if head_story_criteria.is_empty() {
            continue;
        }

        let mut base_probed_criteria = BTreeSet::new();
        for base_scen in base_test_files
            .iter()
            .filter(|p| scenario_matches_story(p, story_path, stem))
        {
            let Ok(raw) = git_show(root, &format!("{base_sha}:{base_scen}")) else {
                continue;
            };
            let Ok(parsed) = serde_json::from_str::<Value>(&raw) else {
                continue;
            };
            let compiled = compile_scenario(
                &parsed,
                base_scen,
                Some(story_path.as_str()),
                Some(base_story_text.as_str()),
            );
            if compiled.refusal().is_some() {
                continue;
            }
            let names = map_criterion_names(compiled.doc(), Some(&base_story_text));
            let probes = extract_negative_probes(compiled.doc(), &names);
            base_probed_criteria.extend(negative_probe_criteria(&probes));
        }
        if base_probed_criteria.is_empty() {
            continue;
        }

        let mut head_probed_criteria = BTreeSet::new();
        for member in &planned.members {
            if let Some(file) = story_plan.files.get(member) {
                head_probed_criteria.extend(negative_probe_criteria(&file.negative_probes));
            }
        }
        let dropped: Vec<String> = base_probed_criteria
            .into_iter()
            .filter(|name| {
                head_story_criteria.contains(name) && !head_probed_criteria.contains(name)
            })
            .collect();
        if dropped.is_empty() {
            continue;
        }
        findings.push(
            RawFinding::with_fix(
                story_path.as_str(),
                1,
                12,
                "dropped-negative-probes",
                "Story coverage",
                "warn",
                format!(
                    "Story {story_path} dropped baseline negative probes for surviving criteria: {}.",
                    dropped.join(", ")
                ),
                "Restore negative probes (error/refusal checks, zero-call guards, or failure status checks) in the Story's baseline or companion scenarios so Prompt Space keeps baseline safety coverage.",
            )
            .with_rerun("pdd lint --diff"),
        );
    }
    findings
}

#[cfg(test)]
mod tests {
    use crate::runner::{run_local_lint_buffered, LocalLintRequest};
    use serde_json::Value;
    use std::fs;
    use std::path::Path;
    use std::process::Command;

    fn git(root: &Path, args: &[&str]) {
        let status = Command::new("git")
            .args(args)
            .current_dir(root)
            .status()
            .expect("git command");
        assert!(status.success(), "git {args:?} failed");
    }

    fn init_repo(root: &Path) {
        git(root, &["init", "-q"]);
        git(root, &["config", "user.name", "Test"]);
        git(root, &["config", "user.email", "test@example.com"]);
    }

    fn seed_vault_repo(root: &Path) {
        fs::create_dir_all(root.join("prompts")).unwrap();
        fs::create_dir_all(root.join("user_stories")).unwrap();
        fs::create_dir_all(root.join("tests")).unwrap();
        fs::write(
            root.join("prompts/vault.prompt.md"),
            "# Vault\n\n### `read`\n\nReads a file or returns `path_traversal`.\n\n### `preview`\n\nReturns v2 preview.\n",
        )
        .unwrap();
        fs::write(
            root.join("user_stories/vault.md"),
            "# Vault access\n\nAs an operator, I want safe previews, so that secret paths stay blocked.\n\n## Acceptance criteria\n\n1. **read-file** Reading a normal file returns hello.\n2. **reject-traversal** Reading a traversal path returns path_traversal and performs zero writes.\n3. **preview-v2** Requesting a v2 preview returns v2.\n",
        )
        .unwrap();
        fs::write(
            root.join("tests/vault.json"),
            r#"{
  "entry_path": "prompts/vault.prompt.md",
  "steps": [
    {
      "id": "read-ok",
      "op": "read",
      "input": {"path": "notes.md"},
      "checks": {"read-file": [["result", "/text", "=", "hello"]]}
    },
    {
      "id": "deny-traversal",
      "op": "read",
      "input": {"path": "../secret"},
      "error": "path_traversal",
      "checks": {
        "reject-traversal": [
          ["error", "/code", "=", "path_traversal"],
          ["calls", "fs.write", "=", 0]
        ]
      }
    }
  ]
}
"#,
        )
        .unwrap();
        fs::write(
            root.join("tests/vault.delta.json"),
            r#"{
  "phase": "prompt-pr",
  "entry_path": "prompts/vault.prompt.md",
  "steps": [
    {
      "id": "preview-v2-step",
      "op": "preview",
      "input": {"path": "notes.md", "version": 2},
      "checks": {"preview-v2": [["result", "/version", "=", "v2"]]}
    }
  ]
}
"#,
        )
        .unwrap();
    }

    #[test]
    fn single_file_delta_lint_warns_while_full_story_union_lint_passes_clean() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        init_repo(root);
        seed_vault_repo(root);
        git(root, &["add", "."]);
        git(root, &["commit", "-qm", "base"]);

        // Full repo lint passes with 0 errors and 0 warnings.
        let mut out = String::new();
        let mut err = String::new();
        let rc = run_local_lint_buffered(
            &LocalLintRequest {
                cwd: root,
                words: &[],
                json: true,
                diff: None,
                base_ref: None,
                include_svg: false,
            },
            &mut out,
            &mut err,
        );
        assert_eq!(rc, 0, "out={out} err={err}");
        let full_doc: Value = serde_json::from_str(&out).unwrap();
        assert!(
            full_doc["findings"].as_array().unwrap().is_empty(),
            "full Story union must have zero findings: {full_doc}"
        );

        // Single-file lint of the prompt-pr companion warns about omitted baseline negative probes.
        let mut out2 = String::new();
        let mut err2 = String::new();
        let words = vec!["tests/vault.delta.json".to_string()];
        let rc2 = run_local_lint_buffered(
            &LocalLintRequest {
                cwd: root,
                words: &words,
                json: true,
                diff: None,
                base_ref: None,
                include_svg: false,
            },
            &mut out2,
            &mut err2,
        );
        assert_eq!(rc2, 0, "out={out2} err={err2}");
        let narrow_doc: Value = serde_json::from_str(&out2).unwrap();
        let findings = narrow_doc["findings"].as_array().unwrap();
        assert!(
            findings.iter().any(|f| {
                f["code"] == "dropped-negative-probes"
                    && f["path"] == "tests/vault.delta.json"
                    && f["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("tests/vault.json"))
            }),
            "expected dropped-negative-probes on single-file prompt-pr lint: {narrow_doc}"
        );
    }

    #[test]
    fn product_map_selector_swap_emits_dropped_negative_probes_at_exact_line() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        init_repo(root);
        seed_vault_repo(root);
        fs::create_dir_all(root.join("product")).unwrap();
        fs::write(
            root.join("product/map.md"),
            "# Product map\n\n## Parts\n\n| Part | Folder | What it is |\n|---|---|---|\n| vault | prompts/ | File vault |\n\n## Verification\n\n- Vault scenario: `tests/vault.delta.json`\n",
        )
        .unwrap();
        git(root, &["add", "."]);
        git(root, &["commit", "-qm", "selector swap"]);

        let mut out = String::new();
        let mut err = String::new();
        let rc = run_local_lint_buffered(
            &LocalLintRequest {
                cwd: root,
                words: &[],
                json: true,
                diff: None,
                base_ref: None,
                include_svg: false,
            },
            &mut out,
            &mut err,
        );
        assert_eq!(rc, 0, "out={out} err={err}");
        let doc: Value = serde_json::from_str(&out).unwrap();
        let findings = doc["findings"].as_array().unwrap();
        assert!(
            findings.iter().any(|f| {
                f["code"] == "dropped-negative-probes"
                    && f["path"] == "product/map.md"
                    && f["line"] == 11
                    && f["message"].as_str().is_some_and(|m| {
                        m.contains("tests/vault.json") && m.contains("reject-traversal")
                    })
            }),
            "expected dropped-negative-probes at product/map.md:11: {doc}"
        );
    }

    #[test]
    fn diff_lint_catches_deleted_baseline_negative_probes_on_surviving_criterion() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        init_repo(root);
        seed_vault_repo(root);
        git(root, &["add", "."]);
        git(root, &["commit", "-qm", "base"]);

        // Weakening tests/vault.json by replacing the negative probe with a positive check
        // while keeping `reject-traversal` in the Story must trigger dropped-negative-probes.
        fs::write(
            root.join("tests/vault.json"),
            r#"{
  "entry_path": "prompts/vault.prompt.md",
  "steps": [
    {
      "id": "read-ok",
      "op": "read",
      "input": {"path": "notes.md"},
      "checks": {
        "read-file": [["result", "/text", "=", "hello"]],
        "reject-traversal": [["result", "/text", "=", "hello"]]
      }
    }
  ]
}
"#,
        )
        .unwrap();
        git(root, &["add", "tests/vault.json"]);
        git(root, &["commit", "-qm", "drop negative probe"]);

        let mut out = String::new();
        let mut err = String::new();
        let rc = run_local_lint_buffered(
            &LocalLintRequest {
                cwd: root,
                words: &[],
                json: true,
                diff: Some(Some("HEAD~1")),
                base_ref: Some("HEAD~1"),
                include_svg: false,
            },
            &mut out,
            &mut err,
        );
        assert_eq!(rc, 0, "out={out} err={err}");
        let doc: Value = serde_json::from_str(&out).unwrap();
        let findings = doc["findings"].as_array().unwrap();
        assert!(
            findings.iter().any(|f| {
                f["code"] == "dropped-negative-probes"
                    && f["path"] == "user_stories/vault.md"
                    && f["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("reject-traversal"))
            }),
            "expected diff dropped-negative-probes finding: {doc}"
        );
    }
}
