// Prompt: prompts/cli/pdd-cli.prompt.md

//! Affected-test scoping and indexed-fixture refusal helpers for `pdd test`.

use pdd_core::discovery::{
    is_non_code_pdd_or_doc_path, is_shared_config_manifest, is_story_path, is_test_folder_json,
    plan_affected_ci_scope, prompt_markdown_targets, read_prompt, AffectedCiScopePlan,
    DiscoveredProject, MatchedTest,
};
use pdd_core::ownership::find_owners;
use pdd_core::runtime_scope::{load_runtime_upload_policy, parse_runtime_upload_policy_json};
use pdd_infra::git::{git_exec, git_root, merge_base, split_null_tokens};
use pdd_infra::path::{join_posix, posix_dirname};
use pdd_infra::redact::cause_text;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::path::Path;

pub(super) fn refuse_missing_index(
    tests: &[MatchedTest],
    json: bool,
    selected: impl Fn(&str) -> bool,
) -> Option<i32> {
    for test in tests {
        let Some(refusal) = test.short_refusal().filter(|r| {
            r.code() == "invalid-simulation-binding" && r.section().ends_with(".call_index")
        }) else {
            continue;
        };
        let path = test.path();
        if !selected(path) {
            continue;
        }
        if json {
            let mut problem = serde_json::json!(refusal);
            problem["path"] = serde_json::json!(path);
            let report = serde_json::json!({
                "exit_code": 4, "problems": [problem],
                "rows": [{"test": path, "state": "refused", "refusals": [problem]}],
            });
            let _ = write_stdout_epipe_safe(&format!("{report}\n"));
        } else {
            write_stderr_safe(&format!(
                "{path} [{}]: {}\n",
                refusal.code(),
                refusal.message()
            ));
        }
        return Some(4);
    }
    None
}

pub(super) fn explicit_affected_anchor(cwd: &Path, base_ref: &str) -> Result<String, String> {
    let root = git_root(cwd).ok_or("No Git project root is available.")?;
    let verify_target = format!("{base_ref}^{{commit}}");
    let verified = git_exec(
        &root,
        &[
            "rev-parse",
            "--verify",
            "--quiet",
            "--end-of-options",
            &verify_target,
        ],
    );
    if !verified.ok() {
        return Err(format!(
            "Could not resolve base ref \"{}\" locally.",
            cause_text(base_ref, &[])
        ));
    }
    merge_base(&root, "HEAD", verified.stdout_utf8().trim()).ok_or_else(|| {
        format!(
            "No merge base with \"{}\" is available locally.",
            cause_text(base_ref, &[])
        )
    })
}

pub(super) fn collect_changed_files_from_base(
    root: &Path,
    base_ref: &str,
) -> Result<Vec<String>, String> {
    let verify_target = format!("{base_ref}^{{commit}}");
    let verified = git_exec(root, &["rev-parse", "--verify", "--quiet", &verify_target]);
    if !verified.ok() {
        return Err(format!(
            "Could not resolve base ref \"{}\" locally.",
            cause_text(base_ref, &[])
        ));
    }
    let anchor = merge_base(root, "HEAD", base_ref).unwrap_or_else(|| base_ref.to_string());
    collect_changed_files(root, &anchor)
}

pub(super) fn collect_changed_files(root: &Path, anchor: &str) -> Result<Vec<String>, String> {
    let mut changed = BTreeSet::new();
    let base_diff = git_exec(
        root,
        &[
            "diff",
            "--no-color",
            "--no-renames",
            "--name-only",
            "-z",
            anchor,
            "--",
        ],
    );
    if !base_diff.ok() {
        return Err(format!(
            "Could not diff against base ref \"{}\".",
            cause_text(anchor, &[])
        ));
    }
    for p in split_null_tokens(&base_diff.stdout_utf8()) {
        if !p.is_empty() {
            changed.insert(p);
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
    Ok(changed.into_iter().collect())
}

fn is_ephemeral_pdd_local_artifact(path: &str) -> bool {
    let p = path
        .trim()
        .strip_prefix("./")
        .unwrap_or_else(|| path.trim());
    p == ".pdd/.gitignore"
        || p.starts_with(".pdd/code-test/")
        || p.starts_with(".pdd/cache/")
        || p.starts_with(".pdd/records/")
}

pub(super) fn plan_code_affected_scope(
    root: &Path,
    found: &DiscoveredProject,
    changed: &[String],
) -> AffectedCiScopePlan {
    let filtered_changed: Vec<String> = changed
        .iter()
        .filter(|p| !is_ephemeral_pdd_local_artifact(p))
        .cloned()
        .collect();
    let code_candidates: Vec<String> = filtered_changed
        .iter()
        .filter(|p| !is_non_code_pdd_or_doc_path(p) && !is_shared_config_manifest(p))
        .cloned()
        .collect();
    let mut code_owners: BTreeMap<String, String> = BTreeMap::new();
    if !code_candidates.is_empty() {
        let owners = find_owners(root, &code_candidates, None);
        for row in owners.files() {
            if let Some(owner) = row.owner().filter(|o| o.ends_with(".prompt.md")) {
                code_owners.insert(row.path().to_string(), owner.to_string());
            }
        }
    }

    let mut prompt_deps: HashMap<String, Vec<String>> = HashMap::new();
    for path in found.visible() {
        if !path.ends_with(".prompt.md") {
            continue;
        }
        if let Ok(pr) = read_prompt(root, found.visible_set(), path, found.workspace()) {
            let mut deps = prompt_markdown_targets(pr.text(), path, found.visible_set());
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
                            deps.push(dep);
                        }
                    }
                }
            }
            prompt_deps.insert(path.clone(), deps);
        }
    }

    let mut stories_by_prompt: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for test in found.tests() {
        let mut seeds: BTreeSet<String> = BTreeSet::new();
        if let Some(doc) = test.doc() {
            if let Some(ep) = doc.get("entry_path").and_then(Value::as_str) {
                seeds.insert(ep.to_string());
            }
            if let Some(eps) = doc.get("entry_paths").and_then(Value::as_array) {
                for ep in eps.iter().filter_map(Value::as_str) {
                    seeds.insert(ep.to_string());
                }
            }
            if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
                for s in steps {
                    if let Some(ep) = s.get("entry_path").and_then(Value::as_str) {
                        seeds.insert(ep.to_string());
                    }
                }
            }
        }
        let mut reachable: BTreeSet<String> = seeds.clone();
        let mut queue: VecDeque<String> = seeds.into_iter().collect();
        while let Some(cur) = queue.pop_front() {
            if let Some(deps) = prompt_deps.get(&cur) {
                for dep in deps {
                    if reachable.insert(dep.clone()) {
                        queue.push_back(dep.clone());
                    }
                }
            }
        }
        for prompt_path in reachable {
            stories_by_prompt
                .entry(prompt_path)
                .or_default()
                .push(test.path().to_string());
        }
    }

    plan_affected_ci_scope(&filtered_changed, &code_owners, &stories_by_prompt)
}

pub(super) fn select_tests_affected_by_paths(
    root: &Path,
    found: &DiscoveredProject,
    candidates: &[MatchedTest],
    changed: &[String],
    resolved_include: Option<&[String]>,
    base_anchor: Option<&str>,
) -> Vec<String> {
    if changed.is_empty() {
        return Vec::new();
    }
    let pdd_json_runtime_changed = changed.iter().any(|p| p == "pdd.json")
        && (load_runtime_upload_policy(root)
            .is_ok_and(|p| p.is_configured() || p.include().is_some())
            || base_anchor.is_some_and(|anchor| {
                pdd_infra::git::git_show(root, &format!("{anchor}:pdd.json"))
                    .ok()
                    .and_then(|raw| parse_runtime_upload_policy_json(&raw).ok())
                    .is_some_and(|p| p.is_configured() || p.include().is_some())
            }));
    let included_file_changed = resolved_include.is_some_and(|inc| {
        let inc_set: HashSet<&str> = inc.iter().map(String::as_str).collect();
        changed.iter().any(|p| inc_set.contains(p.as_str()))
    });
    if pdd_json_runtime_changed
        || included_file_changed
        || changed.iter().any(|p| {
            matches!(
                p.as_str(),
                "app-map.json" | "app/app-map.json" | "pdd-workspace.json" | "pdd-source.json"
            )
        })
    {
        return candidates.iter().map(|t| t.path().to_string()).collect();
    }

    let changed_set: HashSet<&str> = changed.iter().map(String::as_str).collect();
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

    candidates
        .iter()
        .filter(|test| {
            let direct_hit = changed_set.contains(test.path())
                || test.story_path().is_some_and(|sp| changed_set.contains(sp));
            let prompt_hit = test.doc().is_some_and(|doc| {
                doc.get("entry_path")
                    .and_then(Value::as_str)
                    .is_some_and(|ep| touched_prompts.contains(ep))
                    || doc
                        .get("steps")
                        .and_then(Value::as_array)
                        .is_some_and(|steps| {
                            steps.iter().any(|s| {
                                s.get("entry_path")
                                    .and_then(Value::as_str)
                                    .is_some_and(|ep| touched_prompts.contains(ep))
                            })
                        })
            });
            direct_hit || prompt_hit
        })
        .map(|t| t.path().to_string())
        .collect()
}
