// Prompt: prompts/pdd-core/lint.prompt.md

pub mod config;
pub mod diff_spotlight;
pub mod rules;

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::core::discovery::{
    is_candidate_scenario_json_path, is_fixture_project_path, looks_like_pdd_scenario_text,
    match_tests, parse_prompt_metadata, PromptMetadata,
};
use crate::core::lint::config::{parse_lint_config, LintConfig};
use crate::core::lint::diff_spotlight::DiffSpotlightResult;
use crate::core::lint::rules::{evaluate_structural_rules, LintFinding, RuleEvaluationContext};
use crate::core::owner::{header_entries, parse_bindings_json};
use crate::core::paths::{
    format_teaching_diagnostic, is_production_surface_file, is_test_owned_path,
};
use crate::core::svg_lint::validate_svg_structural;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LocalLintCounts {
    pub prompts: usize,
    pub stories: usize,
    pub scenarios: usize,
    pub app_maps: usize,
    pub drawings: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LocalLintReport {
    pub schema_version: String,
    pub ok: bool,
    pub exit_code: i32,
    pub local_only: bool,
    pub summary_line: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub counts: Option<LocalLintCounts>,
    pub problems: Vec<String>,
    pub warnings: Vec<String>,
    pub findings: Vec<LintFinding>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diff: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unmatched: Option<Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunLocalLintInput {
    pub cwd: String,
    pub words: Vec<String>,
    pub diff: bool,
    pub base_ref: Option<String>,
    pub local: bool,
    pub json: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunLocalLintResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    pub output: Option<LocalLintReport>,
}

pub trait LintPorts {
    fn git_files(&mut self, root: &str) -> Option<Vec<String>>;
    fn diff_spotlight(&mut self, root: &str, base_ref: Option<&str>)
        -> Option<DiffSpotlightResult>;
    fn read_file(&mut self, key: &str) -> Option<String>;
    fn read_base_file(&mut self, _root: &str, _base_ref: &str, _rel_path: &str) -> Option<String> {
        None
    }
    fn repo_root_display(&self, cwd: &str) -> String {
        cwd.to_string()
    }
}

fn file_key(cwd: &str, rel_path: &str) -> String {
    format!("{cwd}:{rel_path}")
}

fn stem_of(path: &str) -> String {
    let base = path.rsplit('/').next().unwrap_or(path);
    let bb = base.as_bytes();
    for suf in [".prompt.md", ".md", ".json"] {
        let sb = suf.as_bytes();
        if bb.len() > sb.len() && bb[bb.len() - sb.len()..].eq_ignore_ascii_case(sb) {
            return base[..bb.len() - sb.len()].to_string();
        }
    }
    base.to_string()
}

pub fn run_local_lint<P: LintPorts>(
    input: &RunLocalLintInput,
    ports: &mut P,
) -> RunLocalLintResult {
    let Some(raw_files) = ports.git_files(&input.cwd) else {
        let msg = "Local lint failed to list repository files: pdd could not list the Git files of this repository.. Run inside a Git repository.".to_string();
        if input.json {
            let report = LocalLintReport {
                schema_version: "pdd.local-lint.v1".to_string(),
                ok: false,
                exit_code: 2,
                local_only: true,
                summary_line: msg.clone(),
                counts: None,
                problems: vec![msg],
                warnings: Vec::new(),
                findings: Vec::new(),
                diff: None,
                unmatched: None,
            };
            let out = format!("{}\n", serde_json::to_string_pretty(&report).unwrap());
            return RunLocalLintResult {
                exit_code: 2,
                stdout: out,
                stderr: String::new(),
                output: Some(report),
            };
        }
        return RunLocalLintResult {
            exit_code: 2,
            stdout: String::new(),
            stderr: format!("{msg}\n"),
            output: None,
        };
    };

    let _repo_display = ports.repo_root_display(&input.cwd);
    let mut diff_payload: Option<serde_json::Value> = None;
    let mut all_visible: BTreeSet<String> = raw_files.iter().cloned().collect();

    // Handle --diff [BASE]
    let mut diff_base: Option<String> = None;
    let mut diff_touched: Option<BTreeSet<String>> = None;
    let mut diff_errors: Vec<String> = Vec::new();
    let mut diff_warnings: Vec<String> = Vec::new();
    let mut diff_old_paths: BTreeSet<String> = BTreeSet::new();

    if input.diff {
        match ports.diff_spotlight(&input.cwd, input.base_ref.as_deref()) {
            None => {
                diff_errors.push(format_teaching_diagnostic(
                    "error",
                    "diff",
                    ".",
                    1,
                    "diff-base-unavailable",
                    "Could not resolve local Git merge base for --diff",
                    "pass an explicit local base ref via `--diff <BASE>`",
                    "pdd-core lint --diff",
                ));
            }
            Some(sp) => {
                diff_base = sp.base_ref.clone().or_else(|| input.base_ref.clone());
                let parsed_diff_errs: Vec<serde_json::Value> = sp
                    .errors
                    .iter()
                    .map(|formatted| {
                        // Parse `Error: diff gate: <path>:<line> [<code>] ...`
                        let mut err_path = ".".to_string();
                        let mut err_line = 1usize;
                        let mut err_code = "diff-error".to_string();
                        if let Some(after_cat) = formatted.split(": ").nth(2) {
                            let loc = after_cat.split_whitespace().next().unwrap_or(".");
                            if let Some((p, ln)) = loc.rsplit_once(':') {
                                err_path = p.to_string();
                                err_line = ln.parse().unwrap_or(1);
                            }
                        }
                        if let Some(lb) = formatted.find('[') {
                            if let Some(rb) = formatted[lb + 1..].find(']') {
                                err_code = formatted[lb + 1..lb + 1 + rb].to_string();
                            }
                        }
                        serde_json::json!({
                            "path": err_path,
                            "line": err_line,
                            "code": err_code,
                            "formatted": formatted,
                        })
                    })
                    .collect();
                let changed_entries: Vec<serde_json::Value> = sp
                    .changed_entries
                    .iter()
                    .map(|ce| {
                        serde_json::json!({
                            "status": ce.status,
                            "oldPath": ce.old_path,
                            "newPath": ce.new_path,
                        })
                    })
                    .collect();
                diff_payload = Some(serde_json::json!({
                    "ok": sp.errors.is_empty(),
                    "baseAvailable": true,
                    "baseRef": diff_base,
                    "baseSha": sp.base_sha,
                    "touchedFiles": sp.touched_files,
                    "deletedPaths": sp.deleted_files,
                    "changedEntries": changed_entries,
                    "addedTests": [],
                    "removedTests": [],
                    "movedTests": [],
                    "newSkips": [],
                    "assertionDrops": [],
                    "tableDrops": [],
                    "snapshotEdits": [],
                    "harnessEdits": [],
                    "mockOnlyBoundaryTests": [],
                    "errors": parsed_diff_errs,
                    "advisories": sp.advisories,
                }));
                for del in &sp.deleted_files {
                    all_visible.remove(del);
                    diff_old_paths.insert(del.clone());
                }
                for old_p in &sp.old_paths {
                    diff_old_paths.insert(old_p.clone());
                }
                diff_errors.extend(sp.errors);
                diff_warnings.extend(sp.advisories);
                let touched_set: BTreeSet<String> = sp.touched_files.into_iter().collect();
                for p in &touched_set {
                    if !sp.deleted_files.contains(p) {
                        all_visible.insert(p.clone());
                    }
                }
                if !sp.ok && touched_set.is_empty() && diff_errors.is_empty() {
                    diff_errors.push(format_teaching_diagnostic(
                        "error",
                        "diff",
                        ".",
                        1,
                        "diff-base-unavailable",
                        "Diff spotlight reported an error",
                        "inspect git diff and resolve reported issues",
                        "pdd-core lint --diff",
                    ));
                }
                diff_touched = Some(touched_set);
            }
        }
    }

    let selects_fixture = input
        .words
        .iter()
        .any(|w| is_fixture_project_path(w.trim().trim_start_matches("./")))
        || diff_touched
            .as_ref()
            .is_some_and(|t| t.iter().any(|p| is_fixture_project_path(p)));
    let scoped_visible: BTreeSet<String> = if selects_fixture {
        all_visible.clone()
    } else {
        all_visible
            .iter()
            .filter(|p| !is_fixture_project_path(p))
            .cloned()
            .collect()
    };
    let all_files_vec: Vec<String> = scoped_visible.iter().cloned().collect();
    let matched_all = match_tests(&all_files_vec, &BTreeMap::new(), true);

    let all_prompts: BTreeSet<String> = matched_all.prompts.iter().cloned().collect();
    let all_stories: BTreeSet<String> =
        matched_all.stories.iter().map(|s| s.path.clone()).collect();
    let all_tests: BTreeSet<String> = matched_all.tests.iter().map(|t| t.path.clone()).collect();
    let mut story_by_test: BTreeMap<String, String> = BTreeMap::new();
    for t in &matched_all.tests {
        story_by_test.insert(t.path.clone(), t.story_path.clone());
    }

    // Scope resolution
    let mut full_repo = input.words.is_empty() && !input.diff;
    let mut scoped_prompts = BTreeSet::new();
    let mut scoped_stories = BTreeSet::new();
    let mut scoped_tests = BTreeSet::new();
    let mut scoped_code_files = BTreeSet::new();
    let mut unmatched = Vec::new();

    if !input.words.is_empty() {
        for word in &input.words {
            let trimmed = word.trim().trim_end_matches('/');
            if trimmed == "." {
                full_repo = true;
                continue;
            }
            let mut matched_any = false;
            if all_visible.contains(trimmed) {
                matched_any = true;
                if all_prompts.contains(trimmed) {
                    scoped_prompts.insert(trimmed.to_string());
                } else if all_stories.contains(trimmed) {
                    scoped_stories.insert(trimmed.to_string());
                } else if all_tests.contains(trimmed) {
                    scoped_tests.insert(trimmed.to_string());
                } else {
                    scoped_code_files.insert(trimmed.to_string());
                }
            } else {
                let prefix = format!("{trimmed}/");
                for f in &all_visible {
                    if f.starts_with(&prefix) {
                        matched_any = true;
                        if all_prompts.contains(f) {
                            scoped_prompts.insert(f.clone());
                        } else if all_stories.contains(f) {
                            scoped_stories.insert(f.clone());
                        } else if all_tests.contains(f) {
                            scoped_tests.insert(f.clone());
                        } else {
                            scoped_code_files.insert(f.clone());
                        }
                    }
                }
                if !matched_any {
                    // Basename slug match across prompts, stories, tests
                    let w_stem = stem_of(trimmed);
                    for p in &all_prompts {
                        if stem_of(p) == w_stem || p.ends_with(&format!("/{trimmed}")) {
                            matched_any = true;
                            scoped_prompts.insert(p.clone());
                        }
                    }
                    for s in &all_stories {
                        if stem_of(s) == w_stem || s.ends_with(&format!("/{trimmed}")) {
                            matched_any = true;
                            scoped_stories.insert(s.clone());
                        }
                    }
                    for t in &all_tests {
                        if stem_of(t) == w_stem || t.ends_with(&format!("/{trimmed}")) {
                            matched_any = true;
                            scoped_tests.insert(t.clone());
                        }
                    }
                }
            }
            if !matched_any {
                unmatched.push(word.clone());
            }
        }
    }

    if !unmatched.is_empty() {
        let problems: Vec<String> = unmatched
            .iter()
            .map(|w| format!("No prompt, Story, or test matched \"{w}\". Run `pdd files` to list available Stories and prompts."))
            .collect();
        let summary_line = format!(
            "Lint FAILED: {} unmatched {} validated offline (0 AI calls, 0 network calls)",
            problems.len(),
            if problems.len() == 1 {
                "target"
            } else {
                "targets"
            }
        );
        let stderr = format!("{}\n", problems.join("\n"));
        let report = LocalLintReport {
            schema_version: "pdd.local-lint.v1".to_string(),
            ok: false,
            exit_code: 2,
            local_only: true,
            summary_line,
            counts: None,
            problems,
            warnings: Vec::new(),
            findings: Vec::new(),
            diff: None,
            unmatched: Some(unmatched),
        };
        let stdout = if input.json {
            format!("{}\n", serde_json::to_string_pretty(&report).unwrap())
        } else {
            String::new()
        };
        return RunLocalLintResult {
            exit_code: 2,
            stdout,
            stderr: if input.json { String::new() } else { stderr },
            output: Some(report),
        };
    }

    if full_repo {
        scoped_prompts = all_prompts.clone();
        scoped_stories = all_stories.clone();
        scoped_tests = all_tests.clone();
        for f in &all_visible {
            if !all_prompts.contains(f)
                && !all_stories.contains(f)
                && !all_tests.contains(f)
                && !is_test_owned_path(f)
                && is_production_surface_file(f)
            {
                scoped_code_files.insert(f.clone());
            }
        }
    } else if let Some(ref touched) = diff_touched {
        for f in touched {
            if all_prompts.contains(f) {
                scoped_prompts.insert(f.clone());
            } else if all_stories.contains(f) {
                scoped_stories.insert(f.clone());
            } else if all_tests.contains(f) {
                scoped_tests.insert(f.clone());
            } else if !is_test_owned_path(f) && is_production_surface_file(f) {
                scoped_code_files.insert(f.clone());
            }
        }
        // When prompts were deleted/renamed, check all prompts and code files so dangling refs are caught
        if diff_old_paths
            .iter()
            .any(|p| p.to_ascii_lowercase().ends_with(".prompt.md"))
        {
            scoped_prompts.extend(all_prompts.iter().cloned());
            for f in &all_visible {
                if !is_test_owned_path(f) && is_production_surface_file(f) {
                    scoped_code_files.insert(f.clone());
                }
            }
        }
    }

    // Link paired tests <-> stories in scope
    for t in &matched_all.tests {
        if scoped_stories.contains(&t.story_path) {
            scoped_tests.insert(t.path.clone());
        }
        if scoped_tests.contains(&t.path) {
            scoped_stories.insert(t.story_path.clone());
        }
    }

    // Read needed files
    let mut file_texts: BTreeMap<String, String> = BTreeMap::new();
    let mut files_to_read = BTreeSet::new();
    for f in &all_visible {
        if f.to_ascii_lowercase().ends_with(".prompt.md")
            || f == "product/plan.md"
            || f == "product/map.md"
            || f.ends_with(".ui.svg")
            || f.ends_with(".css")
            || f == "app-map.json"
            || f.ends_with("/app-map.json")
            || (f.starts_with("app/maps/") && f.ends_with(".json"))
            || (f.contains("/app/maps/") && f.ends_with(".json"))
            || f == "pdd.json"
            || f == "pdd-bindings.json"
            || (f.starts_with("rules/lint/") && f.ends_with(".json"))
        {
            files_to_read.insert(f.clone());
        }
    }
    files_to_read.extend(scoped_stories.iter().cloned());
    files_to_read.extend(scoped_tests.iter().cloned());
    files_to_read.extend(scoped_code_files.iter().cloned());

    for rel in &files_to_read {
        if let Some(content) = ports.read_file(&file_key(&input.cwd, rel)) {
            file_texts.insert(rel.clone(), content);
        }
    }

    // In --diff mode, expand touched production code files to their owning prompts (matching JS lint-scope.mjs)
    if input.diff && !full_repo && !scoped_code_files.is_empty() {
        let parsed_bindings = file_texts
            .get("pdd-bindings.json")
            .map(|raw| parse_bindings_json(Some(raw)));
        let mut added_prompts = Vec::new();
        for cf in &scoped_code_files {
            if let Some(ref pb) = parsed_bindings {
                if let Some(entries) = pb.modules.get(cf) {
                    for p in entries.iter().flatten() {
                        if all_prompts.contains(p) {
                            added_prompts.push(p.clone());
                        }
                    }
                }
            }
            if let Some(code_txt) = file_texts.get(cf) {
                for h in header_entries(code_txt, false) {
                    if all_prompts.contains(&h.prompt) {
                        added_prompts.push(h.prompt);
                    }
                }
            }
        }
        for p in added_prompts {
            scoped_prompts.insert(p);
        }
    }

    // Parse lint config + check merge-base trust under --diff
    let pdd_json_raw = file_texts.get("pdd.json").map(String::as_str);
    let extra_rule_files: Vec<(String, String)> = file_texts
        .iter()
        .filter(|(k, _)| k.starts_with("rules/lint/") && k.ends_with(".json"))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let head_cfg = parse_lint_config(pdd_json_raw, &extra_rule_files);

    let mut untrusted_errors = Vec::new();
    let effective_cfg: LintConfig = if input.diff {
        if let Some(ref base) = diff_base {
            let base_pdd = ports.read_base_file(&input.cwd, base, "pdd.json");
            let mut base_rules = Vec::new();
            for (rf, _) in &extra_rule_files {
                if let Some(bc) = ports.read_base_file(&input.cwd, base, rf) {
                    base_rules.push((rf.clone(), bc));
                }
            }
            if base_pdd.is_some() || !base_rules.is_empty() {
                let base_cfg = parse_lint_config(base_pdd.as_deref(), &base_rules);
                for msg in base_cfg.check_untrusted_weakening(&head_cfg) {
                    untrusted_errors.push(format_teaching_diagnostic(
                        "error",
                        "config",
                        "pdd.json",
                        1,
                        "lint-config-untrusted",
                        &msg,
                        "revert lint config weakening edits in the working tree",
                        "pdd-core lint --diff",
                    ));
                }
                base_cfg
            } else {
                head_cfg
            }
        } else {
            head_cfg
        }
    } else {
        head_cfg
    };

    let bindings_raw = file_texts.get("pdd-bindings.json").map(String::as_str);

    let eval_ctx = RuleEvaluationContext {
        all_visible: &all_visible,
        scoped_prompts: &scoped_prompts,
        scoped_stories: &scoped_stories,
        scoped_tests: &scoped_tests,
        scoped_code_files: &scoped_code_files,
        story_by_test: &story_by_test,
        file_texts: &file_texts,
        bindings_raw,
        config: &effective_cfg,
        diff_mode: input.diff,
        full_repo,
    };

    let mut findings = evaluate_structural_rules(&eval_ctx);

    let mut problems: Vec<String> = Vec::new();
    let mut warnings: Vec<String> = Vec::new();

    for e in untrusted_errors {
        findings.push(LintFinding {
            path: "pdd.json".to_string(),
            line: 1,
            code: "lint-config-untrusted".to_string(),
            category: "config".to_string(),
            severity: "error".to_string(),
            message: e.clone(),
            formatted: e.clone(),
        });
    }

    // Compute linked drawings & offline SVG/app-map/scenario advisories (matching svg-layout.mjs)
    let mut linked_drawings = BTreeSet::new();
    let mut drawings_by_prompt: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut svg_structural_warnings: Vec<(String, String)> = Vec::new();
    let svg_prompts: Vec<String> = if full_repo {
        all_visible
            .iter()
            .filter(|f| f.to_ascii_lowercase().ends_with(".prompt.md"))
            .cloned()
            .collect()
    } else {
        scoped_prompts.iter().cloned().collect()
    };
    for p in &svg_prompts {
        if let Some(txt) = file_texts.get(p) {
            let raw_links = crate::core::lint::rules::extract_linked_svg_drawings_pub(p, txt);
            let mut prompt_drawings: Vec<String> = Vec::new();
            for (svg_p, plain_link_only) in raw_links {
                if !all_visible.contains(&svg_p) {
                    continue;
                }
                linked_drawings.insert(svg_p.clone());
                prompt_drawings.push(svg_p.clone());
                if let Some(svg_xml) = file_texts.get(&svg_p) {
                    svg_structural_warnings.extend(validate_svg_structural(
                        p,
                        &svg_p,
                        svg_xml,
                        plain_link_only,
                    ));
                } else {
                    svg_structural_warnings.push((
                        format!("{p}\0{svg_p}\0drawing\0symlink paths are not allowed"),
                        format!("Warning: SVG layout {p} -> {svg_p}: drawing: symlink paths are not allowed."),
                    ));
                }
            }
            prompt_drawings.sort();
            prompt_drawings.dedup();
            if !prompt_drawings.is_empty() {
                drawings_by_prompt.insert(p.clone(), prompt_drawings);
            }
        }
    }

    let app_map_paths: Vec<String> = scoped_visible
        .iter()
        .filter(|f| {
            let l = f.to_ascii_lowercase();
            (l == "app-map.json"
                || l.ends_with("/app-map.json")
                || (l.starts_with("app/maps/") && l.ends_with(".json"))
                || (l.contains("/app/maps/") && l.ends_with(".json")))
                && (full_repo || scoped_tests.contains(*f))
        })
        .cloned()
        .collect();
    let app_map_count = app_map_paths.len();
    let drawing_count = linked_drawings.len();

    let mut keyed_svg_warnings: Vec<(String, String)> = svg_structural_warnings;
    for map_path in &app_map_paths {
        let Some(raw) = file_texts.get(map_path) else {
            continue;
        };
        let Ok(serde_json::Value::Object(obj)) = serde_json::from_str::<serde_json::Value>(raw)
        else {
            continue;
        };
        let top_sheets: Vec<&str> = obj
            .get("stylesheets")
            .and_then(serde_json::Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(serde_json::Value::as_str)
                    .filter(|s| !s.is_empty())
                    .collect()
            })
            .unwrap_or_default();
        if let Some(screens) = obj.get("screens").and_then(serde_json::Value::as_array) {
            for (s_idx, sc) in screens.iter().enumerate() {
                let Some(so) = sc.as_object() else { continue };
                if so.get("format").and_then(serde_json::Value::as_str) != Some("html") {
                    continue;
                }
                let Some(pp) = so.get("prompt_path").and_then(serde_json::Value::as_str) else {
                    continue;
                };
                let Some(prompt_drawings) = drawings_by_prompt.get(pp) else {
                    continue;
                };
                let Some(first_drawing) = prompt_drawings.first() else {
                    continue;
                };
                let screen_sheets: Vec<&str> = so
                    .get("stylesheets")
                    .and_then(serde_json::Value::as_array)
                    .map(|a| {
                        a.iter()
                            .filter_map(serde_json::Value::as_str)
                            .filter(|s| !s.is_empty())
                            .collect()
                    })
                    .unwrap_or_default();
                if top_sheets.is_empty() && screen_sheets.is_empty() {
                    let s_id = so
                        .get("id")
                        .and_then(serde_json::Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(str::to_string)
                        .unwrap_or_else(|| {
                            if s_idx == 0 {
                                "main".to_string()
                            } else {
                                format!("screen-{}", s_idx + 1)
                            }
                        });
                    keyed_svg_warnings.push((
                        format!("{map_path}\0emptycss\0{s_idx}"),
                        format!(
                            "Warning: SVG layout {map_path} -> {pp}: stylesheets: HTML screen \"{s_id}\" links {first_drawing} with no stylesheet in \"stylesheets\"."
                        ),
                    ));
                }
            }
        }
    }

    // Story-reachable plain-Markdown checkable prompt linking kind: native-only prompt (scenario-lint.mjs)
    let mut prompt_meta_cache: BTreeMap<String, PromptMetadata> = BTreeMap::new();
    for f in &all_visible {
        if f.to_ascii_lowercase().ends_with(".prompt.md") {
            if let Some(txt) = file_texts.get(f) {
                prompt_meta_cache.insert(f.clone(), parse_prompt_metadata(f, txt, &all_visible));
            }
        }
    }
    let collect_closure = |start: &str| -> BTreeSet<String> {
        let mut visited = BTreeSet::new();
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(start.to_string());
        while let Some(cur) = queue.pop_front() {
            if !visited.insert(cur.clone()) {
                continue;
            }
            let Some(meta) = prompt_meta_cache.get(&cur) else {
                continue;
            };
            for c in &meta.interface_calls {
                if all_visible.contains(c) {
                    queue.push_back(c.clone());
                }
            }
            if !meta.has_interface {
                for dep in &meta.dependencies {
                    if dep.exists && dep.is_prompt {
                        if let Some(rp) = &dep.resolved_path {
                            if all_visible.contains(rp) {
                                queue.push_back(rp.clone());
                            }
                        }
                    }
                }
            }
        }
        visited
    };
    let mut checkable_entries: BTreeSet<String> = BTreeSet::new();
    for tp in &scoped_tests {
        if is_fixture_project_path(tp) {
            continue;
        }
        let Some(raw) = file_texts.get(tp) else {
            continue;
        };
        let Ok(serde_json::Value::Object(obj)) = serde_json::from_str::<serde_json::Value>(raw)
        else {
            continue;
        };
        let sv = obj
            .get("schema_version")
            .and_then(serde_json::Value::as_str);
        if sv.is_some() && sv != Some("prompt-runtime.program-scenario.v1") {
            continue;
        }
        let is_checkable = |ep: &str| {
            all_visible.contains(ep)
                && ep.ends_with(".prompt.md")
                && !prompt_meta_cache.get(ep).is_some_and(|m| m.native_only)
        };
        if let Some(ep) = obj.get("entry_path").and_then(serde_json::Value::as_str) {
            if is_checkable(ep) {
                checkable_entries.insert(ep.to_string());
            }
        }
        if let Some(steps) = obj.get("steps").and_then(serde_json::Value::as_array) {
            for st in steps {
                if let Some(ep) = st.get("entry_path").and_then(serde_json::Value::as_str) {
                    if is_checkable(ep) {
                        checkable_entries.insert(ep.to_string());
                    }
                }
            }
        }
    }
    let mut story_reachable: BTreeSet<String> = BTreeSet::new();
    for entry in &checkable_entries {
        let cl = collect_closure(entry);
        if full_repo || cl.iter().any(|p| scoped_prompts.contains(p)) {
            story_reachable.extend(cl);
        }
    }
    for p in &story_reachable {
        if !full_repo && !scoped_prompts.contains(p) {
            continue;
        }
        let Some(meta) = prompt_meta_cache.get(p) else {
            continue;
        };
        if meta.native_only || meta.has_interface {
            continue;
        }
        for dep in collect_closure(p) {
            if dep == *p {
                continue;
            }
            if prompt_meta_cache.get(&dep).is_some_and(|m| m.native_only) {
                keyed_svg_warnings.push((
                    format!("{p}\0native\0{dep}"),
                    format!(
                        "Warning: {p}: checkable prompt links kind: native-only prompt {dep} (invert the dependency and inject a <port>.<op> port so Story checks do not skip)"
                    ),
                ));
            }
        }
    }
    keyed_svg_warnings.sort_by(|a, b| a.0.cmp(&b.0));
    let mut seen_warnings = BTreeSet::new();
    for (_, wtext) in keyed_svg_warnings {
        if seen_warnings.insert(wtext.clone()) {
            warnings.push(wtext);
        }
    }

    for f in &findings {
        if f.severity == "error" {
            problems.push(f.formatted.clone());
        } else if seen_warnings.insert(f.formatted.clone()) {
            warnings.push(f.formatted.clone());
        }
    }

    for de in diff_errors {
        if !problems.contains(&de) {
            problems.push(de);
        }
    }
    for dw in diff_warnings {
        if seen_warnings.insert(dw.clone()) {
            warnings.push(dw);
        }
    }

    let err_count = problems.len();
    let warn_count = warnings.len();
    let exit_code = if err_count == 0 { 0 } else { 1 };
    let ok = exit_code == 0;
    let scenario_count = scoped_tests
        .iter()
        .filter(|sc| {
            is_candidate_scenario_json_path(sc, true)
                && file_texts
                    .get(*sc)
                    .is_some_and(|raw| looks_like_pdd_scenario_text(raw))
        })
        .count();
    let counts = LocalLintCounts {
        prompts: scoped_prompts.len(),
        stories: scoped_stories.len(),
        scenarios: scenario_count,
        app_maps: app_map_count,
        drawings: drawing_count,
    };
    let story_scenario_count = counts.stories + counts.scenarios;
    let status_label = if ok { "Lint OK" } else { "Lint FAILED" };
    let summary_line = format!(
        "{status_label}: {} prompt(s), {story_scenario_count} story/scenario(s), {} app-map(s), {} drawing(s) validated offline ({} {}, {} {})",
        counts.prompts,
        counts.app_maps,
        counts.drawings,
        err_count,
        if err_count == 1 { "error" } else { "errors" },
        warn_count,
        if warn_count == 1 {
            "warning"
        } else {
            "warnings"
        }
    );

    let report = LocalLintReport {
        schema_version: "pdd.local-lint.v1".to_string(),
        ok,
        exit_code,
        local_only: true,
        summary_line: summary_line.clone(),
        counts: Some(counts),
        problems: problems.clone(),
        warnings: warnings.clone(),
        findings,
        diff: diff_payload,
        unmatched: None,
    };

    let (stdout, stderr) = if input.json {
        (
            format!("{}\n", serde_json::to_string_pretty(&report).unwrap()),
            String::new(),
        )
    } else {
        let mut out = format!("{summary_line}\n");
        for w in &warnings {
            out.push_str(w);
            out.push('\n');
        }
        let mut err = String::new();
        for p in &problems {
            err.push_str(p);
            err.push('\n');
        }
        (out, err)
    };

    RunLocalLintResult {
        exit_code,
        stdout,
        stderr,
        output: Some(report),
    }
}
