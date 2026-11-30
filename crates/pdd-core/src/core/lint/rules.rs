// Prompt: prompts/pdd-core/lint.prompt.md

use std::collections::{BTreeMap, BTreeSet};

use regex::Regex;
use serde::{Deserialize, Serialize};

use crate::core::discovery::{
    detect_fence_open, is_candidate_scenario_json_path, is_fence_close, parse_prompt_metadata,
    FenceState, PromptMetadata,
};
use crate::core::glob::matches_glob;
use crate::core::lint::config::LintConfig;
use crate::core::owner::{header_entries, parse_bindings_json};
use crate::core::paths::{
    format_teaching_detail, format_teaching_diagnostic, is_production_surface_file,
    is_test_owned_path, is_test_prompt_path, resolve_relative_repo_path,
};
use crate::core::scenario_preflight::{preflight_app_map_json, preflight_scenario_json};
use crate::core::story_lint::{is_lintable_story_path, lint_story};

pub const DEFAULT_SCENARIO_MAX_STEPS: usize = 15;
pub const DEFAULT_SCENARIO_MAX_WORLD_BYTES: usize = 16_384;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LintFinding {
    pub path: String,
    pub line: usize,
    pub code: String,
    pub category: String,
    pub severity: String,
    pub message: String,
    pub formatted: String,
}

#[derive(Debug, Clone)]
struct OrderedFinding {
    order: u8,
    finding: LintFinding,
}

struct FindingSpec<'a> {
    default_sev: &'a str,
    order: u8,
    category: &'a str,
    path: &'a str,
    line: usize,
    code: &'a str,
    detail: &'a str,
    fix: Option<&'a str>,
    rerun: &'a str,
    teaching_in_message: bool,
}

fn push_finding(out: &mut Vec<OrderedFinding>, cfg: &LintConfig, spec: FindingSpec<'_>) {
    let Some(eff_sev) = cfg.effective_severity(spec.code, spec.default_sev) else {
        return;
    };
    let line_num = spec.line.max(1);
    let sev_label = if eff_sev.eq_ignore_ascii_case("error") {
        "Error"
    } else {
        "Warning"
    };
    let (message, formatted) = if spec.teaching_in_message {
        let fix = spec.fix.unwrap_or("");
        let msg = format_teaching_detail(spec.detail, fix, spec.rerun);
        let fmt = format!(
            "{sev_label}: {}: {}:{line_num} [{}] {msg}",
            spec.category, spec.path, spec.code
        );
        (msg, fmt)
    } else if let Some(fix) = spec.fix {
        let fmt = format_teaching_diagnostic(
            eff_sev,
            spec.category,
            spec.path,
            line_num,
            spec.code,
            spec.detail,
            fix,
            spec.rerun,
        );
        (spec.detail.to_string(), fmt)
    } else {
        let fmt = format!(
            "{sev_label}: {}: {}:{line_num} [{}] {}",
            spec.category, spec.path, spec.code, spec.detail
        );
        (spec.detail.to_string(), fmt)
    };
    out.push(OrderedFinding {
        order: spec.order,
        finding: LintFinding {
            path: spec.path.to_string(),
            line: line_num,
            code: spec.code.to_string(),
            category: spec.category.to_string(),
            severity: eff_sev.to_string(),
            message,
            formatted,
        },
    });
}

fn extract_linked_svg_drawings(prompt_path: &str, text: &str) -> Vec<(String, bool)> {
    let mut found: BTreeMap<String, bool> = BTreeMap::new();
    let mut fence: Option<FenceState> = None;
    let mut in_deps = false;
    let mut in_details = false;

    for line in text.lines() {
        let trimmed = line.trim();
        let lower_t = trimmed.to_ascii_lowercase();
        if lower_t.contains("<details") && lower_t.contains("runtime interface") {
            in_details = !lower_t.contains("</details>");
            continue;
        }
        if in_details {
            if lower_t.contains("</details>") {
                in_details = false;
            }
            continue;
        }
        if let Some(open) = fence {
            if is_fence_close(line, open) {
                fence = None;
            }
            continue;
        }
        if let Some((f, _)) = detect_fence_open(line) {
            fence = Some(f);
            continue;
        }
        if let Some(rest) = line.strip_prefix("## ") {
            in_deps = rest.trim().eq_ignore_ascii_case("dependencies");
            continue;
        }

        let bytes = line.as_bytes();
        let mut i = 0;
        let mut in_code = false;
        while i < bytes.len() {
            if bytes[i] == b'`' {
                in_code = !in_code;
                i += 1;
                continue;
            }
            if in_code {
                i += 1;
                continue;
            }
            let is_img = bytes[i] == b'!' && i + 1 < bytes.len() && bytes[i + 1] == b'[';
            let is_link = bytes[i] == b'[';
            if is_img || is_link {
                let bracket_start = if is_img { i + 1 } else { i };
                if let Some(close_b) = line[bracket_start + 1..].find(']') {
                    let close_idx = bracket_start + 1 + close_b;
                    if close_idx + 1 < bytes.len() && bytes[close_idx + 1] == b'(' {
                        if let Some(close_p) = line[close_idx + 2..].find(')') {
                            let target = line[close_idx + 2..close_idx + 2 + close_p]
                                .trim()
                                .split('#')
                                .next()
                                .unwrap_or("")
                                .trim();
                            if target.to_ascii_lowercase().ends_with(".ui.svg") {
                                if let Some(resolved) =
                                    resolve_relative_repo_path(prompt_path, target)
                                {
                                    let is_plain = !is_img && !in_deps;
                                    found
                                        .entry(resolved)
                                        .and_modify(|prev| *prev = *prev && is_plain)
                                        .or_insert(is_plain);
                                }
                            }
                            i = close_idx + 2 + close_p + 1;
                            continue;
                        }
                    }
                }
            }
            i += 1;
        }
    }
    found.into_iter().collect()
}

fn companion_path_hint(scenario_path: &str) -> String {
    let norm = scenario_path.trim_start_matches("./");
    let (dir, base) = match norm.rsplit_once('/') {
        Some((d, b)) => (d, b),
        None => ("tests", norm),
    };
    let without_ext = if base.to_ascii_lowercase().ends_with(".json") {
        &base[..base.len() - 5]
    } else {
        base
    };
    let story_stem = match without_ext.find('.') {
        Some(idx) if idx > 0 => &without_ext[..idx],
        _ => {
            if without_ext.is_empty() {
                "story"
            } else {
                without_ext
            }
        }
    };
    let prefix = if dir.is_empty() || dir == "." {
        "tests"
    } else {
        dir
    };
    format!("{prefix}/{story_stem}.<focus>.json")
}

fn parse_plan_declared_prompts(plan_text: &str) -> (bool, Vec<(String, usize)>) {
    let mut in_prompts = false;
    let mut has_section = false;
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut declared: Vec<(String, usize)> = Vec::new();
    let mut fence: Option<FenceState> = None;

    for (idx, raw_line) in plan_text.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        if let Some(open) = fence {
            if is_fence_close(line, open) {
                fence = None;
            }
            continue;
        }
        if let Some((f, _)) = detect_fence_open(line) {
            fence = Some(f);
            continue;
        }
        let trimmed = line.trim_start();
        if let Some(h2) = trimmed.strip_prefix("##") {
            if h2.starts_with([' ', '\t']) {
                let heading = h2.trim();
                in_prompts = heading.eq_ignore_ascii_case("prompts");
                if in_prompts {
                    has_section = true;
                }
                continue;
            }
        }
        if !in_prompts {
            continue;
        }
        for tok in line.split(|c: char| {
            c.is_whitespace()
                || matches!(
                    c,
                    '`' | '('
                        | ')'
                        | '['
                        | ']'
                        | '{'
                        | '}'
                        | '"'
                        | '\''
                        | '<'
                        | '>'
                        | '|'
                        | ','
                        | ';'
                )
        }) {
            let mut clean = tok.trim();
            while clean.ends_with('.') || clean.ends_with(':') || clean.ends_with('*') {
                if clean.ends_with(".prompt.md") {
                    break;
                }
                clean = &clean[..clean.len() - 1];
            }
            clean = clean.trim_start_matches('*');
            let clean = clean.split('#').next().unwrap_or("");
            if clean.ends_with(".prompt.md")
                && !clean.contains("://")
                && clean.len() > ".prompt.md".len()
            {
                let norm = clean.trim_start_matches("./");
                if !norm.is_empty() && seen.insert(norm.to_string()) {
                    declared.push((norm.to_string(), line_no));
                }
            }
        }
    }
    (has_section, declared)
}

pub struct RuleEvaluationContext<'a> {
    pub all_visible: &'a BTreeSet<String>,
    pub scoped_prompts: &'a BTreeSet<String>,
    pub scoped_stories: &'a BTreeSet<String>,
    pub scoped_tests: &'a BTreeSet<String>,
    pub scoped_code_files: &'a BTreeSet<String>,
    pub story_by_test: &'a BTreeMap<String, String>,
    pub file_texts: &'a BTreeMap<String, String>,
    pub bindings_raw: Option<&'a str>,
    pub config: &'a LintConfig,
    pub diff_mode: bool,
    pub full_repo: bool,
}

pub fn evaluate_structural_rules(ctx: &RuleEvaluationContext<'_>) -> Vec<LintFinding> {
    let mut findings: Vec<OrderedFinding> = Vec::new();
    let cfg = ctx.config;

    // 0. Config errors (non-suppressible)
    for err in &cfg.errors {
        push_finding(
            &mut findings,
            cfg,
            FindingSpec {
                default_sev: "error",
                order: 0,
                category: "config",
                path: "pdd.json",
                line: 1,
                code: "lint-config-invalid",
                detail: err,
                fix: Some("fix the invalid lint configuration JSON/schema"),
                rerun: "pdd lint",
                teaching_in_message: false,
            },
        );
    }

    // 1. Parse all visible prompt metadata and build full relative-link prompt graph
    let mut prompt_meta: BTreeMap<String, PromptMetadata> = BTreeMap::new();
    let mut adj: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut edge_line: BTreeMap<(String, String), usize> = BTreeMap::new();

    for p in ctx.all_visible {
        if !p.to_ascii_lowercase().ends_with(".prompt.md") {
            continue;
        }
        let Some(text) = ctx.file_texts.get(p) else {
            continue;
        };
        let meta = parse_prompt_metadata(p, text, ctx.all_visible);
        let mut next_prompts: BTreeSet<String> = BTreeSet::new();
        for link in &meta.all_links {
            if !link.exists || !link.is_prompt || link.in_caller_navigation {
                continue;
            }
            let Some(ref target) = link.resolved_path else {
                continue;
            };
            let target_clean = target.trim_end_matches('/').to_string();
            if target_clean == *p {
                continue;
            }
            next_prompts.insert(target_clean.clone());
            let key = (p.clone(), target_clean);
            if !edge_line.contains_key(&key) || link.in_dependencies {
                edge_line.insert(key, link.line);
            }
        }
        adj.insert(p.clone(), next_prompts.into_iter().collect());
        prompt_meta.insert(p.clone(), meta);
    }

    // 2. Ownership index (needed for prompt-missing-dependencies `hasOwnedCode` & header rules)
    let parsed_bindings = parse_bindings_json(ctx.bindings_raw);
    let mut owned_by_prompt: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for code_path in ctx.scoped_code_files {
        if code_path.to_ascii_lowercase().ends_with(".prompt.md")
            || is_test_owned_path(code_path)
            || !is_production_surface_file(code_path)
        {
            continue;
        }
        let Some(text) = ctx.file_texts.get(code_path) else {
            continue;
        };
        let raw_headers = header_entries(text, false);
        let mut explicit_owners = BTreeSet::new();

        if let Some(b_list) = parsed_bindings.modules.get(code_path) {
            for bp in b_list.iter().flatten() {
                explicit_owners.insert(bp.clone());
                if !ctx.all_visible.contains(bp) {
                    push_finding(
                        &mut findings,
                        cfg,
                        FindingSpec {
                            default_sev: "error",
                            order: 1,
                            category: "prompt ownership",
                            path: code_path,
                            line: 1,
                            code: "broken-prompt-header",
                            detail: &format!(
                                "Binding in pdd-bindings.json references \"{bp}\", which does not exist as a Git-visible file"
                            ),
                            fix: Some(
                                "Update pdd-bindings.json to point to an existing .prompt.md file",
                            ),
                            rerun: "pdd lint",
                            teaching_in_message: true,
                        },
                    );
                }
            }
        }

        for rh in &raw_headers {
            explicit_owners.insert(rh.prompt.clone());
            if !ctx.all_visible.contains(&rh.prompt) {
                push_finding(
                    &mut findings,
                    cfg,
                    FindingSpec {
                        default_sev: "error",
                        order: 1,
                        category: "prompt ownership",
                        path: code_path,
                        line: rh.line,
                        code: "broken-prompt-header",
                        detail: &format!(
                            "Prompt header in {code_path} references \"{}\", which does not exist as a Git-visible file",
                            rh.prompt
                        ),
                        fix: Some(&format!(
                            "Update the `// Prompt:` / `// Generated from` header in {code_path}:{} to an existing .prompt.md path or remove it",
                            rh.line
                        )),
                        rerun: "pdd lint",
                        teaching_in_message: true,
                    },
                );
            }
        }

        for owner in &explicit_owners {
            owned_by_prompt
                .entry(owner.clone())
                .or_default()
                .push(code_path.clone());
        }

        let valid_owners: Vec<String> = explicit_owners
            .iter()
            .filter(|o| ctx.all_visible.contains(*o))
            .cloned()
            .collect();
        if valid_owners.len() >= 2 {
            push_finding(
                &mut findings,
                cfg,
                FindingSpec {
                    default_sev: "warn",
                    order: 2,
                    category: "prompt ownership",
                    path: code_path,
                    line: 1,
                    code: "duplicate-owner",
                    detail: &format!(
                        "{code_path} is explicitly owned by {} prompts ({}); one prompt should own each file",
                        valid_owners.len(),
                        valid_owners.join(", ")
                    ),
                    fix: Some(&format!(
                        "Keep a single owning prompt for {code_path} by removing duplicate Prompt headers or pdd-bindings.json entries"
                    )),
                    rerun: "pdd lint",
                    teaching_in_message: true,
                },
            );
        }
    }

    // 3. Prompt structural & dependency checks
    for p in ctx.scoped_prompts {
        if is_test_prompt_path(p) {
            let sev = if ctx.diff_mode { "error" } else { "warn" };
            push_finding(
                &mut findings,
                cfg,
                FindingSpec {
                    default_sev: sev,
                    order: 1,
                    category: "prompt ownership",
                    path: p,
                    line: 1,
                    code: "misplaced-test-prompt",
                    detail: "Tests must not have .prompt.md owners. Prompts own production modules, not test files.",
                    fix: Some(&format!(
                        "Delete {p} and keep test assertions in native test files"
                    )),
                    rerun: "pdd lint",
                    teaching_in_message: false,
                },
            );
        }

        let Some(meta) = prompt_meta.get(p) else {
            continue;
        };
        let text = ctx.file_texts.get(p).map(String::as_str).unwrap_or("");

        if let Some((line, msg)) = &meta.frontmatter_error {
            push_finding(
                &mut findings,
                cfg,
                FindingSpec {
                    default_sev: "error",
                    order: 0,
                    category: "prompt",
                    path: p,
                    line: *line,
                    code: "prompt-frontmatter-invalid",
                    detail: msg,
                    fix: Some(
                        "use valid YAML frontmatter (only `kind: native-only` with a non-empty `reason` is allowed)",
                    ),
                    rerun: "pdd lint",
                    teaching_in_message: false,
                },
            );
        }

        if !meta.has_title {
            push_finding(
                &mut findings,
                cfg,
                FindingSpec {
                    default_sev: "warn",
                    order: 0,
                    category: "prompt structure",
                    path: p,
                    line: 1,
                    code: "prompt-missing-title",
                    detail: "Prompt has no top-level \"# <Title>\" heading. Start every prompt with \"# <Title>\" and a plain-English opening sentence.",
                    fix: Some(&format!("Add a top-level \"# <Title>\" heading to line 1 of {p}")),
                    rerun: "pdd lint",
                    teaching_in_message: false,
                },
            );
        }

        if !meta.has_dependencies_heading {
            let has_owned_code = owned_by_prompt.get(p).is_some_and(|list| !list.is_empty());
            let has_peer_link = meta.all_links.iter().any(|l| l.is_prompt);
            let mut non_appearance_h2 = 0usize;
            let mut fence: Option<FenceState> = None;
            for line in text.lines() {
                if let Some(open) = fence {
                    if is_fence_close(line, open) {
                        fence = None;
                    }
                    continue;
                }
                if let Some((f, _)) = detect_fence_open(line) {
                    fence = Some(f);
                    continue;
                }
                let t = line.trim_start();
                if let Some(h2) = t.strip_prefix("##") {
                    if h2.starts_with([' ', '\t']) {
                        let ht = h2.trim().to_ascii_lowercase();
                        if !ht.starts_with("appearance") && ht != "runtime interface" {
                            non_appearance_h2 += 1;
                        }
                    }
                }
            }
            if has_owned_code || meta.has_interface || has_peer_link || non_appearance_h2 >= 2 {
                push_finding(
                    &mut findings,
                    cfg,
                    FindingSpec {
                        default_sev: "warn",
                        order: 1,
                        category: "prompt structure",
                        path: p,
                        line: 1,
                        code: "prompt-missing-dependencies",
                        detail: "Prompt has no \"## Dependencies\" section. Add \"## Dependencies\" listing peer prompt links (or \"None.\" when standalone).",
                        fix: Some(&format!("Add a \"## Dependencies\" section to {p}")),
                        rerun: "pdd lint",
                        teaching_in_message: false,
                    },
                );
            }
        }

        let mut seen_inverted: BTreeSet<String> = BTreeSet::new();
        for link in &meta.all_links {
            if !link.exists {
                let code = if link.in_dependencies {
                    "broken-dependency-link"
                } else {
                    "broken-relative-link"
                };
                let category = if link.in_dependencies {
                    "prompt dependency"
                } else {
                    "prompt link"
                };
                let target_disp = link.resolved_path.as_deref().unwrap_or(&link.raw_target);
                let kind_word = if link.in_dependencies {
                    "Dependency"
                } else {
                    "Relative"
                };
                push_finding(
                    &mut findings,
                    cfg,
                    FindingSpec {
                        default_sev: "error",
                        order: 2,
                        category,
                        path: p,
                        line: link.line,
                        code,
                        detail: &format!(
                            "{kind_word} link \"{}\" resolves to \"{target_disp}\", which is not a Git-visible file or directory in this repository",
                            link.raw_target
                        ),
                        fix: Some(&format!(
                            "Update or remove the broken link \"{}\" in {p}:{}",
                            link.raw_target, link.line
                        )),
                        rerun: "pdd lint",
                        teaching_in_message: true,
                    },
                );
            } else if link.in_dependencies && !meta.native_only && link.is_prompt {
                if let Some(target_path) = &link.resolved_path {
                    let target_clean = target_path.trim_end_matches('/');
                    if target_clean != p
                        && !seen_inverted.contains(target_clean)
                        && prompt_meta
                            .get(target_clean)
                            .is_some_and(|tm| tm.native_only)
                    {
                        seen_inverted.insert(target_clean.to_string());
                        push_finding(
                            &mut findings,
                            cfg,
                            FindingSpec {
                                default_sev: "warn",
                                order: 3,
                                category: "prompt dependency",
                                path: p,
                                line: link.line,
                                code: "inverted-native-only-dependency",
                                detail: &format!(
                                    "Checkable prompt \"{p}\" depends on native-only prompt \"{target_clean}\" (layering inversion: pure/checkable domain prompts must not import native-only host/IO adapters)"
                                ),
                                fix: Some(&format!(
                                    "Invert the dependency by declaring an injected port in {p} and having {target_clean} depend on {p} instead, or mark {p} with `kind: native-only` if it genuinely owns host IO"
                                )),
                                rerun: "pdd lint",
                                teaching_in_message: true,
                            },
                        );
                    }
                }
            }
        }
    }

    // 4. Prompt dependency cycles (exact JS DFS over all non-caller-nav relative .prompt.md links)
    {
        let mut state: BTreeMap<String, u8> = BTreeMap::new();
        let mut stack: Vec<String> = Vec::new();
        let mut reported: BTreeSet<(String, String)> = BTreeSet::new();

        #[allow(clippy::too_many_arguments)]
        fn dfs_cycles(
            u: &str,
            adj: &BTreeMap<String, Vec<String>>,
            edge_line: &BTreeMap<(String, String), usize>,
            target_set: &BTreeSet<String>,
            state: &mut BTreeMap<String, u8>,
            stack: &mut Vec<String>,
            reported: &mut BTreeSet<(String, String)>,
            findings: &mut Vec<OrderedFinding>,
            cfg: &LintConfig,
        ) {
            state.insert(u.to_string(), 1);
            stack.push(u.to_string());
            if let Some(neighbors) = adj.get(u) {
                for v in neighbors {
                    let st = state.get(v).copied().unwrap_or(0);
                    if st == 1 {
                        if let Some(pos) = stack.iter().position(|n| n == v) {
                            let mut cycle_path: Vec<String> = stack[pos..].to_vec();
                            cycle_path.push(v.clone());
                            if !cycle_path.iter().any(|n| target_set.contains(n)) {
                                continue;
                            }
                            let (report_from, report_to) = if target_set.contains(u) {
                                (u.to_string(), v.clone())
                            } else if let Some(idx) =
                                cycle_path.iter().position(|n| target_set.contains(n))
                            {
                                (
                                    cycle_path[idx].clone(),
                                    cycle_path
                                        .get(idx + 1)
                                        .cloned()
                                        .unwrap_or_else(|| v.clone()),
                                )
                            } else {
                                continue;
                            };
                            let key = (report_from.clone(), report_to.clone());
                            if reported.insert(key.clone()) {
                                let ln = edge_line.get(&key).copied().unwrap_or(1);
                                push_finding(
                                    findings,
                                    cfg,
                                    FindingSpec {
                                        default_sev: "warn",
                                        order: 4,
                                        category: "prompt dependency",
                                        path: &report_from,
                                        line: ln,
                                        code: "prompt-dependency-cycle",
                                        detail: &format!(
                                            "Prompt dependency cycle detected ({}). Break the cycle by extracting a shared contract or inverting the dependency over an injected port.",
                                            cycle_path.join(" -> ")
                                        ),
                                        fix: Some(&format!(
                                            "Break the dependency cycle \"{report_from} -> {report_to}\" by extracting a shared contract or injecting a <port>.<op> interface"
                                        )),
                                        rerun: "pdd lint",
                                        teaching_in_message: false,
                                    },
                                );
                            }
                        }
                    } else if st == 0 {
                        dfs_cycles(
                            v, adj, edge_line, target_set, state, stack, reported, findings, cfg,
                        );
                    }
                }
            }
            stack.pop();
            state.insert(u.to_string(), 2);
        }

        for p in ctx.scoped_prompts {
            if state.get(p).copied().unwrap_or(0) == 0 {
                dfs_cycles(
                    p,
                    &adj,
                    &edge_line,
                    ctx.scoped_prompts,
                    &mut state,
                    &mut stack,
                    &mut reported,
                    &mut findings,
                    cfg,
                );
            }
        }
    }

    // 5. Story lint
    for sp in ctx.scoped_stories {
        if !is_lintable_story_path(sp) {
            continue;
        }
        let Some(text) = ctx.file_texts.get(sp) else {
            continue;
        };
        let res = lint_story(sp, text, true, Some(ctx.all_visible));
        for prob in res.problems {
            if prob.code == "story-missing-criteria" {
                push_finding(
                    &mut findings,
                    cfg,
                    FindingSpec {
                        default_sev: "error",
                        order: 10,
                        category: "Story hygiene",
                        path: &prob.path,
                        line: prob.line,
                        code: &prob.code,
                        detail: &prob.message,
                        fix: Some(&prob.fix),
                        rerun: "pdd lint",
                        teaching_in_message: false,
                    },
                );
            }
        }
    }

    // 6. Scenario hygiene (#3722) & app-map JSON preflight
    let mut discovered_app_maps = BTreeSet::new();
    for tp in ctx.scoped_tests {
        if !is_candidate_scenario_json_path(tp, true) {
            continue;
        }
        let Some(raw) = ctx.file_texts.get(tp) else {
            continue;
        };
        let paired_story = ctx.story_by_test.get(tp).map(String::as_str);
        let story_text = paired_story.and_then(|s| ctx.file_texts.get(s).map(String::as_str));
        let parsed_scen = serde_json::from_str::<serde_json::Value>(raw).ok();
        let has_steps_array = parsed_scen
            .as_ref()
            .and_then(|v| v.as_object())
            .is_some_and(|o| {
                o.get("steps").is_some_and(serde_json::Value::is_array)
                    && !o.get("cases").is_some_and(serde_json::Value::is_array)
                    && !o
                        .get("schema_version")
                        .and_then(serde_json::Value::as_str)
                        .unwrap_or("")
                        .starts_with("pdd.native-cases.")
            });
        if has_steps_array {
            let pf = preflight_scenario_json(tp, raw, paired_story, story_text, ctx.all_visible);
            for am in pf.app_maps {
                discovered_app_maps.insert(am);
            }
            for r in pf.refusals {
                let code = if r.code == "invalid-json" {
                    "invalid-scenario-json"
                } else {
                    "compact-scenario-compile"
                };
                push_finding(
                    &mut findings,
                    cfg,
                    FindingSpec {
                        default_sev: "error",
                        order: 11,
                        category: "scenario",
                        path: &r.path,
                        line: 1,
                        code,
                        detail: &format!("{} ({})", r.message, r.section),
                        fix: Some("fix the scenario JSON schema or entry_path reference"),
                        rerun: "pdd lint",
                        teaching_in_message: false,
                    },
                );
            }
            if let Some(obj) = parsed_scen.as_ref().and_then(|v| v.as_object()) {
                let steps_len = obj
                    .get("steps")
                    .and_then(|v| v.as_array())
                    .map(|a| a.len())
                    .unwrap_or(0);
                let mut state_bytes = 0usize;
                if let Some(iw) = obj.get("initial_world") {
                    state_bytes += serde_json::to_string(iw).map(|s| s.len()).unwrap_or(0);
                }
                if let Some(sd) = obj.get("seeds") {
                    state_bytes += serde_json::to_string(sd).map(|s| s.len()).unwrap_or(0);
                }
                let mut reasons = Vec::new();
                if steps_len > DEFAULT_SCENARIO_MAX_STEPS {
                    reasons.push(format!(
                        "{steps_len} scenario steps (limit: {DEFAULT_SCENARIO_MAX_STEPS})"
                    ));
                }
                if state_bytes > DEFAULT_SCENARIO_MAX_WORLD_BYTES {
                    reasons.push(format!(
                        "{state_bytes} serialized state bytes (limit: {DEFAULT_SCENARIO_MAX_WORLD_BYTES})"
                    ));
                }
                if !reasons.is_empty() {
                    let sim_ports = obj
                        .get("simulation")
                        .and_then(|v| v.as_object())
                        .map(|m| m.len())
                        .unwrap_or(0);
                    let port_note = if sim_ports > 0 {
                        format!(
                            " ({sim_ports} simulated {})",
                            if sim_ports == 1 { "port" } else { "ports" }
                        )
                    } else {
                        String::new()
                    };
                    let hint = companion_path_hint(tp);
                    push_finding(
                        &mut findings,
                        cfg,
                        FindingSpec {
                            default_sev: "warn",
                            order: 12,
                            category: "scenario hygiene",
                            path: tp,
                            line: 1,
                            code: "scenario-oversized",
                            detail: &format!(
                                "Scenario \"{tp}\" has {}{port_note}.",
                                reasons.join(" and ")
                            ),
                            fix: Some(&format!(
                                "Split into focused companion scenarios ({hint}) or adjust \"lint.scenario\" in pdd.json"
                            )),
                            rerun: "pdd lint",
                            teaching_in_message: false,
                        },
                    );
                }
            }
        }
    }

    for f in ctx.all_visible {
        if f == "app-map.json" || (f.starts_with("app/maps/") && f.ends_with(".json")) {
            discovered_app_maps.insert(f.clone());
        }
    }
    for am_path in discovered_app_maps {
        if let Some(raw) = ctx.file_texts.get(&am_path) {
            let pf = preflight_app_map_json(&am_path, raw, ctx.all_visible);
            for r in pf.refusals {
                push_finding(
                    &mut findings,
                    cfg,
                    FindingSpec {
                        default_sev: "error",
                        order: 0,
                        category: "app map",
                        path: &r.path,
                        line: 1,
                        code: "invalid-app-map-json",
                        detail: &format!("{} ({})", r.message, r.section),
                        fix: Some("fix the app-map JSON schema or screen prompt_path"),
                        rerun: "pdd lint",
                        teaching_in_message: false,
                    },
                );
            }
        }
    }

    // 7. Product plan prompt-inventory drift (runs even when repo has 0 prompts on disk!)
    if ctx.full_repo || !ctx.scoped_prompts.is_empty() {
        if let Some(plan_text) = ctx.file_texts.get("product/plan.md") {
            if !plan_text.trim().is_empty() {
                let (has_section, declared) = parse_plan_declared_prompts(plan_text);
                if has_section && !declared.is_empty() {
                    let allow_examples = declared
                        .iter()
                        .any(|(p, _)| p.starts_with("examples/") || p.contains("/examples/"));
                    let actual_prompts: BTreeSet<String> = ctx
                        .all_visible
                        .iter()
                        .filter(|p| {
                            p.ends_with(".prompt.md")
                                && !p.starts_with("fixtures/")
                                && !p.contains("/fixtures/")
                                && (allow_examples
                                    || (!p.starts_with("examples/") && !p.contains("/examples/")))
                        })
                        .cloned()
                        .collect();
                    let declared_set: BTreeSet<&str> =
                        declared.iter().map(|(p, _)| p.as_str()).collect();
                    let mut tracked_folders: Vec<String> = declared
                        .iter()
                        .filter_map(|(p, _)| p.rsplit_once('/').map(|(d, _)| d.to_string()))
                        .collect::<BTreeSet<_>>()
                        .into_iter()
                        .collect();
                    tracked_folders.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));

                    for (decl_path, line_no) in &declared {
                        if actual_prompts.contains(decl_path) {
                            continue;
                        }
                        if !ctx.full_repo && !ctx.scoped_prompts.contains(decl_path) {
                            continue;
                        }
                        push_finding(
                            &mut findings,
                            cfg,
                            FindingSpec {
                                default_sev: "warn",
                                order: 20,
                                category: "product plan",
                                path: "product/plan.md",
                                line: *line_no,
                                code: "product-prompt-inventory-drift",
                                detail: &format!(
                                    "Declared prompt `{decl_path}` in product/plan.md ## Prompts is missing on disk."
                                ),
                                fix: None,
                                rerun: "pdd lint",
                                teaching_in_message: false,
                            },
                        );
                    }
                    for actual in &actual_prompts {
                        if declared_set.contains(actual.as_str()) {
                            continue;
                        }
                        if !ctx.full_repo && !ctx.scoped_prompts.contains(actual) {
                            continue;
                        }
                        if let Some(folder) = tracked_folders
                            .iter()
                            .find(|dir| actual.starts_with(&format!("{dir}/")))
                        {
                            push_finding(
                                &mut findings,
                                cfg,
                                FindingSpec {
                                    default_sev: "warn",
                                    order: 21,
                                    category: "product plan",
                                    path: actual,
                                    line: 1,
                                    code: "product-prompt-inventory-drift",
                                    detail: &format!(
                                        "Prompt file exists on disk under tracked folder `{folder}` but is not listed in product/plan.md ## Prompts."
                                    ),
                                    fix: None,
                                    rerun: "pdd lint",
                                    teaching_in_message: false,
                                },
                            );
                        }
                    }
                }
            }
        }
    }

    // 8. Custom lint rules (user-defined regex rules from pdd.json / rules/lint/*.json)
    for rule in &cfg.custom_rules {
        let Ok(re) = Regex::new(&rule.pattern) else {
            continue;
        };
        for (path, text) in ctx.file_texts {
            if !rule.globs.is_empty()
                && !rule.globs.iter().any(|g| {
                    let m = matches_glob(g, path);
                    m.ok && m.matched
                })
            {
                continue;
            }
            for (idx, line) in text.lines().enumerate() {
                if re.is_match(line) {
                    push_finding(
                        &mut findings,
                        cfg,
                        FindingSpec {
                            default_sev: &rule.severity,
                            order: 30,
                            category: "custom rule",
                            path,
                            line: idx + 1,
                            code: &rule.code,
                            detail: &rule.message,
                            fix: Some(&rule.fix),
                            rerun: "pdd lint",
                            teaching_in_message: false,
                        },
                    );
                }
            }
        }
    }

    findings.sort_by(|a, b| {
        js_locale_cmp(&a.finding.path, &b.finding.path)
            .then_with(|| a.finding.line.cmp(&b.finding.line))
            .then_with(|| a.order.cmp(&b.order))
            .then_with(|| js_locale_cmp(&a.finding.code, &b.finding.code))
    });
    let mut seen_fmt: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::with_capacity(findings.len());
    for item in findings {
        if seen_fmt.insert(item.finding.formatted.clone()) {
            out.push(item.finding);
        }
    }
    out
}

pub fn extract_linked_svg_drawings_pub(prompt_path: &str, text: &str) -> Vec<(String, bool)> {
    extract_linked_svg_drawings(prompt_path, text)
}

fn js_locale_weight(b: u8) -> (u16, u8) {
    match b {
        b'_' => (10, 0),
        b'-' => (11, 0),
        b'.' => (12, 0),
        b'/' => (13, 0),
        b'0'..=b'9' => (20 + (b - b'0') as u16, 0),
        b'a'..=b'z' => (40 + (b - b'a') as u16, 0),
        b'A'..=b'Z' => (40 + (b - b'A') as u16, 1),
        other => (100 + other as u16, 0),
    }
}

fn js_locale_cmp(a: &str, b: &str) -> std::cmp::Ordering {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let min_len = ab.len().min(bb.len());
    for i in 0..min_len {
        let wa = js_locale_weight(ab[i]).0;
        let wb = js_locale_weight(bb[i]).0;
        if wa != wb {
            return wa.cmp(&wb);
        }
    }
    if ab.len() != bb.len() {
        return ab.len().cmp(&bb.len());
    }
    for i in 0..min_len {
        let sa = js_locale_weight(ab[i]).1;
        let sb = js_locale_weight(bb[i]).1;
        if sa != sb {
            return sa.cmp(&sb);
        }
    }
    a.cmp(b)
}
