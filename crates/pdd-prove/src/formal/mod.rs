//! Language-agnostic code-bound formal verification engine:
//! discovery, static multi-language code-binding inspection, per-file subprocess isolation,
//! tier classification (`proved_solver_code` | `bounded` | `proved_spec_model` | `not-applicable` | `missing`),
//! and disposable-copy production-code mutation control.

use crate::polyglot::{
    build_runner_env, build_runner_invocation, detect_test_runner, extract_test_cases,
    parse_cargo_report, parse_go_json_report, parse_junit_xml, parse_pytest_verbose_report,
    parse_tap_report, parse_test_summary_output, parse_vitest_verbose_report,
    resolve_pytest_binary, ParsedReport, TestCounts,
};
mod command;
mod imports;

pub use imports::is_production_code_file;
use imports::{
    detect_language, extract_go_imported_packages, extract_js_specifiers, js_ext_re,
    lex_c_style_source, lex_python_source, resolve_go_production_imports,
    resolve_js_production_imports, resolve_jvm_production_imports,
    resolve_python_production_imports, resolve_rust_production_imports,
    resolve_subprocess_production_targets,
};
use pdd_core::verify_paths::VerifyConfig;
use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_files;
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::redact::{cause_text, format_teaching_detail, scrub_child_env};
use pdd_infra::subprocess::{run_direct_command, run_shell_command};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

fn formal_test_file_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:\.formal\.test\.[^/]+$|(?:^|/)(?:test_formal_[^/]+|[^/]+_formal_test)\.py$|(?:^|/)formal/test_[^/]+\.py$|_formal_test\.go$|(?:^|/)tests/[^/]*formal[^/]*\.rs$)").expect("re")
    })
}

fn story_path_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^(?:user_stories|pdd/stories)/[^/].*\.md$").expect("re"))
}

fn invariant_domain_keyword_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:invariant|state\s+transition|state\s+machine|parser|validator|serializer|deserializer|auth(?:entication|orization)?|permission|trust\s+boundar|money|minor\s+unit|rounding|metric|quota|lock(?:ing)?|dedup(?:licat)?|schedul(?:e|er|ing)|bound(?:ed|s)?|fail[- ]closed|monoton(?:ic|icity)|concurren(?:t|cy)|idempoten(?:t|cy)|conservation|ordering|precedence)\b").expect("re")
    })
}

fn solver_code_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?m)(?:(?:^|[\s;(])(?:import|from)\s+(?:z3|cvc5|pysmt|crosshair)\b|#\[\s*kani::proof\s*\]|\bkani::any\b)").expect("re")
    })
}

fn solver_spec_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:z3-solver|z3|smt|cvc5|pysmt|crosshair|hypothesis[-_]crosshair)$")
            .expect("re")
    })
}

fn code_bound_solver_code_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?m)(?:(?:^|[\s;(])(?:import|from)\s+(?:crosshair|hypothesis_crosshair)\b|#\[\s*kani::proof\s*\]|\bkani::any\b)").expect("re")
    })
}

fn code_bound_solver_spec_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^(?:crosshair|hypothesis[-_]crosshair)$").expect("re"))
}

fn property_testing_code_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?im)(?:\bmulberry32\b|\bxorshift\b|\bproptest!\s*\{|for\s*\(\s*(?:let|var|const)\s+\w+\s*=|for\s+\w+\s+in\s+range\s*\(|(?:^|[\s;(])(?:import|from)\s+hypothesis\b|\brapid\.Check\b|\bquick\.Check\b)").expect("re")
    })
}

fn property_testing_spec_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:fast-check|hypothesis|proptest|quickcheck|pgrec\.net/rapid|.*/rapid)$")
            .expect("re")
    })
}

fn syntax_crash_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r#"(?im)(?:^\s*(?:#\s*|E\s+|error:\s*)?(?:SyntaxError:|IndentationError:|TabError:|ImportError:|ModuleNotFoundError:|NameError:.*is not defined|ReferenceError:|ParseError:|Transform failed\b|Error\s*\[ERR_MODULE_NOT_FOUND\]:|Cannot find (?:module|package)\b|ERROR collecting\b|error\[E\d+\]:|failed to compile\b|could not compile\b)|\[build failed\]|"Action"\s*:\s*"build-fail"|syntax error\b)"#).expect("re")
    })
}

fn missing_runner_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:ENOENT|command not found|not recognized as an internal|No such file or directory)").expect("re")
    })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FormalBinding {
    pub file: String,
    pub language: String,
    #[serde(rename = "importedProductionModules")]
    pub imported_production_modules: Vec<String>,
    #[serde(rename = "coversTargets")]
    pub covers_targets: bool,
    #[serde(rename = "codeBound")]
    pub code_bound: bool,
    #[serde(rename = "hasSolverImport")]
    pub has_solver_import: bool,
    #[serde(rename = "hasCodeBoundSolver")]
    pub has_code_bound_solver: bool,
    #[serde(rename = "hasPropertyTesting")]
    pub has_property_testing: bool,
    #[serde(rename = "isStandaloneZ3")]
    pub is_standalone_z3: bool,
    pub tier: String,
    #[serde(rename = "satisfiesCodeVerification")]
    pub satisfies_code_verification: bool,
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InvariantRule {
    pub source: String,
    pub section: String,
    pub text: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FormalScope {
    pub applicable: bool,
    #[serde(rename = "touchedFormalFiles")]
    pub touched_formal_files: Vec<String>,
    #[serde(rename = "linkedFormalFiles")]
    pub linked_formal_files: Vec<String>,
    #[serde(rename = "formalFiles")]
    pub formal_files: Vec<String>,
    #[serde(rename = "touchedProdFiles")]
    pub touched_prod_files: Vec<String>,
    #[serde(rename = "invariantRules")]
    pub invariant_rules: Vec<InvariantRule>,
    #[serde(rename = "invariantSources")]
    pub invariant_sources: Vec<String>,
    #[serde(rename = "allRepoFiles")]
    pub all_repo_files: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FormalFileResult {
    pub file: String,
    #[serde(rename = "runnerKind")]
    pub runner_kind: Option<String>,
    pub command: Option<String>,
    pub ok: bool,
    #[serde(rename = "timedOut")]
    pub timed_out: bool,
    #[serde(rename = "missingRunner")]
    pub missing_runner: bool,
    /// True when SIGHUP/SIGINT/SIGTERM that pdd prove did not send ended the run (#3972).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub interrupted: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signal: Option<String>,
    #[serde(rename = "exitCode")]
    pub exit_code: Option<i32>,
    #[serde(rename = "durationMs")]
    pub duration_ms: u64,
    pub passed: usize,
    pub failed: usize,
    pub skipped: usize,
    pub total: usize,
    pub summary: String,
    pub language: String,
    #[serde(rename = "codeBound")]
    pub code_bound: bool,
    #[serde(rename = "importedProductionModules")]
    pub imported_production_modules: Vec<String>,
    #[serde(rename = "hasCodeBoundSolver")]
    pub has_code_bound_solver: bool,
    #[serde(rename = "hasPropertyTesting")]
    pub has_property_testing: bool,
    #[serde(rename = "isStandaloneZ3")]
    pub is_standalone_z3: bool,
    pub tier: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FormalProofRecord {
    pub id: String,
    pub file: String,
    pub tier: String,
    #[serde(rename = "codeBound")]
    pub code_bound: bool,
    #[serde(rename = "importedProductionModules")]
    pub imported_production_modules: Vec<String>,
    #[serde(rename = "executedProductionModules")]
    pub executed_production_modules: Vec<String>,
    #[serde(rename = "targetModules")]
    pub target_modules: Vec<String>,
    #[serde(rename = "mutationControl")]
    pub mutation_control: Option<Value>,
    #[serde(rename = "satisfiesCode")]
    pub satisfies_code: bool,
    #[serde(rename = "forCodeVerification")]
    pub for_code_verification: bool,
    pub passed: usize,
    pub total: usize,
    pub skipped: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MutationControlResult {
    pub executed: bool,
    #[serde(rename = "failedOnMutation")]
    pub failed_on_mutation: bool,
    #[serde(rename = "syntaxOnlyCrash")]
    pub syntax_only_crash: bool,
    #[serde(rename = "mutatedProductionCode")]
    pub mutated_production_code: bool,
    #[serde(rename = "exitCode")]
    pub exit_code: Option<i32>,
    pub summary: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FormalVerificationResult {
    pub applicable: bool,
    pub ok: bool,
    pub state: String,
    pub tier: String,
    #[serde(rename = "satisfiesCodeVerification")]
    pub satisfies_code_verification: bool,
    pub files: Vec<FormalFileResult>,
    #[serde(rename = "formalProofs")]
    pub formal_proofs: Vec<FormalProofRecord>,
    #[serde(rename = "targetModules")]
    pub target_modules: Vec<String>,
    #[serde(rename = "invariantRules")]
    pub invariant_rules: Vec<InvariantRule>,
    #[serde(rename = "mutationControl")]
    pub mutation_control: Option<Value>,
    pub errors: Vec<String>,
    #[serde(rename = "notProvedReasons")]
    pub not_proved_reasons: Vec<String>,
    pub advisory: Option<String>,
    pub summary: String,
}

fn list_repo_files_safe(real_root: &Path, provided: Option<&[String]>) -> Vec<String> {
    if let Some(list) = provided {
        return list
            .iter()
            .filter(|f| is_canonical_repo_path(f))
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
    }
    if let Ok(tracked) = git_files(real_root) {
        if !tracked.is_empty() {
            return tracked
                .into_iter()
                .filter(|f| is_canonical_repo_path(f))
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
        }
    }
    let mut found = Vec::new();
    fn walk(abs_dir: &Path, rel_prefix: &str, depth: usize, found: &mut Vec<String>) {
        if depth > 8 || found.len() >= 10_000 {
            return;
        }
        let Ok(entries) = fs::read_dir(abs_dir) else {
            return;
        };
        for entry in entries.flatten() {
            if found.len() >= 10_000 {
                break;
            }
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            if ft.is_symlink() {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if matches!(
                name.as_str(),
                ".git" | "node_modules" | ".venv" | "venv" | "__pycache__" | "target"
            ) {
                continue;
            }
            let rel = if rel_prefix.is_empty() {
                name
            } else {
                format!("{rel_prefix}/{name}")
            };
            if ft.is_dir() {
                walk(&entry.path(), &rel, depth + 1, found);
            } else if ft.is_file() && is_canonical_repo_path(&rel) {
                found.push(rel);
            }
        }
    }
    walk(real_root, "", 0, &mut found);
    found.sort();
    found
}

pub fn inspect_formal_file_binding(
    root: &Path,
    file_path: &str,
    target_modules: &[String],
    all_repo_files: Option<&[String]>,
) -> FormalBinding {
    let empty = |reason: String| FormalBinding {
        file: file_path.to_string(),
        language: detect_language(file_path).to_string(),
        imported_production_modules: Vec::new(),
        covers_targets: false,
        code_bound: false,
        has_solver_import: false,
        has_code_bound_solver: false,
        has_property_testing: false,
        is_standalone_z3: false,
        tier: "proved_spec_model".to_string(),
        satisfies_code_verification: false,
        reason,
    };

    if !is_canonical_repo_path(file_path) {
        return empty("Invalid root or non-canonical formal test path.".to_string());
    }
    let Ok(real_root) = fs::canonicalize(root) else {
        return empty("Repository root is unreadable.".to_string());
    };
    let Some(raw) = read_safe_utf8(&real_root, file_path, DEFAULT_MAX_FILE_BYTES) else {
        return empty(format!(
            "Formal file \"{file_path}\" is missing, unreadable, or a symlink."
        ));
    };

    let repo_files = list_repo_files_safe(&real_root, all_repo_files);
    let repo_set: HashSet<String> = repo_files.iter().cloned().collect();
    let language = detect_language(file_path);
    let lexed = if language == "python" {
        lex_python_source(&raw)
    } else {
        lex_c_style_source(&raw, language == "rust", language == "go")
    };

    let mut import_specs = Vec::new();
    let mut imported_set_ordered: BTreeSet<String> = match language {
        "javascript" => {
            import_specs = extract_js_specifiers(&lexed);
            resolve_js_production_imports(&real_root, file_path, &lexed, &repo_set)
        }
        "python" => resolve_python_production_imports(&real_root, file_path, &lexed, &repo_set),
        "go" => {
            import_specs = extract_go_imported_packages(&lexed);
            resolve_go_production_imports(&real_root, file_path, &lexed, &repo_files)
        }
        "rust" => resolve_rust_production_imports(&real_root, file_path, &lexed, &repo_set),
        "java" | "kotlin" => {
            resolve_jvm_production_imports(&real_root, file_path, &lexed, &repo_files)
        }
        _ => Vec::new(),
    }
    .into_iter()
    .collect();
    for target in resolve_subprocess_production_targets(file_path, &lexed, &repo_set) {
        imported_set_ordered.insert(target);
    }
    let imported_production_modules: Vec<String> = imported_set_ordered.into_iter().collect();

    let normalized_targets: Vec<String> = target_modules
        .iter()
        .filter(|m| is_production_code_file(m))
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let imported_set: HashSet<&str> = imported_production_modules
        .iter()
        .map(String::as_str)
        .collect();
    let covers_targets = if normalized_targets.is_empty() {
        !imported_production_modules.is_empty()
    } else {
        normalized_targets
            .iter()
            .all(|m| imported_set.contains(m.as_str()))
    };

    let has_solver_import = solver_code_re().is_match(&lexed.code_only)
        || import_specs.iter().any(|s| solver_spec_re().is_match(s));
    let has_code_bound_solver = code_bound_solver_code_re().is_match(&lexed.code_only)
        || import_specs
            .iter()
            .any(|s| code_bound_solver_spec_re().is_match(s));
    let has_property_testing = property_testing_code_re().is_match(&lexed.code_only)
        || import_specs
            .iter()
            .any(|s| property_testing_spec_re().is_match(s));
    let code_bound = !imported_production_modules.is_empty();
    let is_standalone_z3 = has_solver_import && !code_bound;

    if !code_bound {
        let reason = if is_standalone_z3 {
            format!("Standalone solver/Z3 spec model \"{file_path}\" does not import production code (proved_spec_model).")
        } else {
            format!("Formal test \"{file_path}\" does not import or reference any production module (proved_spec_model).")
        };
        return FormalBinding {
            file: file_path.to_string(),
            language: language.to_string(),
            imported_production_modules: Vec::new(),
            covers_targets: false,
            code_bound: false,
            has_solver_import,
            has_code_bound_solver,
            has_property_testing,
            is_standalone_z3,
            tier: "proved_spec_model".to_string(),
            satisfies_code_verification: false,
            reason,
        };
    }

    FormalBinding {
        file: file_path.to_string(),
        language: language.to_string(),
        reason: format!(
            "Formal test \"{file_path}\" imports production module(s): {}.",
            imported_production_modules.join(", ")
        ),
        imported_production_modules,
        covers_targets,
        code_bound: true,
        has_solver_import,
        has_code_bound_solver,
        has_property_testing,
        is_standalone_z3: false,
        tier: "bounded".to_string(),
        satisfies_code_verification: true,
    }
}

fn extract_markdown_section_items(markdown: &str, heading_re: &Regex) -> Vec<String> {
    static HEADING_ANY: OnceLock<Regex> = OnceLock::new();
    static SEP_RE: OnceLock<Regex> = OnceLock::new();
    static BULLET_RE: OnceLock<Regex> = OnceLock::new();
    static HDR_ROW_RE: OnceLock<Regex> = OnceLock::new();
    let heading_any = HEADING_ANY.get_or_init(|| Regex::new(r"^#{1,6}\s+").expect("re"));
    let sep_re = SEP_RE.get_or_init(|| Regex::new(r"^\|[\s:-]+\|").expect("re"));
    let bullet_re =
        BULLET_RE.get_or_init(|| Regex::new(r"^(?:[-*+]|\d+[.)])\s+(.+)$").expect("re"));
    let hdr_row_re = HDR_ROW_RE
        .get_or_init(|| Regex::new(r"(?i)^\|\s*(?:rule|id|check|part|decision)\s*\|").expect("re"));

    let mut items = Vec::new();
    let mut in_section = false;
    for raw_line in markdown.lines() {
        let trimmed = raw_line.trim();
        if heading_any.is_match(trimmed) {
            in_section = heading_re.is_match(trimmed);
            continue;
        }
        if !in_section || trimmed.is_empty() || sep_re.is_match(trimmed) {
            continue;
        }
        if let Some(cap) = bullet_re.captures(trimmed) {
            items.push(cap[1].trim().to_string());
        } else if trimmed.starts_with('|')
            && trimmed.ends_with('|')
            && !hdr_row_re.is_match(trimmed)
        {
            items.push(trimmed.to_string());
        }
    }
    items
}

pub fn discover_formal_scope(
    root: &Path,
    touched_files: &[String],
    all_files: Option<&[String]>,
    formal_command: Option<&str>,
) -> FormalScope {
    static RULES_HDG: OnceLock<Regex> = OnceLock::new();
    static DOMAIN_HDG: OnceLock<Regex> = OnceLock::new();
    let rules_hdg =
        RULES_HDG.get_or_init(|| Regex::new(r"(?i)^##\s+Rules\s+to\s+check\s*$").expect("re"));
    let domain_hdg =
        DOMAIN_HDG.get_or_init(|| Regex::new(r"(?i)^##\s+Domain\s+decisions\s*$").expect("re"));

    let clean_touched: Vec<String> = touched_files
        .iter()
        .filter(|f| is_canonical_repo_path(f))
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let has_cmd = formal_command.is_some_and(|c| !c.trim().is_empty());
    let Ok(real_root) = fs::canonicalize(root) else {
        return FormalScope {
            applicable: has_cmd,
            touched_formal_files: Vec::new(),
            linked_formal_files: Vec::new(),
            formal_files: Vec::new(),
            touched_prod_files: Vec::new(),
            invariant_rules: Vec::new(),
            invariant_sources: Vec::new(),
            all_repo_files: Vec::new(),
        };
    };

    let all_repo_files = list_repo_files_safe(&real_root, all_files);
    let all_repo_set: HashSet<&str> = all_repo_files.iter().map(String::as_str).collect();
    let touched_prod_files: Vec<String> = clean_touched
        .iter()
        .filter(|f| is_production_code_file(f) && all_repo_set.contains(f.as_str()))
        .cloned()
        .collect();
    let touched_prod_set: HashSet<&str> = touched_prod_files.iter().map(String::as_str).collect();
    let touched_formal_files: Vec<String> = clean_touched
        .iter()
        .filter(|f| formal_test_file_re().is_match(f) && all_repo_set.contains(f.as_str()))
        .cloned()
        .collect();
    let touched_formal_set: HashSet<&str> =
        touched_formal_files.iter().map(String::as_str).collect();

    let mut linked_formal_files = Vec::new();
    if !touched_prod_set.is_empty() {
        for cand in &all_repo_files {
            if !formal_test_file_re().is_match(cand) || touched_formal_set.contains(cand.as_str()) {
                continue;
            }
            let binding = inspect_formal_file_binding(&real_root, cand, &[], Some(&all_repo_files));
            if binding
                .imported_production_modules
                .iter()
                .any(|m| touched_prod_set.contains(m.as_str()))
            {
                linked_formal_files.push(cand.clone());
            }
        }
    }
    linked_formal_files.sort();
    let formal_files: Vec<String> = touched_formal_files
        .iter()
        .chain(linked_formal_files.iter())
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let mut invariant_rules = Vec::new();
    let mut invariant_sources = BTreeSet::new();
    for rel in &clean_touched {
        if !all_repo_set.contains(rel.as_str()) {
            continue;
        }
        let is_prompt = rel.ends_with(".prompt.md");
        let is_story = !is_prompt && story_path_re().is_match(rel);
        if !is_prompt && !is_story {
            continue;
        }
        let Some(text) = read_safe_utf8(&real_root, rel, DEFAULT_MAX_FILE_BYTES) else {
            continue;
        };
        let rules_to_check = extract_markdown_section_items(&text, rules_hdg);
        if !rules_to_check.is_empty() {
            invariant_sources.insert(rel.clone());
            for r in rules_to_check {
                invariant_rules.push(InvariantRule {
                    source: rel.clone(),
                    section: "Rules to check".to_string(),
                    text: r.chars().take(200).collect(),
                });
            }
        }
        if is_prompt {
            let domain_items: Vec<String> = extract_markdown_section_items(&text, domain_hdg)
                .into_iter()
                .filter(|item| invariant_domain_keyword_re().is_match(item))
                .collect();
            if !domain_items.is_empty() {
                invariant_sources.insert(rel.clone());
                for r in domain_items {
                    invariant_rules.push(InvariantRule {
                        source: rel.clone(),
                        section: "Domain decisions".to_string(),
                        text: r.chars().take(200).collect(),
                    });
                }
            }
        }
    }

    let applicable = !formal_files.is_empty() || has_cmd || !invariant_rules.is_empty();
    FormalScope {
        applicable,
        touched_formal_files,
        linked_formal_files,
        formal_files,
        touched_prod_files,
        invariant_rules,
        invariant_sources: invariant_sources.into_iter().collect(),
        all_repo_files,
    }
}

fn choose_runner_for_formal_file(root: &Path, file_path: &str) -> Option<String> {
    let lower = file_path.to_ascii_lowercase();
    if lower.ends_with(".py") {
        return Some("pytest".to_string());
    }
    if lower.ends_with(".go") {
        return Some("go".to_string());
    }
    if lower.ends_with(".rs") {
        return Some("cargo".to_string());
    }
    if js_ext_re().is_match(file_path) {
        let raw = read_safe_utf8(root, file_path, DEFAULT_MAX_FILE_BYTES).unwrap_or_default();
        if raw.contains("node:test") {
            return Some("node:test".to_string());
        }
        let detected = detect_test_runner(Some(root), None);
        if let Some(ref d) = detected {
            if d.kind == "vitest" || d.kind == "jest" {
                return Some(d.kind.clone());
            }
        }
        if lower.ends_with(".mjs") || lower.ends_with(".cjs") || lower.ends_with(".js") {
            return Some("node:test".to_string());
        }
        return Some(
            detected
                .map(|d| d.kind)
                .unwrap_or_else(|| "vitest".to_string()),
        );
    }
    detect_test_runner(Some(root), None).map(|d| d.kind)
}

fn parse_formal_run_output(
    kind: Option<&str>,
    stdout: &str,
    stderr: &str,
    junit_path: Option<&Path>,
) -> ParsedReport {
    if let Some(jp) = junit_path {
        if jp.exists() {
            if let Ok(xml) = fs::read_to_string(jp) {
                let parsed = parse_junit_xml(&xml);
                if parsed.ok {
                    return parsed;
                }
            }
        }
    }
    let combined = format!("{stdout}\n{stderr}");
    match kind {
        Some("node:test") => {
            let r = parse_tap_report(if stdout.is_empty() { &combined } else { stdout });
            if r.ok {
                return r;
            }
        }
        Some("pytest") => {
            let r = parse_pytest_verbose_report(&combined);
            if r.ok {
                return r;
            }
        }
        Some("vitest") => {
            let r = parse_vitest_verbose_report(&combined);
            if r.ok {
                return r;
            }
        }
        Some("go") => {
            let r = parse_go_json_report(if stdout.is_empty() { &combined } else { stdout });
            if r.ok {
                return r;
            }
        }
        Some("cargo") => {
            let r = parse_cargo_report(&combined, false);
            if r.ok {
                return r;
            }
        }
        _ => {}
    }
    if let Some(counts) = parse_test_summary_output(&combined, kind) {
        let cases = extract_test_cases(&combined, kind.unwrap_or("auto"));
        return ParsedReport {
            ok: true,
            complete: true,
            format: counts.format.clone(),
            cases,
            counts: Some(counts),
            reason: None,
        };
    }
    ParsedReport {
        ok: false,
        complete: false,
        format: kind.unwrap_or("unknown").to_string(),
        cases: Vec::new(),
        counts: None,
        reason: Some("unparsed_output".to_string()),
    }
}

struct IsolatedFormalRun {
    file: String,
    runner_kind: Option<String>,
    command: Option<String>,
    ok: bool,
    timed_out: bool,
    missing_runner: bool,
    /// Signal label when a signal that pdd prove did not send ended the run.
    interrupted: Option<String>,
    exit_code: Option<i32>,
    duration_ms: u64,
    passed: usize,
    failed: usize,
    skipped: usize,
    total: usize,
    syntax_only_crash: bool,
    summary: String,
    gradle_counts: Vec<TestCounts>,
}

/// Label for a signal exit that pdd prove did not send, either as a signal or as
/// the shell's `128 + N` exit code (129..=192). Every signal counts, the same way
/// `verify.test` and `verify.paths` classify it (#3972).
fn interrupt_label(signal: Option<&str>, exit_code: Option<i32>) -> Option<String> {
    match (signal, exit_code) {
        (Some(sig), _) => Some(sig.to_string()),
        (None, Some(code)) if (129..=192).contains(&code) => Some(format!(
            "{} (exit {code})",
            crate::stuck_watch::signal_name_for_number(code - 128)
        )),
        _ => None,
    }
}

fn is_node_empty_file_wrapper(
    root: &Path,
    file: &str,
    stdout: &str,
    counts: Option<&TestCounts>,
) -> bool {
    let record = format!("# Subtest: {file}");
    let dot_record = format!("# Subtest: ./{file}");
    let absolute = format!("# Subtest: {}", root.join(file).display());
    let reports = parse_tap_report(stdout);
    if reports.ok
        && reports.cases.len() == 1
        && stdout
            .lines()
            .any(|line| line == record || line == dot_record || line == absolute)
    {
        return true;
    }
    if counts.is_some_and(|c| c.format == "node-spec" && c.total == 1) {
        let clean = pdd_infra::redact::strip_ansi(stdout);
        let rel = format!("✔ {file} (");
        let dot_rel = format!("✔ ./{file} (");
        let abs = format!("✔ {} (", root.join(file).display());
        return clean.lines().any(|raw| {
            let line = raw.trim();
            line.ends_with("ms)")
                && (line.starts_with(&rel) || line.starts_with(&dot_rel) || line.starts_with(&abs))
        });
    }
    false
}

fn command_test_counts(stage: &command::Stage, stdout: &str, stderr: &str) -> Option<TestCounts> {
    match stage.runner {
        "unittest" => {
            static RAN: OnceLock<Regex> = OnceLock::new();
            static SKIPPED: OnceLock<Regex> = OnceLock::new();
            let ran = RAN.get_or_init(|| Regex::new(r"(?m)^Ran (\d+) tests? in ").unwrap());
            let skipped =
                SKIPPED.get_or_init(|| Regex::new(r"(?:skipped|expected failures)=(\d+)").unwrap());
            let total: usize = ran
                .captures_iter(stderr)
                .last()?
                .get(1)?
                .as_str()
                .parse()
                .ok()?;
            let skipped = skipped
                .captures_iter(stderr)
                .filter_map(|cap| cap[1].parse::<usize>().ok())
                .fold(0, usize::saturating_add);
            let failed = usize::from(stderr.lines().any(|line| line.starts_with("FAILED")));
            Some(TestCounts {
                total,
                passed: total.saturating_sub(skipped).saturating_sub(failed),
                failed,
                skipped,
                format: "unittest".into(),
            })
        }
        "gradle" => None,
        runner => parse_formal_run_output(Some(runner), stdout, stderr, None).counts,
    }
}

fn gradle_test_counts(
    root: &Path,
    stage: &command::Stage,
    started: std::time::SystemTime,
) -> Option<Vec<TestCounts>> {
    stage
        .reports
        .iter()
        .map(|(report, class)| {
            let xml = read_safe_utf8(root, report, DEFAULT_MAX_FILE_BYTES)?;
            if fs::metadata(root.join(report)).ok()?.modified().ok()? < started {
                return None;
            }
            let doc = roxmltree::Document::parse(&xml).ok()?;
            if doc.root_element().attribute("name") != Some(class.as_str()) {
                return None;
            }
            parse_junit_xml(&xml).counts
        })
        .collect()
}

fn run_isolated_formal_file(
    root: &Path,
    runner_root: Option<&Path>,
    file_path: Option<&str>,
    formal_command: Option<&str>,
    stage: Option<&command::Stage>,
    timeout_ms: u64,
    env: &BTreeMap<String, String>,
) -> IsolatedFormalRun {
    static ASSERT_RE: OnceLock<Regex> = OnceLock::new();
    let assert_re = ASSERT_RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:AssertionError|ERR_ASSERTION|AssertionError:|assert\s+.*failed|FAILED\b.*assert)").expect("re")
    });

    let started = std::time::SystemTime::now();
    let scrubbed = scrub_child_env(env);
    let temp_dir = tempfile::Builder::new()
        .prefix("pdd-formal-run-")
        .tempdir()
        .ok();
    let (runner_kind, command_display, junit_path, proc) =
        if let Some(cmd) = formal_command.or_else(|| stage.map(|stage| stage.command.as_str())) {
            let mut cmd_env = scrubbed.clone();
            cmd_env.insert("CI".to_string(), "true".to_string());
            if let Some(fp) = file_path {
                cmd_env.insert("PDD_FORMAL_FILE".to_string(), fp.to_string());
            }
            cmd_env.remove("NODE_TEST_CONTEXT");
            cmd_env.remove("NODE_OPTIONS");
            let res = run_shell_command(cmd, root, &cmd_env, timeout_ms, true);
            (
                Some("formal-command".to_string()),
                Some(cmd.to_string()),
                None,
                res,
            )
        } else {
            let fp = file_path.unwrap_or("");
            let Some(rk) = choose_runner_for_formal_file(root, fp) else {
                return IsolatedFormalRun {
                    file: fp.to_string(),
                    runner_kind: None,
                    command: None,
                    ok: false,
                    timed_out: false,
                    missing_runner: true,
                    interrupted: None,
                    exit_code: None,
                    duration_ms: 0,
                    passed: 0,
                    failed: 0,
                    skipped: 0,
                    total: 0,
                    syntax_only_crash: false,
                    summary: format!("No supported test runner found for \"{fp}\"."),
                    gradle_counts: Vec::new(),
                };
            };
            let junit_path: Option<PathBuf> = if rk == "pytest" || rk == "vitest" {
                temp_dir.as_ref().map(|td| td.path().join("junit.xml"))
            } else {
                None
            };
            let pytest_bin = if rk == "pytest" {
                Some(resolve_pytest_binary(Some(runner_root.unwrap_or(root))))
            } else {
                None
            };
            let junit_str = junit_path
                .as_ref()
                .map(|p| p.to_string_lossy().into_owned());
            let inv = build_runner_invocation(
                &rk,
                Some(root),
                &[fp.to_string()],
                junit_str.as_deref(),
                pytest_bin.as_deref(),
            );
            let mut base_child = scrubbed.clone();
            base_child.insert("CI".to_string(), "true".to_string());
            let mut child_env = build_runner_env(&rk, Some(root), &base_child);
            child_env.remove("NODE_TEST_CONTEXT");
            child_env.remove("NODE_OPTIONS");
            let cmd_disp = format!("{} {}", inv.bin, inv.args.join(" "));
            let res = run_direct_command(&inv.bin, &inv.args, root, &child_env, timeout_ms);
            (Some(rk), Some(cmd_disp), junit_path, res)
        };

    let stdout = proc.stdout();
    let stderr = proc.stderr();
    let combined = format!("{stdout}\n{stderr}");
    let timed_out = proc.timed_out();
    let exit_code = proc.exit_code();
    let signal = proc.signal();
    let spawn_err = proc.spawn_error();
    let missing_runner = !timed_out
        && (exit_code == Some(127) || spawn_err.is_some_and(|e| missing_runner_re().is_match(e)));
    let interrupted = if timed_out || missing_runner || spawn_err.is_some() {
        None
    } else {
        interrupt_label(signal, exit_code)
    };
    let parse_kind = runner_kind.as_deref().filter(|k| *k != "formal-command");
    let mut parsed = parse_formal_run_output(parse_kind, stdout, stderr, junit_path.as_deref());
    let mut gradle_counts = Vec::new();
    if let Some(stage) = stage {
        parsed.counts = if stage.runner == "gradle" {
            gradle_counts = gradle_test_counts(root, stage, started).unwrap_or_default();
            if gradle_counts.is_empty() || gradle_counts.iter().any(|part| part.total == 0) {
                None
            } else {
                Some(gradle_counts.iter().fold(
                    TestCounts {
                        total: 0,
                        passed: 0,
                        failed: 0,
                        skipped: 0,
                        format: "junit".into(),
                    },
                    |mut sum, part| {
                        sum.total = sum.total.saturating_add(part.total);
                        sum.passed = sum.passed.saturating_add(part.passed);
                        sum.failed = sum.failed.saturating_add(part.failed);
                        sum.skipped = sum.skipped.saturating_add(part.skipped);
                        sum
                    },
                ))
            }
        } else {
            command_test_counts(stage, stdout, stderr)
        };
        if stage.runner == "node:test"
            && file_path.is_some_and(|file| {
                is_node_empty_file_wrapper(root, file, stdout, parsed.counts.as_ref())
            })
        {
            // Node reports a passing subprocess as a test when the file
            // declares none. That subprocess is not a formal assertion.
            parsed.counts = None;
        }
        parsed.ok = parsed.counts.is_some();
    }

    let mut total = parsed.counts.as_ref().map(|c| c.total).unwrap_or(0);
    let mut passed = parsed.counts.as_ref().map(|c| c.passed).unwrap_or(0);
    let mut failed = parsed.counts.as_ref().map(|c| c.failed).unwrap_or(0);
    let skipped = parsed.counts.as_ref().map(|c| c.skipped).unwrap_or(0);
    if stage.is_none() && runner_kind.as_deref() == Some("formal-command") && !parsed.ok {
        if exit_code == Some(0) && spawn_err.is_none() && signal.is_none() {
            total = 1;
            passed = 1;
        } else if !timed_out && !missing_runner && interrupted.is_none() {
            total = 1;
            failed = 1;
        }
    }
    let has_assertion_failure = assert_re.is_match(&combined);
    let syntax_only_crash = exit_code != Some(0)
        && passed == 0
        && !has_assertion_failure
        && syntax_crash_re().is_match(&combined);
    let ok = exit_code == Some(0)
        && spawn_err.is_none()
        && signal.is_none()
        && !timed_out
        && !missing_runner
        && failed == 0
        && skipped == 0
        && total > 0;
    let raw_summary = if timed_out {
        format!("timed out after {}s", timeout_ms.div_ceil(1000))
    } else if let Some(label) = interrupted.as_deref() {
        format!("interrupted by {label} before it finished")
    } else if missing_runner {
        spawn_err.map(String::from).unwrap_or_else(|| {
            format!(
                "runner binary not found for {}",
                runner_kind.as_deref().unwrap_or("unknown")
            )
        })
    } else if parsed.ok && parsed.counts.is_some() {
        let mut s = format!("{passed}/{total} passed");
        if failed > 0 {
            s.push_str(&format!(", {failed} failed"));
        }
        if skipped > 0 {
            s.push_str(&format!(", {skipped} skipped"));
        }
        s
    } else if !stderr.trim().is_empty() {
        stderr.trim().to_string()
    } else if !stdout.trim().is_empty() {
        stdout.trim().to_string()
    } else {
        format!(
            "exit {}",
            exit_code
                .map(|c| c.to_string())
                .unwrap_or_else(|| "null".to_string())
        )
    };
    IsolatedFormalRun {
        file: file_path.unwrap_or("pdd.json").to_string(),
        runner_kind,
        command: command_display,
        ok,
        timed_out,
        missing_runner,
        interrupted,
        exit_code,
        duration_ms: proc.duration_ms(),
        passed,
        failed,
        skipped,
        total,
        syntax_only_crash,
        summary: cause_text(&raw_summary, &[]),
        gradle_counts,
    }
}

fn run_formal_command_stages<'a>(
    root: &Path,
    stages: &'a [command::Stage],
    timeout_ms: u64,
    env: &BTreeMap<String, String>,
) -> Vec<(IsolatedFormalRun, Vec<Option<&'a str>>)> {
    let mut runs = Vec::new();
    let start = std::time::Instant::now();
    let mut previous_success = true;
    'stages: for stage in stages {
        if matches!(stage.after, command::Separator::OnSuccess) && !previous_success {
            continue;
        }
        let invocations = if stage.isolated.is_empty() {
            vec![(
                stage.command.as_str(),
                stage.tests.iter().map(|file| Some(file.as_str())).collect(),
            )]
        } else {
            stage
                .isolated
                .iter()
                .map(|(cmd, file)| (cmd.as_str(), vec![Some(file.as_str())]))
                .collect()
        };
        previous_success = true;
        for (cmd, files) in invocations {
            let remaining = if timeout_ms == 0 {
                0
            } else {
                timeout_ms
                    .saturating_sub(start.elapsed().as_millis() as u64)
                    .max(1)
            };
            let run = run_isolated_formal_file(
                root,
                None,
                files
                    .first()
                    .copied()
                    .flatten()
                    .filter(|_| files.len() == 1),
                Some(cmd),
                Some(stage),
                remaining,
                env,
            );
            previous_success &= run.exit_code == Some(0);
            let stop = run.timed_out || run.interrupted.is_some();
            runs.push((run, files));
            if stop {
                break 'stages;
            }
        }
    }
    runs
}

fn is_failing_mutation_control(mc: Option<&Value>) -> bool {
    let Some(v) = mc else {
        return false;
    };
    if let Some(s) = v.as_str() {
        return s.trim().eq_ignore_ascii_case("failed-on-mutation");
    }
    if let Some(obj) = v.as_object() {
        return obj.get("executed").and_then(Value::as_bool) == Some(true)
            && obj.get("failedOnMutation").and_then(Value::as_bool) == Some(true)
            && obj.get("mutatedProductionCode").and_then(Value::as_bool) != Some(false)
            && obj.get("passedOnMutation").and_then(Value::as_bool) != Some(true)
            && obj.get("syntaxOnlyCrash").and_then(Value::as_bool) != Some(true);
    }
    false
}

fn copy_dir_filtered(src_root: &Path, src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst).map_err(|e| e.to_string())?;
    let entries = fs::read_dir(src).map_err(|e| e.to_string())?;
    for entry in entries.flatten() {
        let path = entry.path();
        let rel = path
            .strip_prefix(src_root)
            .ok()
            .and_then(|p| p.to_str())
            .unwrap_or("");
        if rel == ".git"
            || rel.starts_with(".git/")
            || rel == "node_modules"
            || rel.starts_with("node_modules/")
            || rel == ".venv"
            || rel.starts_with(".venv/")
            || rel == "venv"
            || rel.starts_with("venv/")
        {
            continue;
        }
        if rel.split('/').any(|seg| {
            matches!(
                seg,
                "__pycache__" | ".pytest_cache" | ".mypy_cache" | ".ruff_cache"
            )
        }) {
            continue;
        }
        let lower = rel.to_ascii_lowercase();
        if lower.ends_with(".pyc") || lower.ends_with(".pyo") {
            continue;
        }
        let Ok(ft) = entry.file_type() else {
            continue;
        };
        let target = dst.join(entry.file_name());
        if ft.is_symlink() {
            #[cfg(unix)]
            if let Ok(link_target) = fs::read_link(&path) {
                let _ = std::os::unix::fs::symlink(link_target, &target);
            }
        } else if ft.is_dir() {
            copy_dir_filtered(src_root, &path, &target)?;
        } else if ft.is_file() {
            fs::copy(&path, &target).map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}

pub fn verify_formal_mutation_control(
    root: &Path,
    target_file: &str,
    mutated_content: &str,
    formal_files: &[String],
    base_verify: Option<&VerifyConfig>,
    timeout_ms: u64,
    env: &BTreeMap<String, String>,
) -> MutationControlResult {
    let fail = |summary: String| MutationControlResult {
        executed: false,
        failed_on_mutation: false,
        syntax_only_crash: false,
        mutated_production_code: false,
        exit_code: None,
        summary,
    };

    if !is_canonical_repo_path(target_file) || !is_production_code_file(target_file) {
        return fail(format!(
            "Invalid or non-production mutation target: \"{target_file}\"."
        ));
    }
    let Ok(real_root) = fs::canonicalize(root) else {
        return fail("Repository root is unreadable.".to_string());
    };

    let parts: Vec<&str> = target_file.split('/').collect();
    let mut cur = real_root.clone();
    for (idx, part) in parts.iter().enumerate() {
        cur.push(part);
        let Ok(st) = fs::symlink_metadata(&cur) else {
            return fail(format!(
                "Mutation target \"{target_file}\" does not exist in repository."
            ));
        };
        if st.file_type().is_symlink() {
            return fail(format!(
                "Refused symlinked mutation target: \"{target_file}\"."
            ));
        }
        if idx + 1 == parts.len() && !st.file_type().is_file() {
            return fail(format!(
                "Mutation target \"{target_file}\" is not a regular file."
            ));
        }
    }

    let Ok(temp_dir) = tempfile::Builder::new().prefix("pdd-formal-mut-").tempdir() else {
        return fail("Failed to allocate temporary mutation workspace.".to_string());
    };
    let work_dir = temp_dir.path().join("work");
    if let Err(err) = copy_dir_filtered(&real_root, &real_root, &work_dir) {
        return fail(format!("Failed to copy mutation workspace: {err}"));
    }

    #[cfg(unix)]
    {
        let nm_src = real_root.join("node_modules");
        if let Ok(st) = fs::symlink_metadata(&nm_src) {
            if st.file_type().is_dir() && !st.file_type().is_symlink() {
                let nm_dst = work_dir.join("node_modules");
                if !nm_dst.exists() {
                    let _ = std::os::unix::fs::symlink(&nm_src, &nm_dst);
                }
            }
        }
    }

    let target_full = work_dir.join(target_file);
    let Ok(real_work) = fs::canonicalize(&work_dir) else {
        return fail("Mutation workspace is unreadable.".to_string());
    };
    let Some(parent_dir) = target_full.parent() else {
        return fail(format!(
            "Refused escaping mutation path: \"{target_file}\"."
        ));
    };
    let Ok(real_parent) = fs::canonicalize(parent_dir) else {
        return fail(format!(
            "Refused escaping mutation path: \"{target_file}\"."
        ));
    };
    if real_parent != real_work && !real_parent.starts_with(&real_work) {
        return fail(format!(
            "Refused escaping mutation path: \"{target_file}\"."
        ));
    }
    if let Err(err) = fs::write(&target_full, mutated_content) {
        return fail(format!("Failed to write mutated target: {err}"));
    }

    let formal_cmd = base_verify
        .and_then(|v| v.formal_command())
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let files_to_run: Vec<String> = if !formal_files.is_empty() {
        formal_files
            .iter()
            .filter(|f| is_canonical_repo_path(f))
            .cloned()
            .collect()
    } else {
        discover_formal_scope(&work_dir, &[target_file.to_string()], None, formal_cmd).formal_files
    };
    if files_to_run.is_empty() && formal_cmd.is_none() {
        return fail(
            "No formal test files or formal_command available to verify mutation control."
                .to_string(),
        );
    }

    let repo_files = list_repo_files_safe(&real_root, None);
    let stages = formal_cmd.and_then(|cmd| command::resolve(&work_dir, cmd, &repo_files));
    let runs: Vec<IsolatedFormalRun> = if let Some(stages) = stages {
        run_formal_command_stages(&work_dir, &stages, timeout_ms, env)
            .into_iter()
            .map(|(run, _)| run)
            .collect()
    } else if !files_to_run.is_empty() {
        files_to_run
            .iter()
            .map(|f| {
                run_isolated_formal_file(
                    &work_dir,
                    Some(&real_root),
                    Some(f),
                    formal_cmd,
                    None,
                    timeout_ms,
                    env,
                )
            })
            .collect()
    } else {
        vec![run_isolated_formal_file(
            &work_dir,
            Some(&real_root),
            None,
            formal_cmd,
            None,
            timeout_ms,
            env,
        )]
    };

    if runs.iter().any(|r| r.timed_out) {
        return fail("Formal mutation control timed out.".to_string());
    }
    if runs.iter().any(|r| r.missing_runner) {
        return fail("Formal runner unavailable during mutation control.".to_string());
    }
    if let Some(label) = runs.iter().find_map(|r| r.interrupted.as_deref()) {
        return fail(format!(
            "Formal mutation control was interrupted by {label}; its result is unknown."
        ));
    }
    let syntax_only = runs.iter().any(|r| r.syntax_only_crash)
        && !runs.iter().any(|r| !r.syntax_only_crash && r.failed > 0);
    let real_fail = runs.iter().find(|r| {
        !r.ok
            && !r.syntax_only_crash
            && (r.failed > 0
                || (r.exit_code != Some(0) && r.total > 0)
                || (r.runner_kind.as_deref() == Some("formal-command") && r.exit_code != Some(0)))
    });
    let first_non_zero = runs.iter().find(|r| r.exit_code != Some(0));
    let chosen_exit = real_fail
        .or(first_non_zero)
        .or_else(|| runs.first())
        .and_then(|r| r.exit_code)
        .or(Some(0));
    let summary = if let Some(rf) = real_fail {
        format!(
            "Mutation control killed: {} failed on mutated {target_file} ({}).",
            rf.file, rf.summary
        )
    } else if syntax_only {
        format!("Mutation control invalid: syntax-only crash on mutated {target_file}.")
    } else {
        format!("Mutation control survived: formal suite still passed on mutated {target_file}.")
    };
    MutationControlResult {
        executed: true,
        failed_on_mutation: real_fail.is_some() && !syntax_only,
        syntax_only_crash: syntax_only,
        mutated_production_code: true,
        exit_code: chosen_exit,
        summary,
    }
}

pub struct FormalVerificationRequest<'a> {
    pub root: &'a Path,
    pub touched_files: &'a [String],
    pub all_files: Option<&'a [String]>,
    pub base_verify: Option<&'a VerifyConfig>,
    pub claimed_tier: Option<&'a str>,
    pub mutation_control: Option<&'a Value>,
    pub target_modules: Option<&'a [String]>,
    pub timeout_ms: u64,
    pub env: &'a BTreeMap<String, String>,
}

pub fn run_formal_verification(req: &FormalVerificationRequest<'_>) -> FormalVerificationResult {
    let formal_command = req
        .base_verify
        .and_then(|v| v.formal_command())
        .map(str::trim)
        .filter(|s| !s.is_empty());
    let scope = discover_formal_scope(req.root, req.touched_files, req.all_files, formal_command);
    let effective_targets: Vec<String> = match req.target_modules {
        Some(list) if !list.is_empty() => list
            .iter()
            .filter(|m| is_production_code_file(m))
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        _ => scope.touched_prod_files.clone(),
    };
    let norm_claim = req.claimed_tier.map(|s| s.trim().to_ascii_lowercase());
    let claimed_positive_code =
        matches!(norm_claim.as_deref(), Some("proved_solver_code" | "proved"));

    if !scope.applicable {
        if claimed_positive_code {
            let claim_s = norm_claim.as_deref().unwrap_or("");
            let msg = format_teaching_detail(
                &format!("Claimed formal={claim_s} with zero changed or verified formal test files"),
                "Add a code-bound formal test importing production code, or report formal=not-applicable",
                "pdd prove",
            );
            return FormalVerificationResult {
                applicable: true,
                ok: false,
                state: "failed".to_string(),
                tier: "failed".to_string(),
                satisfies_code_verification: false,
                files: Vec::new(),
                formal_proofs: Vec::new(),
                target_modules: effective_targets,
                invariant_rules: Vec::new(),
                mutation_control: None,
                errors: vec![format!(
                    "Error: formal verification: [formal-empty-claim] {msg}"
                )],
                not_proved_reasons: Vec::new(),
                advisory: None,
                summary: format!("Formal: failed (claimed {claim_s} with 0 formal test files)"),
            };
        }
        return FormalVerificationResult {
            applicable: false,
            ok: true,
            state: "not-applicable".to_string(),
            tier: "not-applicable".to_string(),
            satisfies_code_verification: true,
            files: Vec::new(),
            formal_proofs: Vec::new(),
            target_modules: effective_targets,
            invariant_rules: Vec::new(),
            mutation_control: None,
            errors: Vec::new(),
            not_proved_reasons: Vec::new(),
            advisory: None,
            summary: "Formal: not-applicable".to_string(),
        };
    }

    if scope.formal_files.is_empty() && formal_command.is_none() {
        if claimed_positive_code {
            let claim_s = norm_claim.as_deref().unwrap_or("");
            let msg = format_teaching_detail(
                &format!("Claimed formal={claim_s} with zero formal test files"),
                "Add a code-bound formal/property test (e.g., seeded PRNG or finite grid) importing the production module",
                "pdd prove",
            );
            return FormalVerificationResult {
                applicable: true,
                ok: false,
                state: "failed".to_string(),
                tier: "failed".to_string(),
                satisfies_code_verification: false,
                files: Vec::new(),
                formal_proofs: Vec::new(),
                target_modules: effective_targets,
                invariant_rules: scope.invariant_rules,
                mutation_control: None,
                errors: vec![format!(
                    "Error: formal verification: [formal-empty-claim] {msg}"
                )],
                not_proved_reasons: Vec::new(),
                advisory: None,
                summary: format!("Formal: failed (claimed {claim_s} with 0 formal test files)"),
            };
        }
        let sources_label = scope
            .invariant_sources
            .iter()
            .take(3)
            .cloned()
            .collect::<Vec<_>>()
            .join(", ");
        let advisory = format!(
            "Formal: missing (advisory: {} invariant rule(s) in {sources_label}; add a zero-install code-bound formal/property test or confirm not-applicable)",
            scope.invariant_rules.len()
        );
        return FormalVerificationResult {
            applicable: true,
            ok: true,
            state: "missing".to_string(),
            tier: "missing".to_string(),
            satisfies_code_verification: false,
            files: Vec::new(),
            formal_proofs: Vec::new(),
            target_modules: effective_targets,
            invariant_rules: scope.invariant_rules,
            mutation_control: None,
            errors: Vec::new(),
            not_proved_reasons: Vec::new(),
            advisory: Some(advisory.clone()),
            summary: advisory,
        };
    }

    let real_root = fs::canonicalize(req.root).unwrap_or_else(|_| req.root.to_path_buf());
    let stages =
        formal_command.and_then(|cmd| command::resolve(&real_root, cmd, &scope.all_repo_files));
    let mut runs = Vec::new();
    if let Some(stages) = &stages {
        runs = run_formal_command_stages(&real_root, stages, req.timeout_ms, req.env);
    } else if formal_command.is_some() {
        let run = run_isolated_formal_file(
            &real_root,
            None,
            None,
            formal_command,
            None,
            req.timeout_ms,
            req.env,
        );
        runs.push((run, vec![None]));
    } else {
        for file in &scope.formal_files {
            let run = run_isolated_formal_file(
                &real_root,
                None,
                Some(file),
                None,
                None,
                req.timeout_ms,
                req.env,
            );
            runs.push((run, vec![Some(file.as_str())]));
        }
    }

    let mut file_results = Vec::new();
    let mut formal_proofs = Vec::new();
    let mut errors = Vec::new();
    let mut not_proved_reasons = Vec::new();
    let mutation_control_passed = is_failing_mutation_control(req.mutation_control);

    let total_passed = runs.iter().map(|(run, _)| run.passed).sum::<usize>();
    for (run, file, index) in runs.iter().flat_map(|(run, files)| {
        files
            .iter()
            .enumerate()
            .map(move |(index, file)| (run, *file, index))
    }) {
        let (passed, failed, skipped, total) = run
            .gradle_counts
            .get(index)
            .map_or((run.passed, run.failed, run.skipped, run.total), |counts| {
                (counts.passed, counts.failed, counts.skipped, counts.total)
            });
        let binding = match file {
            Some(file) => inspect_formal_file_binding(
                &real_root,
                file,
                &effective_targets,
                Some(&scope.all_repo_files),
            ),
            None => FormalBinding {
                file: "pdd.json".to_string(),
                language: "other".to_string(),
                imported_production_modules: Vec::new(),
                covers_targets: false,
                code_bound: false,
                has_solver_import: false,
                has_code_bound_solver: false,
                has_property_testing: false,
                is_standalone_z3: false,
                tier: "proved_spec_model".to_string(),
                satisfies_code_verification: false,
                reason:
                    "No concrete formal test files could be verified for verify.formal_command."
                        .to_string(),
            },
        };
        let file_name = &binding.file;

        let has_solver_evidence = binding.has_code_bound_solver;
        let file_tier = if run.ok {
            if !binding.code_bound {
                "proved_spec_model"
            } else if has_solver_evidence && mutation_control_passed && binding.covers_targets {
                "proved_solver_code"
            } else {
                "bounded"
            }
        } else {
            "failed"
        };

        file_results.push(FormalFileResult {
            file: file_name.clone(),
            runner_kind: run.runner_kind.clone(),
            command: run.command.clone(),
            ok: run.ok,
            timed_out: run.timed_out,
            missing_runner: run.missing_runner,
            interrupted: run.interrupted.is_some(),
            signal: run.interrupted.clone(),
            exit_code: run.exit_code,
            duration_ms: run.duration_ms,
            passed,
            failed,
            skipped,
            total,
            summary: run.summary.clone(),
            language: binding.language.clone(),
            code_bound: binding.code_bound,
            imported_production_modules: binding.imported_production_modules.clone(),
            has_code_bound_solver: has_solver_evidence,
            has_property_testing: binding.has_property_testing,
            is_standalone_z3: binding.is_standalone_z3,
            tier: file_tier.to_string(),
        });

        let proof_tier = if file_tier == "proved_solver_code"
            || (claimed_positive_code && !binding.code_bound)
        {
            "proved_solver_code"
        } else {
            file_tier
        };
        formal_proofs.push(FormalProofRecord {
            id: file_name.clone(),
            file: file_name.clone(),
            tier: proof_tier.to_string(),
            code_bound: binding.code_bound,
            executed_production_modules: if run.ok {
                binding.imported_production_modules.clone()
            } else {
                Vec::new()
            },
            imported_production_modules: binding.imported_production_modules.clone(),
            target_modules: effective_targets.clone(),
            mutation_control: req.mutation_control.cloned(),
            satisfies_code: claimed_positive_code || file_tier == "proved_solver_code",
            for_code_verification: claimed_positive_code || file_tier == "proved_solver_code",
            passed,
            total,
            skipped,
        });

        if run.timed_out {
            not_proved_reasons.push(format!(
                "Formal verification of \"{}\" timed out ({}); rerun with --timeout MIN.",
                file_name, run.summary
            ));
        } else if let Some(label) = run.interrupted.as_deref() {
            not_proved_reasons.push(format!(
                "{}:1 [formal-interrupted] Formal verification of \"{}\" was interrupted by {label} before it finished; its result is unknown. Rerun without interrupting it; pass --timeout MIN for a hard per-step limit.",
                file_name, file_name
            ));
        } else if run.missing_runner {
            not_proved_reasons.push(format!(
                "Formal verification of \"{}\" could not run: {}.",
                file_name, run.summary
            ));
        } else if !run.ok {
            if run.skipped > 0 && run.failed == 0 && run.exit_code == Some(0) {
                errors.push(format!(
                    "Error: formal verification: {}:1 [formal-skipped-tests] {} skipped test(s) in formal file \"{}\" (skipped tests never satisfy formal verification).",
                    file_name, run.skipped, file_name
                ));
            } else if let Some(code @ (0 | 5)) = run.exit_code.filter(|_| run.total == 0) {
                errors.push(format!(
                    "Error: formal verification: {file_name}:1 [formal-zero-tests] Formal file \"{file_name}\" exited {code} with 0 executed tests."
                ));
            } else {
                errors.push(format!(
                    "Error: formal verification: {}:1 [formal-test-failed] Formal verification failed ({}).",
                    file_name, run.summary
                ));
            }
        } else if !binding.code_bound {
            let target_hint = if effective_targets.is_empty() {
                "src/...".to_string()
            } else {
                effective_targets
                    .iter()
                    .take(3)
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            let detail = format_teaching_detail(
                &binding.reason,
                &if file.is_some() {
                    format!("Import and execute the real production module ({target_hint}) inside \"{file_name}\" instead of verifying a standalone spec model")
                } else {
                    "Name concrete code-bound formal test files in verify.formal_command in pdd.json, for example a test file under tests/".to_string()
                },
                "pdd prove",
            );
            not_proved_reasons.push(format!("{}:1 [formal-spec-model-only] {detail}", file_name));
            if claimed_positive_code {
                let claim_s = norm_claim.as_deref().unwrap_or("");
                errors.push(format!(
                    "Error: formal verification: {}:1 [formal-spec-model-refused] Refused formal={claim_s} claim: {}",
                    file_name, binding.reason
                ));
            }
        }
    }

    let all_ok = file_results.iter().all(|f| f.ok);
    let any_unbound = file_results.iter().any(|f| f.ok && !f.code_bound);
    let all_solver_bound = all_ok
        && !file_results.is_empty()
        && file_results.iter().all(|f| f.tier == "proved_solver_code");

    let (state, tier, satisfies_code_verification, summary) = if !errors.is_empty() || !all_ok {
        let only_not_proved = errors.is_empty() && !not_proved_reasons.is_empty();
        if only_not_proved {
            (
                "not-run",
                "not-run",
                false,
                format!("Formal: not proved ({})", not_proved_reasons[0]),
            )
        } else {
            let failed_list: Vec<&str> = file_results
                .iter()
                .filter(|f| !f.ok)
                .map(|f| f.file.as_str())
                .collect();
            let detail = if !failed_list.is_empty() {
                failed_list.join(", ")
            } else {
                errors.first().cloned().unwrap_or_default()
            };
            (
                "failed",
                "failed",
                false,
                format!("Formal: failed ({detail})"),
            )
        }
    } else if any_unbound {
        (
            "proved_spec_model",
            "proved_spec_model",
            false,
            format!("Formal: proved_spec_model ({total_passed} passed, not code-bound)"),
        )
    } else if all_solver_bound {
        (
            "proved_solver_code",
            "proved_solver_code",
            true,
            format!("Formal: proved_solver_code ({total_passed} passed, code-bound)"),
        )
    } else {
        if norm_claim.as_deref() == Some("proved_solver_code") {
            not_proved_reasons.push(
                "Formal claimed proved_solver_code without verified code-bound solver + failing production-code mutation control; classified as bounded."
                    .to_string(),
            );
        }
        (
            "bounded",
            "bounded",
            true,
            format!("Formal: bounded ({total_passed} passed, code-bound)"),
        )
    };

    FormalVerificationResult {
        applicable: true,
        ok: errors.is_empty() && not_proved_reasons.is_empty(),
        state: state.to_string(),
        tier: tier.to_string(),
        satisfies_code_verification,
        files: file_results,
        formal_proofs,
        target_modules: effective_targets,
        invariant_rules: scope.invariant_rules,
        mutation_control: req.mutation_control.cloned(),
        errors,
        not_proved_reasons,
        advisory: None,
        summary,
    }
}

#[cfg(test)]
mod interrupt_tests {
    use super::interrupt_label;

    #[test]
    fn every_signal_exit_is_an_interruption() {
        assert_eq!(
            interrupt_label(Some("SIGKILL"), None).as_deref(),
            Some("SIGKILL")
        );
        assert_eq!(
            interrupt_label(Some("SIGSEGV"), None).as_deref(),
            Some("SIGSEGV")
        );
        assert_eq!(
            interrupt_label(None, Some(137)).as_deref(),
            Some("SIGKILL (exit 137)")
        );
        assert_eq!(
            interrupt_label(None, Some(130)).as_deref(),
            Some("SIGINT (exit 130)")
        );
        assert_eq!(
            interrupt_label(None, Some(129)).as_deref(),
            Some("SIGHUP (exit 129)")
        );
        assert_eq!(
            interrupt_label(None, Some(192)).as_deref(),
            Some("SIG64 (exit 192)")
        );
        assert_eq!(interrupt_label(None, Some(128)), None);
        assert_eq!(interrupt_label(None, Some(193)), None);
        assert_eq!(interrupt_label(None, Some(1)), None);
        assert_eq!(interrupt_label(None, Some(0)), None);
    }
}
