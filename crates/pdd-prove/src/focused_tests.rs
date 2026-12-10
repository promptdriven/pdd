//! Helpers for `--focused` unrun-test detection and dirty-worktree warnings (#3958).

use crate::runner::{ProveOutput, EXIT_NOT_PROVED, OUTCOME_NOT_PROVED, OUTCOME_PROVED};
use crate::script_trust::command_with_npm_bodies;
use pdd_core::ownership::is_test_owned_path;
use pdd_infra::git::{git_exec, split_null_tokens};
use pdd_infra::glob_regex::compile_glob_matcher;
use pdd_infra::path::is_canonical_repo_path;
use pdd_infra::redact::format_teaching_detail;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use pdd_infra::test_paths::{is_test_target_file, NON_SCENARIO_TEST_DIRS};
use regex::Regex;
use serde_json::{json, Value};
use std::collections::{BTreeSet, HashSet};
use std::path::Path;
use std::sync::OnceLock;

const NON_TEST_EXTENSIONS: &[&str] = &[
    ".json", ".jsonl", ".md", ".mdx", ".txt", ".yml", ".yaml", ".toml", ".ini", ".cfg", ".snap",
    ".svg", ".png", ".jpg", ".jpeg", ".gif", ".webp", ".pdf", ".csv", ".tsv", ".xml", ".html",
    ".css", ".lock", ".sql",
];

const HELPER_DIR_NAMES: &[&str] = &["common", "helpers", "helper", "support"];

const SHELL_OPERATORS: &str = ";&|()<>`";

fn extra_test_filename_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:^|/)(?:[^/]+_test\.(?:rb|sh|c|cc|cpp|ts|js|mjs|cjs|tsx|jsx|ex|exs)|[^/]+_spec\.(?:rb|exs|lua)|[^/]+Tests?\.(?:java|kt|scala|php|cs|swift)|test_[^/]+\.sh)$",
        )
        .expect("re")
    })
}

fn tok_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"'[^']*'|\x22[^\x22]*\x22|[;&|()<>`]+|[^'\x22\s;&|()<>`]+").expect("re")
    })
}

fn normalize_rel(path: &str) -> String {
    let norm_slashes = path.trim().replace('\\', "/");
    let mut s = norm_slashes.as_str();
    while let Some(rest) = s.strip_prefix("./") {
        s = rest;
    }
    s.to_string()
}

/// Returns `true` when `path` is an executable unit/integration test file whose
/// edits must not be silently skipped under `pdd prove --focused`.
///
/// Excludes non-test data/baseline/scenario files (such as `tests/*.json`),
/// fixture/snapshot/mock/helper directories, and production Rust modules under
/// `src/` (via `is_test_owned_path`).
pub(crate) fn is_modified_test_file(path: &str) -> bool {
    if !is_canonical_repo_path(path) || !is_test_owned_path(path) {
        return false;
    }
    let lower = path.to_ascii_lowercase();
    if NON_TEST_EXTENSIONS.iter().any(|ext| lower.ends_with(ext)) {
        return false;
    }
    let parts: Vec<&str> = lower.split('/').collect();
    if parts.len() > 1 {
        let dirs = &parts[..parts.len() - 1];
        if dirs
            .iter()
            .any(|seg| NON_SCENARIO_TEST_DIRS.contains(seg) || HELPER_DIR_NAMES.contains(seg))
        {
            return false;
        }
    }
    if is_test_target_file(path) || extra_test_filename_re().is_match(path) {
        return true;
    }
    // Rust integration tests live under `tests/*.rs` without a `_test` suffix.
    if lower.ends_with(".rs") {
        let base = parts.last().copied().unwrap_or("");
        return !matches!(base, "mod.rs" | "lib.rs" | "main.rs");
    }
    false
}

/// Returns `true` when `cmd` (or a transitive `npm run` script body it invokes)
/// explicitly targets `test_path` by file path, directory prefix, glob,
/// `unittest` dotted module, `cargo test --test <stem>`, or Go `./pkg/...`.
pub(crate) fn command_covers_test_file(
    cmd: &str,
    test_path: &str,
    pkg_scripts: Option<&serde_json::Map<String, Value>>,
) -> bool {
    let target = normalize_rel(test_path);
    if target.is_empty() {
        return false;
    }
    let py_mod = target
        .strip_suffix(".py")
        .map(|stem| stem.replace('/', "."));
    let expanded = command_with_npm_bodies(cmd, pkg_scripts);
    for command in &expanded {
        if single_command_covers_test_file(command, &target, py_mod.as_deref()) {
            return true;
        }
    }
    false
}

fn single_command_covers_test_file(command: &str, target: &str, py_mod: Option<&str>) -> bool {
    let mut expecting_cargo_test = false;
    let mut expecting_cargo_pkg = false;
    let mut cargo_pkg: Option<String> = None;
    let mut cargo_test_stems: Vec<String> = Vec::new();

    for m in tok_re().find_iter(command) {
        let raw = m.as_str();
        let tok = match raw
            .strip_prefix('\'')
            .and_then(|s| s.strip_suffix('\''))
            .or_else(|| raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')))
        {
            Some(quoted) => quoted,
            None if raw.chars().all(|c| SHELL_OPERATORS.contains(c)) => {
                if check_cargo_test_match(target, cargo_pkg.as_deref(), &cargo_test_stems) {
                    return true;
                }
                expecting_cargo_test = false;
                expecting_cargo_pkg = false;
                cargo_pkg = None;
                cargo_test_stems.clear();
                continue;
            }
            None => raw,
        };
        if tok.is_empty() {
            continue;
        }
        if expecting_cargo_test {
            expecting_cargo_test = false;
            if !tok.starts_with('-') {
                cargo_test_stems.push(tok.to_string());
                continue;
            }
        }
        if expecting_cargo_pkg {
            expecting_cargo_pkg = false;
            if !tok.starts_with('-') {
                cargo_pkg = Some(tok.to_string());
                continue;
            }
        }
        if tok == "--test" {
            expecting_cargo_test = true;
            continue;
        }
        if let Some(stem) = tok.strip_prefix("--test=") {
            if !stem.is_empty() {
                cargo_test_stems.push(stem.to_string());
            }
            continue;
        }
        if matches!(tok, "-p" | "--package") {
            expecting_cargo_pkg = true;
            continue;
        }
        if let Some(pkg) = tok.strip_prefix("--package=") {
            if !pkg.is_empty() {
                cargo_pkg = Some(pkg.to_string());
            }
            continue;
        }
        if tok.starts_with('-') || tok.contains("://") || tok.contains('=') {
            continue;
        }

        let norm = normalize_rel(tok);
        if norm.is_empty() || norm.starts_with('/') || norm.starts_with("..") {
            continue;
        }
        // Strip pytest node selector suffix (`tests/test_a.py::TestCls::test_fn`).
        let base_tok = norm.split_once("::").map(|(p, _)| p).unwrap_or(&norm);
        if base_tok == target {
            return true;
        }
        if let Some(prefix) = base_tok.strip_suffix("/...") {
            if target.ends_with("_test.go")
                && (prefix.is_empty() || prefix == "." || target.starts_with(&format!("{prefix}/")))
            {
                return true;
            }
        }
        if base_tok == "..." && target.ends_with("_test.go") {
            return true;
        }
        if base_tok.contains('*')
            && compile_glob_matcher(base_tok).is_some_and(|matcher| matcher.matches(target))
        {
            return true;
        }
        let dir = base_tok.trim_end_matches('/');
        if !dir.is_empty() && dir != "." && target.starts_with(&format!("{dir}/")) {
            return true;
        }
        if let Some(mod_path) = py_mod {
            if !base_tok.contains('/')
                && base_tok.contains('.')
                && (base_tok == mod_path || base_tok.starts_with(&format!("{mod_path}.")))
            {
                return true;
            }
        }
    }

    check_cargo_test_match(target, cargo_pkg.as_deref(), &cargo_test_stems)
}

fn check_cargo_test_match(target: &str, cargo_pkg: Option<&str>, stems: &[String]) -> bool {
    if stems.is_empty() || !target.ends_with(".rs") {
        return false;
    }
    for stem in stems {
        let exact = format!("tests/{stem}.rs");
        let nested_suffix = format!("/tests/{stem}.rs");
        if target == exact {
            return true;
        }
        if target.ends_with(&nested_suffix) {
            match cargo_pkg {
                None => return true,
                Some(pkg) => {
                    if target == format!("crates/{pkg}/tests/{stem}.rs")
                        || target == format!("{pkg}/tests/{stem}.rs")
                    {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Finds active modified test files in `active_touched_files` that were neither
/// matched by an executed `verify.paths` recipe's `when` globs, referenced in
/// an executed `verify.paths` recipe's `run` command, nor executed by formal
/// verification.
pub(crate) fn find_unrun_modified_tests(
    active_touched_files: &[String],
    executed_paths: &[(&str, &[String])],
    formal_executed_files: &HashSet<&str>,
    pkg_scripts: Option<&serde_json::Map<String, Value>>,
) -> Vec<String> {
    let mut unrun = BTreeSet::new();
    for path in active_touched_files {
        if !is_modified_test_file(path) {
            continue;
        }
        if formal_executed_files.contains(path.as_str()) {
            continue;
        }
        let covered_by_path = executed_paths.iter().any(|(run_cmd, matched_files)| {
            matched_files.iter().any(|mf| mf == path)
                || command_covers_test_file(run_cmd, path, pkg_scripts)
        });
        if !covered_by_path {
            unrun.insert(path.clone());
        }
    }
    unrun.into_iter().collect()
}

pub(crate) fn inspect_worktree_status(root: &Path) -> (bool, bool, Vec<String>, &'static str) {
    let status_res = git_exec(root, &["status", "--porcelain", "-z", "-uall"]);
    let status_failed = !status_res.ok();
    let mut dirty_files = Vec::new();
    if !status_failed {
        for tok in split_null_tokens(&status_res.stdout_utf8()) {
            if tok.len() >= 4 {
                dirty_files.push(tok[3..].to_string());
            }
        }
    }
    let dirty = !status_failed && !dirty_files.is_empty();
    let proof_scope = if status_failed {
        "unknown"
    } else if dirty {
        "working-tree"
    } else {
        "commit"
    };
    (status_failed, dirty, dirty_files, proof_scope)
}

pub(crate) fn format_require_clean_reason(status_failed: bool, dirty_files: &[String]) -> String {
    let detail = if status_failed {
        format_teaching_detail(
            "--require-clean requires a clean committed worktree, but `git status` failed (proofScope: \"unknown\")",
            "Fix the Git repository status error and rerun `pdd prove --require-clean`",
            "pdd prove --require-clean",
        )
    } else {
        let preview: Vec<&str> = dirty_files.iter().take(12).map(String::as_str).collect();
        let more = if dirty_files.len() > 12 {
            format!(" (+{} more)", dirty_files.len() - 12)
        } else {
            String::new()
        };
        format_teaching_detail(
            &format!(
                "--require-clean requires a clean committed worktree, but uncommitted changes are present ({}{more})",
                preview.join(", ")
            ),
            "Commit or stash all uncommitted changes before rerunning `pdd prove --require-clean`",
            "pdd prove --require-clean",
        )
    };
    format!("[dirty-worktree] {detail}")
}

pub(crate) fn format_dirty_worktree_warning(dirty_files: &[String]) -> String {
    let count = dirty_files.len();
    let preview: Vec<&str> = dirty_files.iter().take(4).map(String::as_str).collect();
    let more = if count > 4 {
        format!(" (+{} more)", count - 4)
    } else {
        String::new()
    };
    let files_part = if preview.is_empty() {
        String::new()
    } else {
        format!(": {}{more}", preview.join(", "))
    };
    format!(
        "Warning: proof ran on an uncommitted dirty working tree (proofScope: \"working-tree\", {count} uncommitted file{}{files_part}) rather than a clean commit. Commit changes or pass --require-clean to enforce a clean worktree.",
        if count == 1 { "" } else { "s" }
    )
}

pub(crate) fn bug_contrast_require_clean_output(
    root: &Path,
    json_mode: bool,
) -> Option<ProveOutput> {
    let (status_failed, dirty, dirty_files, proof_scope) = inspect_worktree_status(root);
    if !dirty && !status_failed {
        return None;
    }
    let reason_msg = format_require_clean_reason(status_failed, &dirty_files);
    let mut rec_map = serde_json::Map::new();
    rec_map.insert("schema_version".into(), json!("pdd.prove.v1"));
    rec_map.insert("mode".into(), json!("bug-contrast"));
    rec_map.insert("outcome".into(), json!(OUTCOME_NOT_PROVED));
    rec_map.insert("reason".into(), json!("dirty-worktree"));
    rec_map.insert("exit_code".into(), json!(EXIT_NOT_PROVED));
    rec_map.insert("dirty".into(), json!(dirty));
    rec_map.insert("proofScope".into(), json!(proof_scope));
    if !dirty_files.is_empty() {
        let truncated: Vec<&String> = dirty_files.iter().take(12).collect();
        rec_map.insert("dirtyFiles".into(), json!(truncated));
    }
    rec_map.insert("notProvedReasons".into(), json!([reason_msg]));
    let receipt = Value::Object(rec_map);
    if json_mode {
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n",
            serde_json::to_string_pretty(&receipt).unwrap_or_default()
        ));
    } else {
        write_stderr_safe(&format!(
            "{OUTCOME_NOT_PROVED} [dirty-worktree]: {reason_msg}\n"
        ));
    }
    Some(ProveOutput {
        exit_code: EXIT_NOT_PROVED,
        outcome: OUTCOME_NOT_PROVED.to_string(),
        receipt: Some(receipt),
    })
}

pub(crate) fn format_focused_unrun_tests_reason(unrun_modified_tests: &[String]) -> String {
    let detail = format_teaching_detail(
        &format!(
            "Modified test file(s) were not run because --focused skipped repo-wide verify.test and no executed verify.paths recipe covers them: {}",
            unrun_modified_tests.join(", ")
        ),
        "Add a verify.paths recipe in pdd.json covering these test file(s), or rerun without --focused to run the full test suite",
        "pdd prove",
    );
    format!("[focused-unrun-tests] {detail}")
}

pub(crate) fn format_focused_skip_line(unrun_modified_tests: &[String]) -> String {
    if unrun_modified_tests.is_empty() {
        "  – Tests skipped (--focused)".to_string()
    } else {
        let n = unrun_modified_tests.len();
        format!(
            "  – Tests skipped (--focused; {n} modified test file{} unrun)",
            if n == 1 { "" } else { "s" }
        )
    }
}

pub(crate) fn emit_verify_outcome_text(
    step_lines: &mut Vec<String>,
    outcome: &str,
    dirty_warning: Option<&str>,
    not_proved_reasons: &[String],
    failed_errors: &[String],
) {
    if outcome == OUTCOME_PROVED {
        if let Some(warn) = dirty_warning {
            step_lines.push(warn.to_string());
            write_stderr_safe(&format!("{warn}\n"));
        }
        let _ = write_stdout_epipe_safe(&format!("{}\nProved.\n", step_lines.join("\n")));
    } else if outcome == OUTCOME_NOT_PROVED {
        let bullets = not_proved_reasons
            .iter()
            .map(|r| format!("  - {r}"))
            .collect::<Vec<_>>()
            .join("\n");
        let has_fix = not_proved_reasons.iter().any(|r| r.contains("Fix:"));
        let fix_line = if has_fix {
            ""
        } else {
            "\nFix: resolve the items above and rerun `pdd prove`."
        };
        let n = not_proved_reasons.len();
        let _ = write_stdout_epipe_safe(&format!(
            "{}\n{bullets}\nNot proved. {n} thing{} to fix.{fix_line}\n",
            step_lines.join("\n"),
            if n == 1 { "" } else { "s" }
        ));
    } else {
        write_stderr_safe(&format!("{}\n", step_lines.join("\n")));
        for err in failed_errors {
            write_stderr_safe(&format!("{err}\n"));
        }
        let n = failed_errors.len();
        write_stderr_safe(&format!(
            "Failed. {n} check{} failed.\n",
            if n == 1 { "" } else { "s" }
        ));
    }
}

#[cfg(test)]
mod tests {
    use super::{
        command_covers_test_file, find_unrun_modified_tests, format_dirty_worktree_warning,
        is_modified_test_file,
    };
    use std::collections::HashSet;

    #[test]
    fn modified_test_file_classification_excludes_data_and_prod_rust() {
        assert!(is_modified_test_file("tests/test_outbound.py"));
        assert!(is_modified_test_file("tests/checkout.formal.test.mjs"));
        assert!(is_modified_test_file("src/utils.test.ts"));
        assert!(is_modified_test_file("pkg/handler_test.go"));
        assert!(is_modified_test_file(
            "crates/pdd-prove/tests/prove_3971_3972.rs"
        ));
        assert!(is_modified_test_file(
            "checkout/src/test/java/shop/CheckoutFormalTest.java"
        ));

        // Baselines, PDD scenario JSONs, fixtures, and production source are excluded.
        assert!(!is_modified_test_file(
            "tests/architecture_ratchet_baseline.json"
        ));
        assert!(!is_modified_test_file("tests/ruff_baseline.json"));
        assert!(!is_modified_test_file("tests/my-story.json"));
        assert!(!is_modified_test_file("tests/fixtures/test_sample.py"));
        assert!(!is_modified_test_file("tests/conftest.py"));
        assert!(!is_modified_test_file("tests/__init__.py"));
        assert!(!is_modified_test_file("src/app/outbound.py"));
        assert!(!is_modified_test_file(
            "crates/pdd-runtime/src/compiled_test.rs"
        ));
    }

    #[test]
    fn command_coverage_matches_exact_dir_glob_and_runners_without_false_positives() {
        let cmd = ".venv/bin/python -m pytest -q tests/test_cli_smoke.py tests/test_core_smoke.py";
        assert!(!command_covers_test_file(
            cmd,
            "tests/test_outbound.py",
            None
        ));
        assert!(command_covers_test_file(
            cmd,
            "tests/test_cli_smoke.py",
            None
        ));

        assert!(command_covers_test_file(
            "pytest -q tests/test_outbound.py::TestSend::test_retry",
            "tests/test_outbound.py",
            None
        ));
        assert!(command_covers_test_file(
            "pytest -q tests/",
            "tests/test_outbound.py",
            None
        ));
        assert!(command_covers_test_file(
            "pytest -q tests/test_*.py",
            "tests/test_outbound.py",
            None
        ));
        assert!(command_covers_test_file(
            "python3 -m unittest tests.test_outbound.TestSend",
            "tests/test_outbound.py",
            None
        ));
        assert!(command_covers_test_file(
            "cargo test -p pdd-prove --test prove_3971_3972",
            "crates/pdd-prove/tests/prove_3971_3972.rs",
            None
        ));
        assert!(!command_covers_test_file(
            "cargo test -p pdd-core --test prove_3971_3972",
            "crates/pdd-prove/tests/prove_3971_3972.rs",
            None
        ));
        assert!(command_covers_test_file(
            "go test ./pkg/...",
            "pkg/sub/handler_test.go",
            None
        ));
        assert!(!command_covers_test_file(
            "PYTHONPATH=tests python3 -m pytest tests/test_other.py",
            "tests/test_outbound.py",
            None
        ));
    }

    #[test]
    fn find_unrun_modified_tests_catches_only_uncovered_test_files() {
        let touched = vec![
            "src/app/outbound.py".to_string(),
            "tests/architecture_ratchet_baseline.json".to_string(),
            "tests/test_outbound.py".to_string(),
            "tests/test_cli_smoke.py".to_string(),
            "tests/test_formal.py".to_string(),
        ];
        let matched = vec!["src/app/outbound.py".to_string()];
        let executed: Vec<(&str, &[String])> = vec![(
            ".venv/bin/python -m pytest -q tests/test_cli_smoke.py",
            matched.as_slice(),
        )];
        let formal: HashSet<&str> = ["tests/test_formal.py"].into_iter().collect();

        let unrun = find_unrun_modified_tests(&touched, &executed, &formal, None);
        assert_eq!(unrun, vec!["tests/test_outbound.py".to_string()]);
    }

    #[test]
    fn dirty_warning_mentions_scope_files_and_require_clean() {
        let msg = format_dirty_worktree_warning(&[
            "src/outbound.py".to_string(),
            "tests/test_outbound.py".to_string(),
        ]);
        assert!(msg.contains("uncommitted dirty working tree"), "{msg}");
        assert!(msg.contains("proofScope: \"working-tree\""), "{msg}");
        assert!(msg.contains("src/outbound.py"), "{msg}");
        assert!(msg.contains("--require-clean"), "{msg}");
    }
}
