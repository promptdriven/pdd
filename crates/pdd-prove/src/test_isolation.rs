//! Structured failing test ID parsing and fail-closed base-vs-candidate isolation
//! for `pdd prove` `verify.test` execution (#3949).

use crate::detect::symlink_local_dependency_dirs;
use crate::stuck_watch::{exec_shell_watched, StuckWatchConfig, WatchedShellPhase};
use pdd_infra::git::git_exec;
use regex::Regex;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

/// Outcome of comparing candidate `verify.test` failures against merge-base `base_sha`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BaseTestComparison {
    /// Every candidate failing test ID is already failing identically in base.
    IsolatedPreexisting { preexisting: Vec<String> },
    /// Candidate introduced at least one new failing test ID not failing in base.
    NewFailures {
        new_failures: Vec<String>,
        preexisting: Vec<String>,
    },
    /// Isolation could not be proved safely (unparseable output, build/syntax error,
    /// or base check unavailable/errored); caller must fail closed as exit 1.
    FailClosed,
}

fn ansi_escape_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\x1b\[[0-9;?]*[ -/]*[@-~]").expect("re"))
}

fn strip_ansi(line: &str) -> String {
    ansi_escape_re().replace_all(line, "").into_owned()
}

fn trailing_duration_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?:\s*\(\s*\d+(?:\.\d+)?\s*(?:ms|s)\s*\)|\s+\d+(?:\.\d+)?\s*ms)\s*$")
            .expect("re")
    })
}

fn strip_trailing_duration(s: &str) -> String {
    trailing_duration_re()
        .replace(s.trim(), "")
        .trim()
        .to_string()
}

fn unisolatable_crash_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:\bERROR collecting\b|\bunittest\.loader\._FailedTest\b|\[(?:build|setup) failed\]|^error\[E\d+\]:|^error:\s+could not compile\b|\bfailed to compile\b|^(?:SyntaxError|IndentationError|TabError):|\bTest suite failed to run\b|\bTransform failed with \d+ error|\bFailed to parse source\b|^panic:)").expect("re")
    })
}

/// Returns `true` if test output indicates a compile, syntax, collection, build, or panic crash
/// that must never be excused by base-failure isolation.
pub fn has_unisolatable_crash_or_build_error(stdout: &str, stderr: &str) -> bool {
    for stream in [stderr, stdout] {
        for raw in stream.lines() {
            let clean = strip_ansi(raw);
            let trimmed = clean.trim();
            if !trimmed.is_empty() && unisolatable_crash_re().is_match(trimmed) {
                return true;
            }
        }
    }
    false
}

/// Parse structured failing test IDs from combined stdout and stderr across standard test runners:
/// - Python `unittest`: `FAIL: test_name (pkg.mod.TestClass)` / `ERROR: ...`
/// - `pytest`: `FAILED path/test.py::node` / `ERROR path/test.py::node` / `path/test.py::node FAILED`
/// - Rust `cargo test`: `test path::to::test ... FAILED`
/// - Go `go test`: `--- FAIL: TestName (0.00s)`
/// - Node / TAP: `not ok N - test name`, `✖ test name (1.2ms)`
/// - Jest / Vitest: `FAIL path/file.test.ts`, `FAIL path/file.test.ts > suite > case`, `✕ test name (3 ms)`, `× test name`, `● Suite › test`
pub fn parse_failing_test_ids(stdout: &str, stderr: &str) -> BTreeSet<String> {
    static UNITTEST_RE: OnceLock<Regex> = OnceLock::new();
    static PYTEST_SUMMARY_RE: OnceLock<Regex> = OnceLock::new();
    static PYTEST_VERBOSE_RE: OnceLock<Regex> = OnceLock::new();
    static RUST_RE: OnceLock<Regex> = OnceLock::new();
    static GO_RE: OnceLock<Regex> = OnceLock::new();
    static TAP_NOT_OK_RE: OnceLock<Regex> = OnceLock::new();
    static TAP_DIRECTIVE_RE: OnceLock<Regex> = OnceLock::new();
    static NODE_CROSS_RE: OnceLock<Regex> = OnceLock::new();
    static JEST_VITEST_INLINE_FAIL_RE: OnceLock<Regex> = OnceLock::new();
    static JEST_FILE_FAIL_RE: OnceLock<Regex> = OnceLock::new();
    static JEST_FILE_RESET_RE: OnceLock<Regex> = OnceLock::new();
    static JEST_CASE_CROSS_RE: OnceLock<Regex> = OnceLock::new();
    static JEST_BULLET_RE: OnceLock<Regex> = OnceLock::new();

    let unittest_re = UNITTEST_RE.get_or_init(|| {
        Regex::new(
            r"^(?:FAIL|ERROR):\s+([A-Za-z_][A-Za-z0-9_.-]*\s+\([^)\r\n]+\)(?:\s+\[[^\]\r\n]+\])?)\s*$",
        )
        .expect("re")
    });
    let pytest_summary_re = PYTEST_SUMMARY_RE
        .get_or_init(|| Regex::new(r"^(?:FAILED|ERROR)\s+(\S+::.+)$").expect("re"));
    let pytest_verbose_re = PYTEST_VERBOSE_RE.get_or_init(|| {
        Regex::new(r"^(\S+::.+?)\s+(?:FAILED|ERROR)(?:\s+\[\s*\d+%\s*\])?\s*$").expect("re")
    });
    let rust_re =
        RUST_RE.get_or_init(|| Regex::new(r"^test\s+(.+?)\s+\.\.\.\s+FAILED(?:\s|$)").expect("re"));
    let go_re =
        GO_RE.get_or_init(|| Regex::new(r"^---\s+FAIL:\s+(\S+)(?:\s+\([^)]*\))?\s*$").expect("re"));
    let tap_not_ok_re = TAP_NOT_OK_RE
        .get_or_init(|| Regex::new(r"^not ok\s+(\d+)(?:\s*(?:-\s*)?(.*))?$").expect("re"));
    let tap_directive_re =
        TAP_DIRECTIVE_RE.get_or_init(|| Regex::new(r"(?i)#\s*(?:SKIP|TODO)\b").expect("re"));
    let node_cross_re = NODE_CROSS_RE.get_or_init(|| Regex::new(r"^✖\s+(.+)$").expect("re"));
    let jest_vitest_inline_fail_re = JEST_VITEST_INLINE_FAIL_RE.get_or_init(|| {
        Regex::new(r"^FAIL\s+(\S+\.(?:[cm]?[jt]sx?|mjs|cjs|mts|cts)\s+>\s+.+)$").expect("re")
    });
    let jest_file_fail_re = JEST_FILE_FAIL_RE.get_or_init(|| {
        Regex::new(r"^FAIL\s+(\S+\.(?:[cm]?[jt]sx?|mjs|cjs|mts|cts))(?:\s+\([^)]*\))?\s*$")
            .expect("re")
    });
    let jest_file_reset_re = JEST_FILE_RESET_RE.get_or_init(|| {
        Regex::new(r"^(?:PASS\s+\S+|Test Suites:|Test Files|Ran all test suites)").expect("re")
    });
    let jest_case_cross_re =
        JEST_CASE_CROSS_RE.get_or_init(|| Regex::new(r"^[✕×]\s+(.+)$").expect("re"));
    let jest_bullet_re = JEST_BULLET_RE.get_or_init(|| Regex::new(r"^●\s+(.+)$").expect("re"));

    let mut ids = BTreeSet::new();
    for stream in [stdout, stderr] {
        let mut current_jest_file: Option<String> = None;
        for raw_line in stream.lines() {
            let clean = strip_ansi(raw_line);
            let line = clean.trim();
            if line.is_empty() {
                continue;
            }
            if jest_file_reset_re.is_match(line) {
                current_jest_file = None;
                continue;
            }
            if let Some(cap) = unittest_re.captures(line) {
                ids.insert(cap[1].trim().to_string());
                continue;
            }
            if let Some(cap) = pytest_summary_re.captures(line) {
                let raw_node = cap[1].trim();
                let node = raw_node.split(" - ").next().unwrap_or(raw_node).trim();
                if !node.is_empty() {
                    ids.insert(node.to_string());
                }
                continue;
            }
            if let Some(cap) = pytest_verbose_re.captures(line) {
                let node = cap[1].trim();
                if !node.is_empty() {
                    ids.insert(node.to_string());
                }
                continue;
            }
            if let Some(cap) = rust_re.captures(line) {
                let name = cap[1].trim();
                if !name.is_empty() {
                    ids.insert(name.to_string());
                }
                continue;
            }
            if let Some(cap) = go_re.captures(line) {
                let name = cap[1].trim();
                if !name.is_empty() {
                    ids.insert(name.to_string());
                }
                continue;
            }
            if let Some(cap) = tap_not_ok_re.captures(line) {
                if tap_directive_re.is_match(line) {
                    continue;
                }
                let raw_name = cap.get(2).map(|m| m.as_str()).unwrap_or("");
                let name = strip_trailing_duration(raw_name);
                if name.is_empty() {
                    ids.insert(format!("tap:{}", &cap[1]));
                } else {
                    ids.insert(name);
                }
                continue;
            }
            if let Some(cap) = node_cross_re.captures(line) {
                let name = strip_trailing_duration(&cap[1]);
                let lower = name.to_ascii_lowercase();
                if !name.is_empty()
                    && lower != "failing tests:"
                    && lower != "failing tests"
                    && !lower.starts_with("fail ")
                {
                    ids.insert(name);
                }
                continue;
            }
            if let Some(cap) = jest_vitest_inline_fail_re.captures(line) {
                let name = strip_trailing_duration(&cap[1]);
                if !name.is_empty() {
                    ids.insert(name);
                }
                continue;
            }
            if let Some(cap) = jest_file_fail_re.captures(line) {
                let file = cap[1].trim().to_string();
                ids.insert(format!("FAIL {file}"));
                current_jest_file = Some(file);
                continue;
            }
            if let Some(cap) = jest_case_cross_re.captures(line) {
                let name = strip_trailing_duration(&cap[1]);
                if !name.is_empty() {
                    if let Some(ref file) = current_jest_file {
                        if !name.starts_with(file.as_str()) {
                            ids.insert(format!("{file} :: {name}"));
                            continue;
                        }
                    }
                    ids.insert(name);
                }
                continue;
            }
            if let Some(cap) = jest_bullet_re.captures(line) {
                let name = strip_trailing_duration(&cap[1]);
                if !name.is_empty() && name != "Test suite failed to run" {
                    if let Some(ref file) = current_jest_file {
                        ids.insert(format!("{file} :: {name}"));
                    } else {
                        ids.insert(name);
                    }
                }
            }
        }
    }
    ids
}

struct TempBaseWorktree<'a> {
    root: &'a Path,
    _parent: tempfile::TempDir,
    worktree_path: PathBuf,
    created: bool,
    linked_dep_links: Vec<PathBuf>,
}

impl<'a> TempBaseWorktree<'a> {
    fn create(root: &'a Path, base_sha: &str, touched_files: &[String]) -> Result<Self, String> {
        let parent = tempfile::Builder::new()
            .prefix("pdd-prove-base-test-")
            .tempdir()
            .map_err(|e| e.to_string())?;
        let worktree_path = parent.path().join("base");
        let wt_str = worktree_path.to_string_lossy().into_owned();
        let add = git_exec(root, &["worktree", "add", "--detach", &wt_str, base_sha]);
        if !add.ok() {
            return Err(add.stderr_utf8());
        }
        let mut guard = Self {
            root,
            _parent: parent,
            worktree_path,
            created: true,
            linked_dep_links: Vec::new(),
        };
        let (links, _) =
            symlink_local_dependency_dirs(root, &[guard.worktree_path.as_path()], touched_files);
        guard.linked_dep_links = links;
        Ok(guard)
    }

    fn path(&self) -> &Path {
        &self.worktree_path
    }
}

impl Drop for TempBaseWorktree<'_> {
    fn drop(&mut self) {
        for link in &self.linked_dep_links {
            let _ = fs::remove_file(link);
        }
        if self.created {
            let wt_str = self.worktree_path.to_string_lossy();
            let _ = git_exec(self.root, &["worktree", "remove", "--force", &wt_str]);
        }
    }
}

/// Compare parsed failing test IDs from candidate and base runs strictly fail-closed.
pub fn classify_candidate_vs_base_failures(
    cand_stdout: &str,
    cand_stderr: &str,
    base_ok: bool,
    base_not_proved: bool,
    base_stdout: &str,
    base_stderr: &str,
) -> BaseTestComparison {
    if has_unisolatable_crash_or_build_error(cand_stdout, cand_stderr) {
        return BaseTestComparison::FailClosed;
    }
    let cand_ids = parse_failing_test_ids(cand_stdout, cand_stderr);
    if cand_ids.is_empty() {
        return BaseTestComparison::FailClosed;
    }
    if base_not_proved {
        return BaseTestComparison::FailClosed;
    }
    if base_ok {
        return BaseTestComparison::NewFailures {
            new_failures: cand_ids.into_iter().collect(),
            preexisting: Vec::new(),
        };
    }
    if has_unisolatable_crash_or_build_error(base_stdout, base_stderr) {
        return BaseTestComparison::FailClosed;
    }
    let base_ids = parse_failing_test_ids(base_stdout, base_stderr);
    if base_ids.is_empty() {
        return BaseTestComparison::FailClosed;
    }
    let mut new_failures = Vec::new();
    let mut preexisting = Vec::new();
    for id in cand_ids {
        if base_ids.contains(&id) {
            preexisting.push(id);
        } else {
            new_failures.push(id);
        }
    }
    if new_failures.is_empty() {
        BaseTestComparison::IsolatedPreexisting { preexisting }
    } else {
        BaseTestComparison::NewFailures {
            new_failures,
            preexisting,
        }
    }
}

/// When candidate `verify.test` failed cleanly, run `verify.test` once in a clean
/// temporary worktree at `base_sha` and compare structured failing test IDs fail-closed.
pub fn compare_failed_test_against_base(
    root: &Path,
    base_sha: &str,
    test_command: &str,
    touched_files: &[String],
    candidate: &WatchedShellPhase,
    scrubbed_env: &BTreeMap<String, String>,
    watch_cfg: &StuckWatchConfig,
) -> BaseTestComparison {
    // Fast fail-closed exit before creating any worktree when candidate output has
    // build/syntax/collection crashes or zero parseable failing test IDs.
    if has_unisolatable_crash_or_build_error(candidate.stdout(), candidate.stderr())
        || parse_failing_test_ids(candidate.stdout(), candidate.stderr()).is_empty()
    {
        return BaseTestComparison::FailClosed;
    }
    let Ok(base_wt) = TempBaseWorktree::create(root, base_sha, touched_files) else {
        return BaseTestComparison::FailClosed;
    };
    let base_run = exec_shell_watched(test_command, base_wt.path(), scrubbed_env, watch_cfg);
    let base_not_proved = base_run.timed_out()
        || base_run.stuck()
        || base_run.signal_terminated()
        || base_run.missing_runner_failure();
    drop(base_wt);
    classify_candidate_vs_base_failures(
        candidate.stdout(),
        candidate.stderr(),
        base_run.ok(),
        base_not_proved,
        base_run.stdout(),
        base_run.stderr(),
    )
}

/// Format a concise comma-separated list of test IDs for warnings/error diagnostics.
pub fn format_test_id_list(ids: &[String], max_items: usize) -> String {
    if ids.len() <= max_items {
        ids.join(", ")
    } else {
        let shown = ids[..max_items].join(", ");
        format!("{shown} (+{} more)", ids.len() - max_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_python_unittest_failures_and_errors_from_stderr() {
        let stderr = "\
.FE\n\
======================================================================\n\
ERROR: test_timeout (host.tests.test_rpc.TestRpc)\n\
----------------------------------------------------------------------\n\
Traceback (most recent call last):\n\
  File \"host/tests/test_rpc.py\", line 14, in test_timeout\n\
    raise RuntimeError('boom')\n\
RuntimeError: boom\n\
\n\
======================================================================\n\
FAIL: test_clamp (host.tests.test_math.TestMath)\n\
----------------------------------------------------------------------\n\
AssertionError: 3 != 4\n\
\n\
----------------------------------------------------------------------\n\
Ran 3 tests in 0.002s\n\
\n\
FAILED (failures=1, errors=1)\n";
        let ids = parse_failing_test_ids("", stderr);
        assert_eq!(
            ids,
            BTreeSet::from([
                "test_clamp (host.tests.test_math.TestMath)".to_string(),
                "test_timeout (host.tests.test_rpc.TestRpc)".to_string(),
            ])
        );
    }

    #[test]
    fn parses_pytest_rust_go_tap_node_jest_and_vitest_ids() {
        let pytest = "\
tests/test_calc.py::TestCalc::test_add FAILED [ 50%]\n\
FAILED tests/test_calc.py::TestCalc::test_add - assert 1 == 2\n\
ERROR tests/test_calc.py::test_setup[case a] - RuntimeError: nope\n";
        assert_eq!(
            parse_failing_test_ids(pytest, ""),
            BTreeSet::from([
                "tests/test_calc.py::TestCalc::test_add".to_string(),
                "tests/test_calc.py::test_setup[case a]".to_string(),
            ])
        );

        let rust = "\
running 2 tests\n\
test core::tests::ok_case ... ok\n\
test core::tests::bad_case ... FAILED\n\
test result: FAILED. 1 passed; 1 failed;\n";
        assert_eq!(
            parse_failing_test_ids(rust, ""),
            BTreeSet::from(["core::tests::bad_case".to_string()])
        );

        let go = "\
--- FAIL: TestServer (0.01s)\n\
    --- FAIL: TestServer/rejects_bad_header (0.00s)\n\
FAIL\n";
        assert_eq!(
            parse_failing_test_ids(go, ""),
            BTreeSet::from([
                "TestServer".to_string(),
                "TestServer/rejects_bad_header".to_string(),
            ])
        );

        let node_tap = "\
not ok 1 - handles empty input\n\
not ok 2 - skipped case # SKIP\n\
✖ rejects invalid token (12.4ms)\n\
✖ failing tests:\n";
        assert_eq!(
            parse_failing_test_ids(node_tap, ""),
            BTreeSet::from([
                "handles empty input".to_string(),
                "rejects invalid token".to_string(),
            ])
        );

        let jest = "\
\x1b[31mFAIL\x1b[39m src/calc.test.ts (1.23 s)\n\
  ✕ adds numbers (4 ms)\n\
\x1b[32mPASS\x1b[39m src/other.test.ts\n\
FAIL src/vitest.test.ts > math > divides safely 2ms\n";
        assert_eq!(
            parse_failing_test_ids(jest, ""),
            BTreeSet::from([
                "FAIL src/calc.test.ts".to_string(),
                "src/calc.test.ts :: adds numbers".to_string(),
                "src/vitest.test.ts > math > divides safely".to_string(),
            ])
        );
    }

    #[test]
    fn fails_closed_on_unparseable_crashes_and_build_errors() {
        assert!(parse_failing_test_ids("segfault boom", "").is_empty());
        assert_eq!(
            classify_candidate_vs_base_failures("boom", "", false, false, "boom", ""),
            BaseTestComparison::FailClosed
        );
        assert!(has_unisolatable_crash_or_build_error(
            "FAILED tests/test_a.py::test_old\nERROR collecting tests/test_new.py",
            ""
        ));
        assert_eq!(
            classify_candidate_vs_base_failures(
                "FAILED tests/test_a.py::test_old\nERROR collecting tests/test_new.py",
                "",
                false,
                false,
                "FAILED tests/test_a.py::test_old",
                ""
            ),
            BaseTestComparison::FailClosed
        );
        assert!(has_unisolatable_crash_or_build_error(
            "",
            "ERROR: host.tests.test_broken (unittest.loader._FailedTest)"
        ));
        assert!(has_unisolatable_crash_or_build_error(
            "",
            "SyntaxError: invalid syntax"
        ));
        assert!(has_unisolatable_crash_or_build_error(
            "",
            "error[E0425]: cannot find value `x`"
        ));
    }

    #[test]
    fn isolates_subset_and_rejects_any_new_failure() {
        let base = "FAILED tests/test_a.py::test_one\nFAILED tests/test_a.py::test_two\n";
        let cand_same = "FAILED tests/test_a.py::test_one\nFAILED tests/test_a.py::test_two\n";
        assert_eq!(
            classify_candidate_vs_base_failures(cand_same, "", false, false, base, ""),
            BaseTestComparison::IsolatedPreexisting {
                preexisting: vec![
                    "tests/test_a.py::test_one".to_string(),
                    "tests/test_a.py::test_two".to_string(),
                ]
            }
        );

        let cand_subset = "FAILED tests/test_a.py::test_one\n";
        assert_eq!(
            classify_candidate_vs_base_failures(cand_subset, "", false, false, base, ""),
            BaseTestComparison::IsolatedPreexisting {
                preexisting: vec!["tests/test_a.py::test_one".to_string()]
            }
        );

        let cand_new = "FAILED tests/test_a.py::test_one\nFAILED tests/test_b.py::test_new\n";
        assert_eq!(
            classify_candidate_vs_base_failures(cand_new, "", false, false, base, ""),
            BaseTestComparison::NewFailures {
                new_failures: vec!["tests/test_b.py::test_new".to_string()],
                preexisting: vec!["tests/test_a.py::test_one".to_string()],
            }
        );
    }
}
