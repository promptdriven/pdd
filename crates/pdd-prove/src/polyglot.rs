//! Multi-language test runner registry: auto-detection, invocation builders,
//! strict summary parsing, and canonical test-case extraction for
//! `node:test` (TAP v13), `vitest` (JUnit XML / verbose CLI), `pytest`
//! (JUnit XML / verbose CLI), `cargo test`, and `go test -json`.

use pdd_infra::fs_safe::read_bounded_utf8;
use pdd_infra::redact::strip_ansi;
use pdd_infra::subprocess::{current_env_map, run_direct_command};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

pub const TEST_RUNNER_KINDS: &[&str] = &["node:test", "vitest", "pytest", "cargo", "go"];

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TestCaseRecord {
    pub id: String,
    pub status: String,
    #[serde(rename = "durationMs")]
    pub duration_ms: Option<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TestCounts {
    pub total: usize,
    pub passed: usize,
    pub failed: usize,
    pub skipped: usize,
    pub format: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedReport {
    pub ok: bool,
    pub complete: bool,
    pub format: String,
    pub cases: Vec<TestCaseRecord>,
    pub counts: Option<TestCounts>,
    pub reason: Option<String>,
}

impl ParsedReport {
    fn bad(format: &str, reason: &str) -> Self {
        Self {
            ok: false,
            complete: false,
            format: format.to_string(),
            cases: Vec::new(),
            counts: None,
            reason: Some(reason.to_string()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunnerInvocation {
    pub kind: String,
    pub bin: String,
    pub args: Vec<String>,
    pub report_format: String,
    pub junit_path: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DetectedTestRunner {
    pub kind: String,
    pub command: String,
    pub report_format: String,
    pub detected_by: String,
}

pub fn normalize_runner_kind(kind: Option<&str>) -> Option<&'static str> {
    let raw = kind?.trim();
    if raw.is_empty() {
        return None;
    }
    match raw.to_ascii_lowercase().as_str() {
        "node:test" | "node" | "node-test" | "node-tap" | "tap" => Some("node:test"),
        "vitest" => Some("vitest"),
        "jest" => Some("jest"),
        "pytest" | "python" => Some("pytest"),
        "cargo" | "cargo test" | "cargo-test" | "rust" => Some("cargo"),
        "go" | "go test" | "go-test" | "go-json" | "go test -json" => Some("go"),
        "junit" | "junit-xml" | "xml" => Some("junit"),
        _ => None,
    }
}

/// Resolve repo-local `.venv/bin/pytest` or `venv/bin/pytest` when present as a regular
/// untracked file inside `root`, else fall back to `"pytest"`.
pub fn resolve_pytest_binary(root: Option<&Path>) -> String {
    let Some(root) = root else {
        return "pytest".to_string();
    };
    let in_git_repo = root.join(".git").exists();
    let env_map = current_env_map();
    for venv_dir in [".venv", "venv"] {
        let dir_path = root.join(venv_dir);
        let bin_dir = dir_path.join("bin");
        let candidate = bin_dir.join("pytest");
        let Ok(dst) = fs::symlink_metadata(&dir_path) else {
            continue;
        };
        if dst.file_type().is_symlink() || !dst.file_type().is_dir() {
            continue;
        }
        let Ok(bst) = fs::symlink_metadata(&bin_dir) else {
            continue;
        };
        if bst.file_type().is_symlink() || !bst.file_type().is_dir() {
            continue;
        }
        let Ok(fst) = fs::symlink_metadata(&candidate) else {
            continue;
        };
        if !fst.file_type().is_file() || fst.file_type().is_symlink() {
            continue;
        }
        if in_git_repo {
            let rel = format!("{venv_dir}/bin/pytest");
            let args = vec![
                "ls-files".to_string(),
                "--error-unmatch".to_string(),
                "--".to_string(),
                rel,
            ];
            let res = run_direct_command("git", &args, root, &env_map, 5_000);
            if res.exit_code() != Some(1) {
                continue;
            }
        }
        return candidate.to_string_lossy().into_owned();
    }
    "pytest".to_string()
}

pub fn build_runner_env(
    kind: &str,
    root: Option<&Path>,
    base_env: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut env = base_env.clone();
    if normalize_runner_kind(Some(kind)) == Some("pytest") {
        env.insert("PYTHONDONTWRITEBYTECODE".to_string(), "1".to_string());
        if let Some(root_path) = root {
            let src_dir = root_path.join("src");
            if let Ok(st) = fs::symlink_metadata(&src_dir) {
                if st.file_type().is_dir() && !st.file_type().is_symlink() {
                    let delim = if cfg!(windows) { ';' } else { ':' };
                    let cur = env
                        .get("PYTHONPATH")
                        .map(|s| s.trim().to_string())
                        .unwrap_or_default();
                    let parts: Vec<&str> = if cur.is_empty() {
                        Vec::new()
                    } else {
                        cur.split(delim).filter(|p| !p.is_empty()).collect()
                    };
                    let src_str = src_dir.to_string_lossy();
                    if !parts.contains(&"src") && !parts.contains(&src_str.as_ref()) {
                        let next = if cur.is_empty() {
                            "src".to_string()
                        } else {
                            format!("src{delim}{cur}")
                        };
                        env.insert("PYTHONPATH".to_string(), next);
                    }
                }
            }
        }
    }
    env
}

pub fn build_runner_invocation(
    kind: &str,
    root: Option<&Path>,
    files: &[String],
    junit_path: Option<&str>,
    pytest_bin: Option<&str>,
) -> RunnerInvocation {
    let norm = normalize_runner_kind(Some(kind)).unwrap_or("node:test");
    let list: Vec<&str> = files
        .iter()
        .map(String::as_str)
        .filter(|s| !s.trim().is_empty())
        .collect();
    let safe_operands: Vec<String> = list
        .iter()
        .map(|f| {
            if f.starts_with('-') {
                format!("./{f}")
            } else {
                (*f).to_string()
            }
        })
        .collect();

    match norm {
        "pytest" => {
            let bin = pytest_bin
                .map(String::from)
                .unwrap_or_else(|| resolve_pytest_binary(root));
            let mut args = vec!["-v".to_string()];
            if let Some(jp) = junit_path {
                args.push(format!("--junitxml={jp}"));
            }
            if !safe_operands.is_empty() {
                args.push("--".to_string());
                args.extend(safe_operands);
            }
            RunnerInvocation {
                kind: "pytest".to_string(),
                bin,
                args,
                report_format: if junit_path.is_some() {
                    "junit".to_string()
                } else {
                    "pytest".to_string()
                },
                junit_path: junit_path.map(String::from),
            }
        }
        "vitest" => {
            let mut args = vec![
                "--no-install".to_string(),
                "vitest".to_string(),
                "run".to_string(),
            ];
            if let Some(jp) = junit_path {
                args.push("--reporter=junit".to_string());
                args.push(format!("--outputFile={jp}"));
            } else {
                args.push("--reporter=verbose".to_string());
            }
            if !safe_operands.is_empty() {
                args.push("--".to_string());
                args.extend(safe_operands);
            }
            RunnerInvocation {
                kind: "vitest".to_string(),
                bin: "npx".to_string(),
                args,
                report_format: if junit_path.is_some() {
                    "junit".to_string()
                } else {
                    "vitest".to_string()
                },
                junit_path: junit_path.map(String::from),
            }
        }
        "jest" => {
            let mut args = vec![
                "--no-install".to_string(),
                "jest".to_string(),
                "--verbose".to_string(),
            ];
            if !safe_operands.is_empty() {
                args.push("--".to_string());
                args.extend(safe_operands);
            }
            RunnerInvocation {
                kind: "jest".to_string(),
                bin: "npx".to_string(),
                args,
                report_format: "jest".to_string(),
                junit_path: None,
            }
        }
        "go" => {
            let pkgs: Vec<String> = if list.is_empty() {
                vec!["./...".to_string()]
            } else {
                let mut set = BTreeSet::new();
                for f in &list {
                    let dir = Path::new(f).parent().and_then(|p| p.to_str()).unwrap_or("");
                    if dir.is_empty() || dir == "." {
                        set.insert("./.".to_string());
                    } else {
                        set.insert(format!("./{dir}"));
                    }
                }
                set.into_iter().collect()
            };
            let mut args = vec!["test".to_string(), "-json".to_string()];
            args.extend(pkgs);
            RunnerInvocation {
                kind: "go".to_string(),
                bin: "go".to_string(),
                args,
                report_format: "go-json".to_string(),
                junit_path: None,
            }
        }
        "cargo" => {
            static RS_INT_RE: OnceLock<Regex> = OnceLock::new();
            let rs_re =
                RS_INT_RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)tests/[^/]+\.rs$").expect("re"));
            let mut args = vec!["test".to_string()];
            let targets: Vec<String> = list
                .iter()
                .filter(|f| rs_re.is_match(f))
                .filter_map(|f| Path::new(f).file_stem().and_then(|s| s.to_str()))
                .map(String::from)
                .collect();
            for t in targets {
                args.push("--test".to_string());
                args.push(t);
            }
            RunnerInvocation {
                kind: "cargo".to_string(),
                bin: "cargo".to_string(),
                args,
                report_format: "cargo".to_string(),
                junit_path: None,
            }
        }
        _ => {
            if safe_operands.len() == 1 {
                let single_target = match root {
                    Some(r) => r.join(list[0]).to_string_lossy().into_owned(),
                    None => safe_operands[0].clone(),
                };
                RunnerInvocation {
                    kind: "node:test".to_string(),
                    bin: "node".to_string(),
                    args: vec![
                        "--test-reporter=tap".to_string(),
                        "--".to_string(),
                        single_target,
                    ],
                    report_format: "tap".to_string(),
                    junit_path: None,
                }
            } else {
                let mut args = vec!["--test".to_string(), "--test-reporter=tap".to_string()];
                if !safe_operands.is_empty() {
                    args.push("--".to_string());
                    args.extend(safe_operands);
                }
                RunnerInvocation {
                    kind: "node:test".to_string(),
                    bin: "node".to_string(),
                    args,
                    report_format: "tap".to_string(),
                    junit_path: None,
                }
            }
        }
    }
}

pub fn parse_junit_xml(xml_text: &str) -> ParsedReport {
    let src = xml_text.trim();
    if src.is_empty() || !src.starts_with('<') {
        return ParsedReport::bad("junit", "malformed_xml");
    }
    if src.contains("<!DOCTYPE") || src.contains("<!ENTITY") {
        return ParsedReport::bad("junit", "unsafe_xml_doctype");
    }
    let opts = roxmltree::ParsingOptions {
        allow_dtd: false,
        ..Default::default()
    };
    let doc = match roxmltree::Document::parse_with_options(src, opts) {
        Ok(d) => d,
        Err(_) => return ParsedReport::bad("junit", "malformed_xml"),
    };

    let root = doc.root_element();
    let root_tag = root.tag_name().name().to_ascii_lowercase();
    if root_tag != "testsuites" && root_tag != "testsuite" {
        return ParsedReport::bad("junit", "missing_junit_root");
    }

    let mut cases = Vec::new();
    let mut suite_stack: Vec<String> = Vec::new();
    visit_junit_node(root, &mut suite_stack, &mut cases);

    let passed = cases.iter().filter(|c| c.status == "pass").count();
    let failed = cases
        .iter()
        .filter(|c| c.status == "fail" || c.status == "error")
        .count();
    let skipped = cases.iter().filter(|c| c.status == "skip").count();
    ParsedReport {
        ok: true,
        complete: true,
        format: "junit".to_string(),
        counts: Some(TestCounts {
            total: cases.len(),
            passed,
            failed,
            skipped,
            format: "junit".to_string(),
        }),
        cases,
        reason: None,
    }
}

fn visit_junit_node(
    node: roxmltree::Node<'_, '_>,
    suite_stack: &mut Vec<String>,
    cases: &mut Vec<TestCaseRecord>,
) -> (usize, usize) {
    let tag = node.tag_name().name().to_ascii_lowercase();
    let mut seen_errors = 0usize;
    let mut seen_failures = 0usize;
    if tag == "testsuite" || tag == "testsuites" {
        let name = node.attribute("name").map(str::trim).unwrap_or("");
        let pushed = tag == "testsuite" && !name.is_empty();
        if pushed {
            suite_stack.push(name.to_string());
        }
        let suite_prefix = suite_stack.join("::");
        for child in node.children().filter(|n| n.is_element()) {
            let ctag = child.tag_name().name().to_ascii_lowercase();
            if ctag == "testcase" {
                let classname = child.attribute("classname").map(str::trim).unwrap_or("");
                let raw_name = child.attribute("name").map(str::trim).unwrap_or("");
                let name = if raw_name.is_empty() {
                    format!("testcase_{}", cases.len() + 1)
                } else {
                    raw_name.to_string()
                };
                let duration_ms = child
                    .attribute("time")
                    .and_then(|t| t.trim().parse::<f64>().ok())
                    .filter(|t| t.is_finite() && *t >= 0.0)
                    .map(|t| (t * 1000.0).round() as i64);
                let mut status = "pass";
                for sub in child.children().filter(|n| n.is_element()) {
                    match sub.tag_name().name().to_ascii_lowercase().as_str() {
                        "error" => status = "error",
                        "failure" if status != "error" => status = "fail",
                        "skipped" if status == "pass" => status = "skip",
                        _ => {}
                    }
                }
                let prefix = if !classname.is_empty() {
                    classname
                } else {
                    suite_prefix.as_str()
                };
                let id = if prefix.is_empty() {
                    name
                } else {
                    format!("{prefix}::{name}")
                };
                if status == "error" {
                    seen_errors += 1;
                } else if status == "fail" {
                    seen_failures += 1;
                }
                cases.push(TestCaseRecord {
                    id,
                    status: status.to_string(),
                    duration_ms,
                });
            } else if ctag == "error" || ctag == "failure" {
                let status = if ctag == "error" { "error" } else { "fail" };
                let label = if suite_prefix.is_empty() {
                    tag.as_str()
                } else {
                    suite_prefix.as_str()
                };
                cases.push(TestCaseRecord {
                    id: format!("{label}::<suite-{ctag}>"),
                    status: status.to_string(),
                    duration_ms: None,
                });
                if status == "error" {
                    seen_errors += 1;
                } else {
                    seen_failures += 1;
                }
            } else if ctag == "testsuite" || ctag == "testsuites" {
                let (ce, cf) = visit_junit_node(child, suite_stack, cases);
                seen_errors += ce;
                seen_failures += cf;
            }
        }
        let attr_errors = node
            .attribute("errors")
            .and_then(|s| s.trim().parse::<usize>().ok())
            .unwrap_or(0);
        let attr_failures = node
            .attribute("failures")
            .and_then(|s| s.trim().parse::<usize>().ok())
            .unwrap_or(0);
        if attr_errors > seen_errors {
            let label = if suite_prefix.is_empty() {
                tag.as_str()
            } else {
                suite_prefix.as_str()
            };
            cases.push(TestCaseRecord {
                id: format!("{label}::<suite-error-count>"),
                status: "error".to_string(),
                duration_ms: None,
            });
            seen_errors = attr_errors;
        }
        if attr_failures > seen_failures {
            let label = if suite_prefix.is_empty() {
                tag.as_str()
            } else {
                suite_prefix.as_str()
            };
            cases.push(TestCaseRecord {
                id: format!("{label}::<suite-failure-count>"),
                status: "fail".to_string(),
                duration_ms: None,
            });
            seen_failures = attr_failures;
        }
        if pushed {
            suite_stack.pop();
        }
    }
    (seen_errors, seen_failures)
}

pub fn parse_tap_report(raw_text: &str) -> ParsedReport {
    static TAP_VER_RE: OnceLock<Regex> = OnceLock::new();
    static BAIL_RE: OnceLock<Regex> = OnceLock::new();
    static PLAN_RE: OnceLock<Regex> = OnceLock::new();
    static SUB_RE: OnceLock<Regex> = OnceLock::new();
    static TEST_RE: OnceLock<Regex> = OnceLock::new();
    static DIR_RE: OnceLock<Regex> = OnceLock::new();
    static DUR_RE: OnceLock<Regex> = OnceLock::new();
    static TYPE_SUITE_RE: OnceLock<Regex> = OnceLock::new();
    static SUM_RE: OnceLock<Regex> = OnceLock::new();
    static SUM_DUR_RE: OnceLock<Regex> = OnceLock::new();
    static INDENT_PLAN_RE: OnceLock<Regex> = OnceLock::new();

    let clean = strip_ansi(raw_text);
    if clean.trim().is_empty() {
        return ParsedReport::bad("tap", "empty_tap");
    }
    let tap_ver_re = TAP_VER_RE.get_or_init(|| Regex::new(r"^TAP version 13\s*$").expect("re"));
    let bail_re = BAIL_RE.get_or_init(|| Regex::new(r"(?i)^\s*Bail out!").expect("re"));
    let plan_re = PLAN_RE.get_or_init(|| Regex::new(r"^1\.\.(\d+)(?:\s+#.*)?$").expect("re"));
    let sub_re = SUB_RE.get_or_init(|| Regex::new(r"^(\s*)# Subtest:\s*(.+?)\s*$").expect("re"));
    let test_re = TEST_RE.get_or_init(|| {
        Regex::new(r"^(\s*)(not )?ok(?:\s+(\d+))?(?:\s+-\s+|\s+)?(.*)$").expect("re")
    });
    let dir_re =
        DIR_RE.get_or_init(|| Regex::new(r"(?i)^(.*?)\s+#\s*(SKIP|TODO)\b.*$").expect("re"));
    let dur_re = DUR_RE
        .get_or_init(|| Regex::new(r"^\s*duration_ms:\s*([0-9]+(?:\.[0-9]+)?)\s*$").expect("re"));
    let type_suite_re =
        TYPE_SUITE_RE.get_or_init(|| Regex::new(r#"^\s*type:\s*['"]?suite['"]?\s*$"#).expect("re"));
    let sum_re = SUM_RE.get_or_init(|| {
        Regex::new(r"^# (tests|suites|pass|fail|cancelled|skipped|todo) (\d+)\s*$").expect("re")
    });
    let sum_dur_re =
        SUM_DUR_RE.get_or_init(|| Regex::new(r"^# duration_ms \d+(?:\.\d+)?\s*$").expect("re"));
    let indent_plan_re = INDENT_PLAN_RE.get_or_init(|| Regex::new(r"^\s*1\.\.\d+").expect("re"));

    let keys = [
        "tests",
        "suites",
        "pass",
        "fail",
        "cancelled",
        "skipped",
        "todo",
    ];
    let lines: Vec<&str> = clean.lines().collect();
    let mut tap = false;
    let mut plan_count: Option<usize> = None;
    let mut summary: HashMap<&str, usize> = HashMap::new();
    let mut complete_summary: Option<HashMap<String, usize>> = None;
    let mut bailout = false;

    struct TapEvent {
        indent: usize,
        name: String,
        ancestors: Vec<String>,
        status: &'static str,
        duration_ms: Option<i64>,
        is_suite: bool,
    }
    let mut events: Vec<TapEvent> = Vec::new();
    let mut subtest_stack: Vec<(usize, String)> = Vec::new();

    let mut idx = 0usize;
    while idx < lines.len() {
        let line = lines[idx];
        if tap_ver_re.is_match(line) {
            tap = true;
            plan_count = None;
            summary.clear();
            complete_summary = None;
            idx += 1;
            continue;
        }
        if bail_re.is_match(line) {
            bailout = true;
            break;
        }
        if let Some(cap) = plan_re.captures(line) {
            plan_count = cap[1].parse().ok();
            summary.clear();
            complete_summary = None;
            idx += 1;
            continue;
        }
        if let Some(cap) = sub_re.captures(line) {
            let indent = cap[1].len();
            while subtest_stack.last().is_some_and(|(i, _)| *i >= indent) {
                subtest_stack.pop();
            }
            subtest_stack.push((indent, cap[2].to_string()));
            idx += 1;
            continue;
        }
        if let Some(cap) = test_re.captures(line) {
            let indent = cap[1].len();
            let rest = cap.get(4).map(|m| m.as_str().trim()).unwrap_or("");
            let dir_m = dir_re.captures(rest);
            let raw_name = dir_m.as_ref().map(|c| c[1].trim()).unwrap_or(rest);
            let name = if raw_name.is_empty() {
                let fallback = cap
                    .get(3)
                    .map(|m| m.as_str().to_string())
                    .unwrap_or_else(|| (events.len() + 1).to_string());
                format!("test_{fallback}")
            } else {
                raw_name.to_string()
            };
            let status = if dir_m.is_some() {
                "skip"
            } else if cap.get(2).is_some() {
                "fail"
            } else {
                "pass"
            };
            let mut duration_ms = None;
            let mut is_suite = false;
            if lines.get(idx + 1).is_some_and(|l| l.trim() == "---") {
                idx += 2;
                while idx < lines.len() && lines[idx].trim() != "..." {
                    if let Some(dm) = dur_re.captures(lines[idx]) {
                        duration_ms = dm[1].parse::<f64>().ok().map(|v| v.round() as i64);
                    }
                    if type_suite_re.is_match(lines[idx]) {
                        is_suite = true;
                    }
                    idx += 1;
                }
            }
            while subtest_stack.last().is_some_and(|(i, _)| *i >= indent) {
                subtest_stack.pop();
            }
            let ancestors = subtest_stack.iter().map(|(_, n)| n.clone()).collect();
            events.push(TapEvent {
                indent,
                name,
                ancestors,
                status,
                duration_ms,
                is_suite,
            });
            if indent == 0 {
                summary.clear();
                complete_summary = None;
            }
            idx += 1;
            continue;
        }
        if let Some(cap) = sum_re.captures(line) {
            if let Ok(val) = cap[2].parse::<usize>() {
                let key = cap[1].to_string();
                if key == "tests" {
                    summary.clear();
                    complete_summary = None;
                }
                let expected = keys.get(summary.len()).copied();
                if expected != Some(key.as_str()) {
                    summary.clear();
                    complete_summary = None;
                } else {
                    let static_key = expected.expect("matched");
                    summary.insert(static_key, val);
                    if tap && plan_count.is_some() && summary.len() == keys.len() {
                        complete_summary = Some(
                            summary
                                .iter()
                                .map(|(k, v)| ((*k).to_string(), *v))
                                .collect(),
                        );
                    }
                }
            }
            idx += 1;
            continue;
        }
        if !sum_dur_re.is_match(line) && !indent_plan_re.is_match(line) && !line.trim().is_empty() {
            summary.clear();
            complete_summary = None;
        }
        idx += 1;
    }

    if bailout {
        return ParsedReport::bad("tap", "tap_bailout");
    }

    let mut leaf_cases: Vec<TestCaseRecord> = Vec::new();
    for k in 0..events.len() {
        let ev = &events[k];
        let has_children = k > 0 && events[k - 1].indent > ev.indent;
        let id = if ev.ancestors.is_empty() {
            ev.name.clone()
        } else {
            format!("{} > {}", ev.ancestors.join(" > "), ev.name)
        };
        if ev.is_suite || has_children {
            if ev.status == "fail" {
                let mut child_failed = false;
                let mut p = k;
                while p > 0 {
                    p -= 1;
                    if events[p].indent <= ev.indent {
                        break;
                    }
                    if events[p].status == "fail" {
                        child_failed = true;
                        break;
                    }
                }
                if !child_failed {
                    leaf_cases.push(TestCaseRecord {
                        id: format!("{id}::<suite-hook>"),
                        status: "fail".to_string(),
                        duration_ms: ev.duration_ms,
                    });
                }
            }
            continue;
        }
        leaf_cases.push(TestCaseRecord {
            id,
            status: ev.status.to_string(),
            duration_ms: ev.duration_ms,
        });
    }

    let top_count = events.iter().filter(|e| e.indent == 0).count();
    let complete = tap
        && plan_count.is_some()
        && (complete_summary.is_some() || plan_count.is_some_and(|p| p > 0 && top_count == p));
    if !complete || (top_count > 0 && plan_count != Some(top_count)) {
        return ParsedReport::bad("tap", "incomplete_tap");
    }

    let counts = if let Some(cs) = complete_summary {
        TestCounts {
            total: *cs.get("tests").unwrap_or(&0),
            passed: *cs.get("pass").unwrap_or(&0),
            failed: *cs.get("fail").unwrap_or(&0) + *cs.get("cancelled").unwrap_or(&0),
            skipped: *cs.get("skipped").unwrap_or(&0) + *cs.get("todo").unwrap_or(&0),
            format: "tap".to_string(),
        }
    } else {
        TestCounts {
            total: leaf_cases.len(),
            passed: leaf_cases.iter().filter(|c| c.status == "pass").count(),
            failed: leaf_cases.iter().filter(|c| c.status == "fail").count(),
            skipped: leaf_cases.iter().filter(|c| c.status == "skip").count(),
            format: "tap".to_string(),
        }
    };
    let parsed_fail_count = leaf_cases
        .iter()
        .filter(|c| c.status == "fail" || c.status == "error")
        .count();
    if counts.failed > parsed_fail_count {
        leaf_cases.push(TestCaseRecord {
            id: "<tap-summary-failure>".to_string(),
            status: "fail".to_string(),
            duration_ms: None,
        });
    }
    ParsedReport {
        ok: true,
        complete: true,
        format: "tap".to_string(),
        cases: leaf_cases,
        counts: Some(counts),
        reason: None,
    }
}

pub fn parse_go_json_report(raw_text: &str) -> ParsedReport {
    let clean = strip_ansi(raw_text);
    let lines: Vec<&str> = clean
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if lines.is_empty() {
        return ParsedReport::bad("go-json", "empty_go_json");
    }

    let mut running: HashSet<String> = HashSet::new();
    let mut finished: BTreeMap<String, TestCaseRecord> = BTreeMap::new();
    let mut pkg_events: BTreeMap<String, (String, Option<i64>)> = BTreeMap::new();
    let mut pkg_has_failed_test: HashSet<String> = HashSet::new();
    let mut started_packages: HashSet<String> = HashSet::new();
    let mut finished_packages: HashSet<String> = HashSet::new();

    for line in lines {
        if !line.starts_with('{') {
            return ParsedReport::bad("go-json", "malformed_go_json");
        }
        let Ok(ev) = serde_json::from_str::<Value>(line) else {
            return ParsedReport::bad("go-json", "malformed_go_json");
        };
        let Some(obj) = ev.as_object() else {
            return ParsedReport::bad("go-json", "malformed_go_json");
        };
        let Some(action) = obj.get("Action").and_then(Value::as_str) else {
            return ParsedReport::bad("go-json", "malformed_go_json");
        };
        let pkg = obj
            .get("Package")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let test_name = obj
            .get("Test")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty());
        let duration_ms = obj
            .get("Elapsed")
            .and_then(Value::as_f64)
            .filter(|e| e.is_finite())
            .map(|e| (e * 1000.0).round() as i64);
        if !pkg.is_empty() {
            started_packages.insert(pkg.clone());
        }
        if let Some(tn) = test_name {
            let id = if pkg.is_empty() {
                tn.to_string()
            } else {
                format!("{pkg}::{tn}")
            };
            if action == "run" {
                running.insert(id);
            } else if matches!(action, "pass" | "fail" | "skip") {
                running.remove(&id);
                finished.insert(
                    id.clone(),
                    TestCaseRecord {
                        id,
                        status: action.to_string(),
                        duration_ms,
                    },
                );
                if action == "fail" {
                    pkg_has_failed_test.insert(pkg);
                }
            }
        } else if matches!(action, "pass" | "fail" | "skip" | "build-fail") {
            pkg_events.insert(pkg.clone(), (action.to_string(), duration_ms));
            if !pkg.is_empty() {
                finished_packages.insert(pkg);
            }
        }
    }

    if !running.is_empty() {
        return ParsedReport::bad("go-json", "incomplete_go_test_run");
    }
    for pkg in &started_packages {
        if !finished_packages.contains(pkg) {
            return ParsedReport::bad("go-json", "incomplete_go_package_run");
        }
    }
    let mut cases: Vec<TestCaseRecord> = finished.into_values().collect();
    for (pkg, (action, duration_ms)) in pkg_events {
        let label = if pkg.is_empty() {
            "package"
        } else {
            pkg.as_str()
        };
        if action == "build-fail" {
            cases.push(TestCaseRecord {
                id: format!("{label}::<build>"),
                status: "error".to_string(),
                duration_ms,
            });
        } else if action == "fail" && !pkg_has_failed_test.contains(&pkg) {
            cases.push(TestCaseRecord {
                id: format!("{label}::<package>"),
                status: "fail".to_string(),
                duration_ms,
            });
        }
    }

    let passed = cases.iter().filter(|c| c.status == "pass").count();
    let failed = cases
        .iter()
        .filter(|c| c.status == "fail" || c.status == "error")
        .count();
    let skipped = cases.iter().filter(|c| c.status == "skip").count();
    ParsedReport {
        ok: true,
        complete: true,
        format: "go-json".to_string(),
        counts: Some(TestCounts {
            total: cases.len(),
            passed,
            failed,
            skipped,
            format: "go-json".to_string(),
        }),
        cases,
        reason: None,
    }
}

pub fn parse_cargo_report(raw_text: &str, require_running_header: bool) -> ParsedReport {
    static RUN_RE: OnceLock<Regex> = OnceLock::new();
    static RES_RE: OnceLock<Regex> = OnceLock::new();
    static CASE_RE: OnceLock<Regex> = OnceLock::new();
    let clean = strip_ansi(raw_text);
    let run_re =
        RUN_RE.get_or_init(|| Regex::new(r"(?m)^running\s+(\d+)\s+tests?\s*$").expect("re"));
    let res_re = RES_RE.get_or_init(|| {
        Regex::new(r"(?m)^test result:\s+(ok|FAILED)\.\s+(\d+)\s+passed;\s+(\d+)\s+failed;\s+(\d+)\s+ignored;\s+(\d+)\s+measured;\s+(\d+)\s+filtered out").expect("re")
    });
    let case_re = CASE_RE.get_or_init(|| {
        Regex::new(r"(?m)^test\s+(.+?)\s+\.\.\.\s+(ok|FAILED|ignored)(?:,|\s|$)").expect("re")
    });

    let running_count = run_re.find_iter(&clean).count();
    let results: Vec<_> = res_re.captures_iter(&clean).collect();
    if results.is_empty() || (require_running_header && running_count != results.len()) {
        return ParsedReport::bad("cargo", "missing_cargo_summary");
    }
    if running_count > results.len() {
        return ParsedReport::bad("cargo", "incomplete_cargo_run");
    }
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut skipped = 0usize;
    for cap in &results {
        passed += cap[2].parse::<usize>().unwrap_or(0);
        failed += cap[3].parse::<usize>().unwrap_or(0);
        skipped += cap[4].parse::<usize>().unwrap_or(0);
    }
    let cases: Vec<TestCaseRecord> = case_re
        .captures_iter(&clean)
        .map(|cap| TestCaseRecord {
            id: cap[1].trim().to_string(),
            status: match &cap[2] {
                "ok" => "pass",
                "FAILED" => "fail",
                _ => "skip",
            }
            .to_string(),
            duration_ms: None,
        })
        .collect();
    ParsedReport {
        ok: true,
        complete: true,
        format: "cargo".to_string(),
        counts: Some(TestCounts {
            total: passed + failed + skipped,
            passed,
            failed,
            skipped,
            format: "cargo".to_string(),
        }),
        cases,
        reason: None,
    }
}

fn read_label_count(body: &str, label: &str) -> usize {
    let Ok(re) = Regex::new(&format!(r"(?i)\b(\d+)\s+{label}\b")) else {
        return 0;
    };
    re.captures(body)
        .and_then(|c| c[1].parse::<usize>().ok())
        .unwrap_or(0)
}

fn parse_vitest_summary(raw_text: &str, explicit: bool) -> Option<TestCounts> {
    static HDR_RE: OnceLock<Regex> = OnceLock::new();
    static LINE_RE: OnceLock<Regex> = OnceLock::new();
    static KW_RE: OnceLock<Regex> = OnceLock::new();
    let clean = strip_ansi(raw_text);
    if !explicit
        && !HDR_RE
            .get_or_init(|| Regex::new(r"(?m)^\s*(?:Test Files|Duration)\s+").expect("re"))
            .is_match(&clean)
    {
        return None;
    }
    let line_re =
        LINE_RE.get_or_init(|| Regex::new(r"(?m)^\s*Tests\s+(.+?)\s*\((\d+)\)\s*$").expect("re"));
    let last = line_re.captures_iter(&clean).last()?;
    let body = &last[1];
    let reported_total: usize = last[2].parse().ok()?;
    if !KW_RE
        .get_or_init(|| Regex::new(r"(?i)\b(?:passed|failed|skipped|todo)\b").expect("re"))
        .is_match(body)
    {
        return None;
    }
    let passed = read_label_count(body, "passed");
    let failed = read_label_count(body, "failed");
    let skipped = read_label_count(body, "skipped") + read_label_count(body, "todo");
    Some(TestCounts {
        total: reported_total.max(passed + failed + skipped),
        passed,
        failed,
        skipped,
        format: "vitest".to_string(),
    })
}

fn parse_jest_summary(raw_text: &str, explicit: bool) -> Option<TestCounts> {
    static HDR_RE: OnceLock<Regex> = OnceLock::new();
    static LINE_RE: OnceLock<Regex> = OnceLock::new();
    let clean = strip_ansi(raw_text);
    if !explicit
        && !HDR_RE
            .get_or_init(|| Regex::new(r"(?m)^\s*Test Suites:\s+").expect("re"))
            .is_match(&clean)
    {
        return None;
    }
    let line_re = LINE_RE
        .get_or_init(|| Regex::new(r"(?m)^\s*Tests:\s+(.+?),\s*(\d+)\s+total\s*$").expect("re"));
    let last = line_re.captures_iter(&clean).last()?;
    let body = &last[1];
    let reported_total: usize = last[2].parse().ok()?;
    let passed = read_label_count(body, "passed");
    let failed = read_label_count(body, "failed");
    let skipped = read_label_count(body, "skipped")
        + read_label_count(body, "todo")
        + read_label_count(body, "pending");
    Some(TestCounts {
        total: reported_total.max(passed + failed + skipped),
        passed,
        failed,
        skipped,
        format: "jest".to_string(),
    })
}

fn parse_pytest_summary(raw_text: &str, explicit: bool) -> Option<TestCounts> {
    static EXPL_RE: OnceLock<Regex> = OnceLock::new();
    static IMPL_RE: OnceLock<Regex> = OnceLock::new();
    let clean = strip_ansi(raw_text);
    let re = if explicit {
        EXPL_RE.get_or_init(|| {
            Regex::new(r"(?im)(?:^|={2,}\s*)((?:\d+\s+(?:passed|failed|errors?|skipped|xfailed|xpassed|deselected|warnings?)(?:,\s*)?)+|no tests ran)\s+in\s+[0-9.]+s(?:\s*\([^)\r\n]+\))?(?:\s*={2,}|\s*$)").expect("re")
        })
    } else {
        IMPL_RE.get_or_init(|| {
            Regex::new(r"(?im)^={2,}\s*((?:\d+\s+(?:passed|failed|errors?|skipped|xfailed|xpassed|deselected|warnings?)(?:,\s*)?)+|no tests ran)\s+in\s+[0-9.]+s(?:\s*\([^)\r\n]+\))?\s*={2,}\s*$").expect("re")
        })
    };
    let last = re.captures_iter(&clean).last()?;
    let body = last[1].to_ascii_lowercase();
    if body.contains("no tests ran") {
        return Some(TestCounts {
            total: 0,
            passed: 0,
            failed: 0,
            skipped: 0,
            format: "pytest".to_string(),
        });
    }
    let passed = read_label_count(&body, "passed") + read_label_count(&body, "xpassed");
    let failed = read_label_count(&body, "failed") + read_label_count(&body, "errors?");
    let skipped = read_label_count(&body, "skipped") + read_label_count(&body, "xfailed");
    Some(TestCounts {
        total: passed + failed + skipped,
        passed,
        failed,
        skipped,
        format: "pytest".to_string(),
    })
}

pub fn parse_pytest_verbose_report(raw_text: &str) -> ParsedReport {
    static CASE_RE: OnceLock<Regex> = OnceLock::new();
    let clean = strip_ansi(raw_text);
    let Some(counts) = parse_pytest_summary(&clean, true) else {
        return ParsedReport::bad("pytest", "missing_pytest_summary");
    };
    let case_re = CASE_RE.get_or_init(|| {
        Regex::new(r"(?m)^(\S+::[^\r\n]+?)\s+(PASSED|FAILED|SKIPPED|ERROR|XFAIL|XPASS)(?:\s+\[\s*\d+%\s*\])?\s*$").expect("re")
    });
    let cases: Vec<TestCaseRecord> = case_re
        .captures_iter(&clean)
        .map(|cap| TestCaseRecord {
            id: cap[1].trim().to_string(),
            status: match &cap[2] {
                "PASSED" | "XPASS" => "pass",
                "FAILED" => "fail",
                "ERROR" => "error",
                _ => "skip",
            }
            .to_string(),
            duration_ms: None,
        })
        .collect();
    if counts.total > 0 && cases.is_empty() {
        return ParsedReport {
            ok: false,
            complete: false,
            format: "pytest".to_string(),
            cases: Vec::new(),
            counts: Some(counts),
            reason: Some("missing_pytest_verbose_cases".to_string()),
        };
    }
    ParsedReport {
        ok: true,
        complete: true,
        format: "pytest".to_string(),
        cases,
        counts: Some(counts),
        reason: None,
    }
}

pub fn parse_vitest_verbose_report(raw_text: &str) -> ParsedReport {
    static CASE_RE: OnceLock<Regex> = OnceLock::new();
    static SUITE_COUNT_RE: OnceLock<Regex> = OnceLock::new();
    let clean = strip_ansi(raw_text);
    let Some(counts) = parse_vitest_summary(&clean, true) else {
        return ParsedReport::bad("vitest", "missing_vitest_summary");
    };
    let case_re = CASE_RE.get_or_init(|| {
        Regex::new(r"(?m)^\s*([✓✔×✕↓])\s+(.+?)(?:\s+(\d+)\s*ms)?\s*$").expect("re")
    });
    let suite_count_re =
        SUITE_COUNT_RE.get_or_init(|| Regex::new(r"(?i)\(\d+\s+tests?\b").expect("re"));
    let cases: Vec<TestCaseRecord> = case_re
        .captures_iter(&clean)
        .filter(|cap| !suite_count_re.is_match(&cap[2]))
        .map(|cap| TestCaseRecord {
            id: cap[2].trim().to_string(),
            status: match &cap[1] {
                "✓" | "✔" => "pass",
                "↓" => "skip",
                _ => "fail",
            }
            .to_string(),
            duration_ms: cap.get(3).and_then(|m| m.as_str().parse::<i64>().ok()),
        })
        .collect();
    if counts.total > 0 && cases.is_empty() {
        return ParsedReport {
            ok: false,
            complete: false,
            format: "vitest".to_string(),
            cases: Vec::new(),
            counts: Some(counts),
            reason: Some("missing_vitest_verbose_cases".to_string()),
        };
    }
    ParsedReport {
        ok: true,
        complete: true,
        format: "vitest".to_string(),
        cases,
        counts: Some(counts),
        reason: None,
    }
}

pub fn detect_test_runner(
    root: Option<&Path>,
    files: Option<&[String]>,
) -> Option<DetectedTestRunner> {
    static VITEST_CFG_RE: OnceLock<Regex> = OnceLock::new();
    static PY_TEST_RE: OnceLock<Regex> = OnceLock::new();
    static JS_TEST_RE: OnceLock<Regex> = OnceLock::new();
    static VITEST_WORD_RE: OnceLock<Regex> = OnceLock::new();
    static NODE_TEST_RE: OnceLock<Regex> = OnceLock::new();
    static PYTEST_WORD_RE: OnceLock<Regex> = OnceLock::new();

    let vitest_cfg_re = VITEST_CFG_RE
        .get_or_init(|| Regex::new(r"(?i)^vitest\.config\.(?:[cm]?[jt]s)$").expect("re"));
    let py_test_re = PY_TEST_RE
        .get_or_init(|| Regex::new(r"(?i)(?:^|/)(?:test_[^/]+\.py|[^/]+_test\.py)$").expect("re"));
    let js_test_re = JS_TEST_RE.get_or_init(|| Regex::new(r"(?i)\.test\.[cm]?js$").expect("re"));

    let has_file = |name: &str| -> bool {
        if let Some(list) = files {
            list.iter().any(|f| f == name)
        } else {
            root.is_some_and(|r| r.join(name).exists())
        }
    };
    let any_file = |re: &Regex| -> bool {
        if let Some(list) = files {
            list.iter().any(|f| re.is_match(f))
        } else if let Some(r) = root {
            fs::read_dir(r)
                .ok()
                .map(|rd| {
                    rd.flatten()
                        .any(|e| re.is_match(&e.file_name().to_string_lossy()))
                })
                .unwrap_or(false)
        } else {
            false
        }
    };

    let pkg: Option<Value> = root.and_then(|r| {
        let p = r.join("package.json");
        if !p.exists() {
            return None;
        }
        let raw = read_bounded_utf8(&p, 262_144, true).ok()?;
        serde_json::from_str(&raw).ok()
    });
    let pyproject_text: Option<String> = root.and_then(|r| {
        let p = r.join("pyproject.toml");
        if !p.exists() {
            return None;
        }
        read_bounded_utf8(&p, 262_144, true).ok()
    });

    let test_script = pkg
        .as_ref()
        .and_then(|v| v.get("scripts"))
        .and_then(|s| s.get("test"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let has_dep = |name: &str| -> bool {
        pkg.as_ref().is_some_and(|v| {
            v.get("dependencies")
                .and_then(Value::as_object)
                .is_some_and(|o| o.contains_key(name))
                || v.get("devDependencies")
                    .and_then(Value::as_object)
                    .is_some_and(|o| o.contains_key(name))
        })
    };

    if VITEST_WORD_RE
        .get_or_init(|| Regex::new(r"(?i)\bvitest\b").expect("re"))
        .is_match(test_script)
        || has_dep("vitest")
        || any_file(vitest_cfg_re)
    {
        return Some(DetectedTestRunner {
            kind: "vitest".to_string(),
            command: "npx vitest run".to_string(),
            report_format: "junit".to_string(),
            detected_by: "vitest".to_string(),
        });
    }
    if NODE_TEST_RE
        .get_or_init(|| Regex::new(r"\bnode\b.*--test\b").expect("re"))
        .is_match(test_script)
    {
        return Some(DetectedTestRunner {
            kind: "node:test".to_string(),
            command: "node --test".to_string(),
            report_format: "tap".to_string(),
            detected_by: "package.json:scripts.test".to_string(),
        });
    }
    if has_file("Cargo.toml") {
        return Some(DetectedTestRunner {
            kind: "cargo".to_string(),
            command: "cargo test".to_string(),
            report_format: "cargo".to_string(),
            detected_by: "Cargo.toml".to_string(),
        });
    }
    if has_file("go.mod") {
        return Some(DetectedTestRunner {
            kind: "go".to_string(),
            command: "go test -json ./...".to_string(),
            report_format: "go-json".to_string(),
            detected_by: "go.mod".to_string(),
        });
    }
    if has_file("pytest.ini")
        || has_file("conftest.py")
        || pyproject_text.as_deref().is_some_and(|t| {
            PYTEST_WORD_RE
                .get_or_init(|| Regex::new(r"(?i)\bpytest\b").expect("re"))
                .is_match(t)
        })
        || any_file(py_test_re)
    {
        return Some(DetectedTestRunner {
            kind: "pytest".to_string(),
            command: "pytest".to_string(),
            report_format: "junit".to_string(),
            detected_by: "pytest".to_string(),
        });
    }
    if pkg.is_some() || has_file("package.json") || any_file(js_test_re) {
        return Some(DetectedTestRunner {
            kind: "node:test".to_string(),
            command: "node --test".to_string(),
            report_format: "tap".to_string(),
            detected_by: "package.json".to_string(),
        });
    }
    None
}

fn parse_node_spec_summary(raw_text: &str) -> Option<TestCounts> {
    static LINE_RE: OnceLock<Regex> = OnceLock::new();
    static DUR_RE: OnceLock<Regex> = OnceLock::new();
    let line_re = LINE_RE.get_or_init(|| {
        Regex::new(r"^\s*ℹ\s+(tests|suites|pass|fail|cancelled|skipped|todo)\s+(\d+)\s*$")
            .expect("re")
    });
    let dur_re =
        DUR_RE.get_or_init(|| Regex::new(r"^\s*ℹ\s+duration_ms\s+[0-9.]+\s*$").expect("re"));
    let keys = [
        "tests",
        "suites",
        "pass",
        "fail",
        "cancelled",
        "skipped",
        "todo",
    ];
    let clean = strip_ansi(raw_text);
    let mut summary: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut complete: Option<BTreeMap<&'static str, usize>> = None;
    for raw_line in clean.lines() {
        let line = raw_line.trim_end_matches('\r');
        if let Some(cap) = line_re.captures(line) {
            if let Ok(val) = cap[2].parse::<usize>() {
                let key = &cap[1];
                if key == "tests" {
                    summary.clear();
                }
                let expected = keys.get(summary.len()).copied();
                if expected == Some(key) {
                    summary.insert(expected.expect("matched"), val);
                    if summary.len() == keys.len() {
                        complete = Some(summary.clone());
                        summary.clear();
                    }
                } else {
                    summary.clear();
                }
            }
        } else if !dur_re.is_match(line) && !line.trim().is_empty() {
            summary.clear();
        }
    }
    let cs = complete?;
    let total = *cs.get("tests").unwrap_or(&0);
    let passed = *cs.get("pass").unwrap_or(&0);
    let failed = *cs.get("fail").unwrap_or(&0) + *cs.get("cancelled").unwrap_or(&0);
    let skipped = *cs.get("skipped").unwrap_or(&0) + *cs.get("todo").unwrap_or(&0);
    Some(TestCounts {
        total,
        passed,
        failed,
        skipped,
        format: "node-spec".to_string(),
    })
}

fn looks_like_junit(raw: &str) -> bool {
    static XML_RE: OnceLock<Regex> = OnceLock::new();
    XML_RE
        .get_or_init(|| Regex::new(r"^\s*<(?:\?xml|testsuites?|testsuite)\b").expect("re"))
        .is_match(raw)
}

pub fn parse_test_summary_output(output: &str, runner_kind: Option<&str>) -> Option<TestCounts> {
    static TAP_RE: OnceLock<Regex> = OnceLock::new();
    static GO_RE: OnceLock<Regex> = OnceLock::new();
    if output.trim().is_empty() {
        return None;
    }
    let kind = normalize_runner_kind(runner_kind);
    if kind == Some("junit") || (kind.is_none() && looks_like_junit(output)) {
        let r = parse_junit_xml(output);
        return if r.ok { r.counts } else { None };
    }
    if kind == Some("node:test") {
        let r = parse_tap_report(output);
        return if r.ok {
            r.counts
        } else {
            parse_node_spec_summary(output)
        };
    }
    if kind == Some("go") {
        let r = parse_go_json_report(output);
        return if r.ok { r.counts } else { None };
    }
    if kind == Some("cargo") {
        let r = parse_cargo_report(output, false);
        return if r.ok { r.counts } else { None };
    }
    if kind == Some("vitest") {
        return if looks_like_junit(output) {
            parse_junit_xml(output).counts
        } else {
            parse_vitest_summary(output, true)
        };
    }
    if kind == Some("jest") {
        return parse_jest_summary(output, true);
    }
    if kind == Some("pytest") {
        return if looks_like_junit(output) {
            parse_junit_xml(output).counts
        } else {
            parse_pytest_summary(output, true)
        };
    }
    if TAP_RE
        .get_or_init(|| Regex::new(r"(?m)^TAP version 13\b").expect("re"))
        .is_match(output)
    {
        let r = parse_tap_report(output);
        return if r.ok { r.counts } else { None };
    }
    if GO_RE
        .get_or_init(|| Regex::new(r#"^\s*\{.*"Action"\s*:"#).expect("re"))
        .is_match(output)
    {
        let r = parse_go_json_report(output);
        return if r.ok { r.counts } else { None };
    }
    let cargo = parse_cargo_report(output, true);
    if cargo.ok {
        return cargo.counts;
    }
    parse_node_spec_summary(output)
        .or_else(|| parse_vitest_summary(output, false))
        .or_else(|| parse_jest_summary(output, false))
        .or_else(|| parse_pytest_summary(output, false))
}

pub fn extract_test_cases(raw: &str, format: &str) -> Vec<TestCaseRecord> {
    static TAP_RE: OnceLock<Regex> = OnceLock::new();
    static GO_RE: OnceLock<Regex> = OnceLock::new();
    static CARGO_RE: OnceLock<Regex> = OnceLock::new();
    static PY_STATUS_RE: OnceLock<Regex> = OnceLock::new();
    static PY_CASE_RE: OnceLock<Regex> = OnceLock::new();
    static VITEST_CASE_RE: OnceLock<Regex> = OnceLock::new();
    static SUITE_COUNT_RE: OnceLock<Regex> = OnceLock::new();

    if raw.trim().is_empty() {
        return Vec::new();
    }
    let kind = if format == "auto" {
        None
    } else {
        normalize_runner_kind(Some(format))
    };
    if kind == Some("junit")
        || (kind.is_none() && looks_like_junit(raw))
        || (matches!(kind, Some("vitest" | "pytest")) && looks_like_junit(raw))
    {
        return parse_junit_xml(raw).cases;
    }
    if kind == Some("node:test")
        || (kind.is_none()
            && TAP_RE
                .get_or_init(|| Regex::new(r"(?m)^TAP version 13\b").expect("re"))
                .is_match(raw))
    {
        return parse_tap_report(raw).cases;
    }
    if kind == Some("go")
        || (kind.is_none()
            && GO_RE
                .get_or_init(|| Regex::new(r#"^\s*\{.*"Action"\s*:"#).expect("re"))
                .is_match(raw))
    {
        return parse_go_json_report(raw).cases;
    }
    if kind == Some("cargo")
        || (kind.is_none()
            && CARGO_RE
                .get_or_init(|| Regex::new(r"(?m)^test result:").expect("re"))
                .is_match(raw))
    {
        return parse_cargo_report(raw, false).cases;
    }
    let clean = strip_ansi(raw);
    if kind == Some("pytest")
        || (kind.is_none()
            && PY_STATUS_RE
                .get_or_init(|| {
                    Regex::new(r"\b(?:PASSED|FAILED|SKIPPED|ERROR|XFAIL|XPASS)\b").expect("re")
                })
                .is_match(&clean))
    {
        let case_re = PY_CASE_RE.get_or_init(|| {
            Regex::new(r"(?m)^(\S+::[^\r\n]+?)\s+(PASSED|FAILED|SKIPPED|ERROR|XFAIL|XPASS)(?:\s+\[\s*\d+%\s*\])?\s*$").expect("re")
        });
        return case_re
            .captures_iter(&clean)
            .map(|cap| TestCaseRecord {
                id: cap[1].trim().to_string(),
                status: match &cap[2] {
                    "PASSED" | "XPASS" => "pass",
                    "FAILED" => "fail",
                    "ERROR" => "error",
                    _ => "skip",
                }
                .to_string(),
                duration_ms: None,
            })
            .collect();
    }
    if matches!(kind, Some("vitest" | "jest")) {
        let case_re = VITEST_CASE_RE.get_or_init(|| {
            Regex::new(r"(?m)^\s*([✓✔×✕↓])\s+(.+?)(?:\s+\(?(\d+)\s*ms\)?)?\s*$").expect("re")
        });
        let suite_re =
            SUITE_COUNT_RE.get_or_init(|| Regex::new(r"(?i)\(\d+\s+tests?\b").expect("re"));
        return case_re
            .captures_iter(&clean)
            .filter(|cap| !suite_re.is_match(&cap[2]))
            .map(|cap| TestCaseRecord {
                id: cap[2].trim().to_string(),
                status: match &cap[1] {
                    "✓" | "✔" => "pass",
                    "↓" => "skip",
                    _ => "fail",
                }
                .to_string(),
                duration_ms: cap.get(3).and_then(|m| m.as_str().parse::<i64>().ok()),
            })
            .collect();
    }
    Vec::new()
}
