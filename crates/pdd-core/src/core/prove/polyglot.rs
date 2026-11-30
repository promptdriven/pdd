// Prompt: prompts/pdd-core/formal-verify.prompt.md

use roxmltree::Document;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::core::paths::{scrub_child_env, EnvPair};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TestSummaryOutput {
    pub ok: bool,
    pub total: usize,
    pub passed: usize,
    pub failed: usize,
    pub skipped: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FormalRunnerPlan {
    pub runner_kind: String,
    pub program: String,
    pub args: Vec<String>,
    pub env: Vec<EnvPair>,
}

pub fn plan_formal_runner(
    file_path: &str,
    language: &str,
    base_env: &[EnvPair],
    has_src_dir: bool,
    venv_pytest: Option<&str>,
    junit_out_path: Option<&str>,
) -> FormalRunnerPlan {
    let mut env = scrub_child_env(base_env);
    env.push(EnvPair {
        key: "CI".to_string(),
        value: "true".to_string(),
    });

    match language {
        "rust" => {
            let mut args = vec!["test".to_string()];
            if let Some(stem) = file_path
                .strip_prefix("tests/")
                .and_then(|s| s.strip_suffix(".rs"))
            {
                if !stem.contains('/') {
                    args.push("--test".to_string());
                    args.push(stem.to_string());
                }
            }
            FormalRunnerPlan {
                runner_kind: "cargo".to_string(),
                program: "cargo".to_string(),
                args,
                env,
            }
        }
        "go" => FormalRunnerPlan {
            runner_kind: "go-json".to_string(),
            program: "go".to_string(),
            args: vec!["test".to_string(), "-json".to_string(), "./...".to_string()],
            env,
        },
        "python" => {
            env.push(EnvPair {
                key: "PYTHONDONTWRITEBYTECODE".to_string(),
                value: "1".to_string(),
            });
            if has_src_dir {
                env.push(EnvPair {
                    key: "PYTHONPATH".to_string(),
                    value: "src".to_string(),
                });
            }
            let program = venv_pytest.unwrap_or("pytest").to_string();
            let mut args = vec!["-v".to_string()];
            if let Some(jp) = junit_out_path {
                args.push(format!("--junitxml={jp}"));
            }
            args.push("--".to_string());
            args.push(file_path.to_string());
            FormalRunnerPlan {
                runner_kind: "pytest".to_string(),
                program,
                args,
                env,
            }
        }
        _ => FormalRunnerPlan {
            runner_kind: "tap".to_string(),
            program: "node".to_string(),
            args: vec![
                "--test-reporter=tap".to_string(),
                "--".to_string(),
                file_path.to_string(),
            ],
            env,
        },
    }
}

pub fn parse_tap_output(stdout: &str, exit_code: i32) -> TestSummaryOutput {
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut skipped = 0usize;

    for raw in stdout.lines() {
        let line = raw.trim();
        let lower = line.to_ascii_lowercase();
        if lower.starts_with("ok ") {
            if lower.contains("# skip") || lower.contains("# todo") {
                skipped += 1;
            } else {
                passed += 1;
            }
        } else if lower.starts_with("not ok ") {
            failed += 1;
        }
    }

    let total = passed + failed + skipped;
    let ok = exit_code == 0 && total > 0 && failed == 0 && skipped == 0;
    TestSummaryOutput {
        ok,
        total,
        passed,
        failed,
        skipped,
    }
}

pub fn parse_junit_xml(xml: &str, exit_code: i32) -> TestSummaryOutput {
    // Reject <!DOCTYPE entity declarations (XXE safety)
    if xml.to_ascii_uppercase().contains("<!DOCTYPE") {
        return TestSummaryOutput {
            ok: false,
            total: 0,
            passed: 0,
            failed: 0,
            skipped: 0,
        };
    }
    let Ok(doc) = Document::parse(xml) else {
        return TestSummaryOutput {
            ok: false,
            total: 0,
            passed: 0,
            failed: 0,
            skipped: 0,
        };
    };

    let mut total = 0usize;
    let mut failed = 0usize;
    let mut skipped = 0usize;

    for node in doc.descendants() {
        if node.is_element() && node.tag_name().name() == "testcase" {
            total += 1;
            let mut is_fail = false;
            let mut is_skip = false;
            for child in node.children() {
                if child.is_element() {
                    let tag = child.tag_name().name();
                    if tag == "failure" || tag == "error" {
                        is_fail = true;
                    } else if tag == "skipped" {
                        is_skip = true;
                    }
                }
            }
            if is_fail {
                failed += 1;
            } else if is_skip {
                skipped += 1;
            }
        }
    }

    let passed = total.saturating_sub(failed + skipped);
    let ok = exit_code == 0 && total > 0 && failed == 0 && skipped == 0;
    TestSummaryOutput {
        ok,
        total,
        passed,
        failed,
        skipped,
    }
}

pub fn parse_go_test_json(stdout: &str, exit_code: i32) -> TestSummaryOutput {
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut skipped = 0usize;

    for line in stdout.lines() {
        let t = line.trim();
        if t.is_empty() {
            continue;
        }
        let Ok(Value::Object(obj)) = serde_json::from_str::<Value>(t) else {
            continue;
        };
        if obj.get("Test").and_then(Value::as_str).is_none() {
            continue;
        }
        match obj.get("Action").and_then(Value::as_str) {
            Some("pass") => passed += 1,
            Some("fail") => failed += 1,
            Some("skip") => skipped += 1,
            _ => {}
        }
    }

    let total = passed + failed + skipped;
    let ok = exit_code == 0 && total > 0 && failed == 0 && skipped == 0;
    TestSummaryOutput {
        ok,
        total,
        passed,
        failed,
        skipped,
    }
}

pub fn parse_cargo_test_output(stdout: &str, exit_code: i32) -> TestSummaryOutput {
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut skipped = 0usize;

    for line in stdout.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("test result:") {
            for part in rest.split(';') {
                let p = part.trim();
                // e.g. "ok. 12 passed" or "0 failed" or "0 ignored"
                let tokens: Vec<&str> = p.split_whitespace().collect();
                if tokens.len() >= 2 {
                    let count_str = tokens[tokens.len() - 2];
                    let label = tokens[tokens.len() - 1];
                    if let Ok(n) = count_str.parse::<usize>() {
                        match label {
                            "passed" => passed += n,
                            "failed" => failed += n,
                            "ignored" => skipped += n,
                            _ => {}
                        }
                    }
                }
            }
        }
    }

    let total = passed + failed + skipped;
    let ok = exit_code == 0 && total > 0 && failed == 0 && skipped == 0;
    TestSummaryOutput {
        ok,
        total,
        passed,
        failed,
        skipped,
    }
}

fn parse_number_before_word(text: &str, word: &str) -> Option<usize> {
    let tokens: Vec<&str> = text
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|s| !s.is_empty())
        .collect();
    for pair in tokens.windows(2) {
        if pair[1].eq_ignore_ascii_case(word) {
            if let Ok(n) = pair[0].parse::<usize>() {
                return Some(n);
            }
        }
    }
    None
}

pub fn parse_pytest_or_vitest_output(
    stdout: &str,
    stderr: &str,
    exit_code: i32,
) -> TestSummaryOutput {
    let combined = format!("{stdout}\n{stderr}");
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut skipped = 0usize;

    for line in combined.lines().rev() {
        let lower = line.to_ascii_lowercase();
        if lower.contains("passed") || lower.contains("failed") || lower.contains("skipped") {
            let p = parse_number_before_word(&lower, "passed").unwrap_or(0);
            let f = parse_number_before_word(&lower, "failed").unwrap_or(0)
                + parse_number_before_word(&lower, "error").unwrap_or(0)
                + parse_number_before_word(&lower, "errors").unwrap_or(0);
            let s = parse_number_before_word(&lower, "skipped").unwrap_or(0);
            if p + f + s > 0 {
                passed = p;
                failed = f;
                skipped = s;
                break;
            }
        }
    }

    let total = passed + failed + skipped;
    let ok = exit_code == 0 && total > 0 && failed == 0 && skipped == 0;
    TestSummaryOutput {
        ok,
        total,
        passed,
        failed,
        skipped,
    }
}

pub fn parse_test_summary_output(
    runner_kind: &str,
    stdout: &str,
    stderr: &str,
    exit_code: i32,
) -> TestSummaryOutput {
    if exit_code == 126 || exit_code == 127 || (129..=192).contains(&exit_code) {
        return TestSummaryOutput {
            ok: false,
            total: 0,
            passed: 0,
            failed: 0,
            skipped: 0,
        };
    }
    match runner_kind {
        "tap" => parse_tap_output(stdout, exit_code),
        "junit" => parse_junit_xml(stdout, exit_code),
        "go-json" => parse_go_test_json(stdout, exit_code),
        "cargo" => parse_cargo_test_output(stdout, exit_code),
        "pytest" | "vitest" => parse_pytest_or_vitest_output(stdout, stderr, exit_code),
        _ => parse_pytest_or_vitest_output(stdout, stderr, exit_code),
    }
}
