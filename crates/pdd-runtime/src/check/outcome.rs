//! Fail-closed remote lint assessment and capability completeness checks.
//! Exact pure-Rust port of `@promptdriven/runtime-client@1.1.4/src/runtime/runtime-outcome.mjs`
//! (`lintFailClosed` + `isLazyPendingOnlyCapabilities`).

use crate::check::ergonomics::TargetedScenarioClassification;
use crate::check::parse::empty_batch_row;
use crate::check::render::{normalize_runtime_hints, render_json};
use crate::client::state::BatchRow;
use pdd_core::discovery::MatchedTest;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LintFailClosedKind {
    Refused,
    Incomplete,
}

#[derive(Debug, Clone)]
pub struct LintFailClosedVerdict {
    pub kind: LintFailClosedKind,
    pub code: String,
    pub message: String,
    pub answer_refused: bool,
    pub lint_incomplete: bool,
    pub capabilities_incomplete: bool,
    pub refusals: Vec<Value>,
}

#[derive(Debug, Clone, Default)]
pub struct LintScope<'a> {
    pub test: &'a str,
    pub applicable_maps: Option<&'a [String]>,
    pub test_passed: bool,
    pub reached_checked: bool,
}

fn non_empty<'a>(candidates: &[Option<&'a str>]) -> Option<&'a str> {
    candidates.iter().flatten().copied().find(|s| !s.is_empty())
}

fn obj_array(val: Option<&Value>) -> Vec<&Map<String, Value>> {
    val.and_then(Value::as_array)
        .map(|arr| arr.iter().filter_map(Value::as_object).collect())
        .unwrap_or_default()
}

fn target_of(item: &Map<String, Value>) -> Option<&str> {
    non_empty(&[
        item.get("file").and_then(Value::as_str),
        item.get("path").and_then(Value::as_str),
    ])
}

fn test_json_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?:^|/)tests?/[^/].*\.json$").expect("re"))
}

fn map_json_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?:^|/)(?:app-map|[^/]*-map)\.json$|(?:^|/)maps/[^/].*\.json$").expect("re")
    })
}

/// Cold lazy-interfaces lint legitimately defers capability analysis until check/try synthesis;
/// only accept `capabilities_complete: false` when lint itself completed cleanly and every
/// incomplete capability report is an unknown placeholder backed by `lazy_interface_pending` prompts.
pub fn is_lazy_pending_only_capabilities(answer: &Value) -> bool {
    let result = answer.get("result");
    let report = result.and_then(|r| r.get("report"));
    let prompts = obj_array(
        report
            .and_then(|r| r.get("program"))
            .and_then(|p| p.get("prompts")),
    );
    let has_lazy_pending = prompts.iter().any(|p| {
        let state = p
            .get("admission_state")
            .or_else(|| p.get("state"))
            .and_then(Value::as_str);
        state == Some("missing")
            && p.get("lazy_interface_pending").and_then(Value::as_bool) == Some(true)
    });
    if !has_lazy_pending {
        return false;
    }

    let top_caps: Vec<&Map<String, Value>> = obj_array(result.and_then(|r| r.get("capabilities")))
        .into_iter()
        .filter_map(|item| item.get("report").and_then(Value::as_object))
        .collect();
    let legacy_caps: Vec<&Map<String, Value>> = obj_array(
        report
            .and_then(|r| r.get("lint"))
            .and_then(|l| l.get("tests")),
    )
    .into_iter()
    .filter_map(|item| item.get("capabilities").and_then(Value::as_object))
    .collect();
    let caps = if !top_caps.is_empty() {
        top_caps
    } else {
        legacy_caps
    };
    if caps.is_empty() {
        let report_tests_empty = obj_array(
            report
                .and_then(|r| r.get("lint"))
                .and_then(|l| l.get("tests")),
        )
        .is_empty();
        let result_tests_empty = obj_array(result.and_then(|r| r.get("tests"))).is_empty();
        return report_tests_empty && result_tests_empty;
    }
    caps.iter().all(|cap| {
        cap.get("complete").and_then(Value::as_bool) == Some(true)
            || (cap.get("complete").and_then(Value::as_bool) == Some(false)
                && cap.get("verdict").and_then(Value::as_str) == Some("unknown"))
    })
}

/// Fail-closed assessment of a remote lint response:
/// - Refused / failed state, blocking error problem, refusal, or refused prompt -> `Refused` (exit 4)
/// - `lint.complete === false`, `problems_complete === false`, `lint-incomplete`, or
///   non-lazy `capabilities_complete === false` -> `Incomplete` (exit 5)
/// - Warning-only advisories (excluding `lint-incomplete`) and cold `lazy_interface_pending`
///   return `None` (allowed to pass).
pub fn lint_fail_closed(
    answer: &Value,
    extra_problems: &[Value],
    scope: Option<&LintScope<'_>>,
) -> Option<LintFailClosedVerdict> {
    let ans_obj = answer.as_object()?;
    let result = ans_obj.get("result");
    let report = result.and_then(|r| r.get("report"));

    let mut raw_refusals: Vec<Map<String, Value>> =
        obj_array(result.and_then(|r| r.get("refusals")))
            .into_iter()
            .cloned()
            .collect();
    if let Some(rep_ref) = report
        .and_then(|r| r.get("refusal"))
        .and_then(Value::as_object)
    {
        let rep_code = rep_ref.get("code").and_then(Value::as_str);
        let rep_target = target_of(rep_ref);
        let already = raw_refusals.iter().any(|item| {
            item.get("code").and_then(Value::as_str) == rep_code && target_of(item) == rep_target
        });
        if !already {
            raw_refusals.push(rep_ref.clone());
        }
    }
    if let Some(err_obj) = ans_obj.get("error").and_then(Value::as_object) {
        let err_code = err_obj.get("code").and_then(Value::as_str);
        let already = raw_refusals
            .iter()
            .any(|item| item.get("code").and_then(Value::as_str) == err_code);
        if !already {
            raw_refusals.push(err_obj.clone());
        }
    }

    let result_problems = obj_array(result.and_then(|r| r.get("problems")));
    let canonical_problems: Vec<Map<String, Value>> = if !result_problems.is_empty() {
        result_problems.into_iter().cloned().collect()
    } else {
        obj_array(report.and_then(|r| r.get("problems")))
            .into_iter()
            .cloned()
            .collect()
    };
    let mut all_problems = canonical_problems;
    for extra in extra_problems {
        if let Some(o) = extra.as_object() {
            all_problems.push(o.clone());
        }
    }
    let refused_prompts: Vec<Map<String, Value>> = obj_array(
        report
            .and_then(|r| r.get("program"))
            .and_then(|p| p.get("refused_prompts")),
    )
    .into_iter()
    .cloned()
    .collect();

    let mut refusals = raw_refusals.clone();
    let mut scoped_problems = all_problems.clone();
    let mut scoped_refused_prompts = refused_prompts.clone();
    let mut has_unrelated_refusal = false;

    if let Some(sc) = scope {
        let applicable_set: HashSet<&str> = sc
            .applicable_maps
            .unwrap_or(&[])
            .iter()
            .map(String::as_str)
            .collect();
        let other_listed_tests: HashSet<&str> = obj_array(result.and_then(|r| r.get("tests")))
            .into_iter()
            .chain(obj_array(
                report
                    .and_then(|r| r.get("lint"))
                    .and_then(|l| l.get("tests")),
            ))
            .filter_map(|item| item.get("path").and_then(Value::as_str))
            .filter(|&p| p != sc.test)
            .collect();
        let other_app_maps: HashSet<&str> = obj_array(result.and_then(|r| r.get("app_maps")))
            .into_iter()
            .chain(obj_array(
                report
                    .and_then(|r| r.get("lint"))
                    .and_then(|l| l.get("app_maps")),
            ))
            .filter_map(|item| item.get("path").and_then(Value::as_str))
            .filter(|p| !applicable_set.contains(p))
            .collect();

        let is_unrelated_target = |item: &Map<String, Value>| -> bool {
            if item.get("code").and_then(Value::as_str) == Some("lint-incomplete") {
                return false;
            }
            let Some(target) = target_of(item) else {
                return false;
            };
            if target == sc.test || applicable_set.contains(target) {
                return false;
            }
            other_listed_tests.contains(target)
                || other_app_maps.contains(target)
                || test_json_re().is_match(target)
                || map_json_re().is_match(target)
        };

        refusals = raw_refusals
            .iter()
            .filter(|item| !is_unrelated_target(item))
            .cloned()
            .collect();
        scoped_problems = all_problems
            .iter()
            .filter(|item| !is_unrelated_target(item))
            .cloned()
            .collect();
        if sc.reached_checked {
            scoped_refused_prompts.clear();
        }
        has_unrelated_refusal = refusals.len() < raw_refusals.len()
            || scoped_problems.len() < all_problems.len()
            || (sc.reached_checked && !refused_prompts.is_empty())
            || obj_array(result.and_then(|r| r.get("tests")))
                .into_iter()
                .chain(obj_array(
                    report
                        .and_then(|r| r.get("lint"))
                        .and_then(|l| l.get("tests")),
                ))
                .any(|t| {
                    t.get("path").and_then(Value::as_str) != Some(sc.test)
                        && t.get("verdict").and_then(Value::as_str) == Some("refused")
                })
            || obj_array(result.and_then(|r| r.get("app_maps")))
                .into_iter()
                .chain(obj_array(
                    report
                        .and_then(|r| r.get("lint"))
                        .and_then(|l| l.get("app_maps")),
                ))
                .any(|m| {
                    m.get("path")
                        .and_then(Value::as_str)
                        .is_some_and(|p| !applicable_set.contains(p))
                        && m.get("verdict").and_then(Value::as_str) == Some("refused")
                });
    }

    let error_problems: Vec<&Map<String, Value>> = scoped_problems
        .iter()
        .filter(|item| item.get("severity").and_then(Value::as_str) != Some("warning"))
        .collect();
    let lint_incomplete_problem = all_problems
        .iter()
        .find(|item| item.get("code").and_then(Value::as_str) == Some("lint-incomplete"));
    let lint_incomplete_refusal = raw_refusals
        .iter()
        .find(|item| item.get("code").and_then(Value::as_str) == Some("lint-incomplete"));

    let ans_state = ans_obj.get("state").and_then(Value::as_str).unwrap_or("");
    let rep_verdict = report
        .and_then(|r| r.get("verdict"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let report_refused = matches!(rep_verdict, "refused" | "failed");

    let envelope_refused = if let Some(sc) = scope {
        ans_state == "refused"
            && !(sc.test_passed
                && !has_unrelated_refusal
                && rep_verdict.is_empty()
                && report.and_then(|r| r.get("refusal")).is_none()
                && raw_refusals.is_empty()
                && !all_problems
                    .iter()
                    .any(|item| item.get("severity").and_then(Value::as_str) != Some("warning")))
    } else {
        matches!(ans_state, "refused" | "failed")
    };

    let answer_refused = if scope.is_some() {
        ((envelope_refused || report_refused) && !has_unrelated_refusal) || !refusals.is_empty()
    } else {
        matches!(ans_state, "refused" | "failed") || report_refused || !refusals.is_empty()
    };

    let has_error_problems = !error_problems.is_empty() || !scoped_refused_prompts.is_empty();
    let lint_obj = report
        .and_then(|r| r.get("lint"))
        .and_then(Value::as_object);
    let lint_complete_val = lint_obj
        .and_then(|l| l.get("complete"))
        .and_then(Value::as_bool);
    let problems_complete_val = result
        .and_then(|r| r.get("problems_complete"))
        .and_then(Value::as_bool);
    // Fail-closed (#137/#140, `runtime-outcome.mjs:311-312`):
    // When `report.lint` is present, `report.lint.complete` MUST be explicitly `true`
    // (and `problems_complete` must not be `false`). When `report.lint` is absent,
    // `result.problems_complete` MUST be explicitly `true`. If BOTH are null/missing, fail closed!
    let lint_complete_false = if lint_obj.is_some() {
        lint_complete_val != Some(true) || problems_complete_val == Some(false)
    } else {
        problems_complete_val != Some(true)
    };
    let any_capabilities_false = result
        .and_then(|r| r.get("capabilities_complete"))
        .and_then(Value::as_bool)
        == Some(false)
        || report
            .and_then(|r| r.get("lint"))
            .and_then(|l| l.get("capabilities_complete"))
            .and_then(Value::as_bool)
            == Some(false);
    let capabilities_incomplete =
        any_capabilities_false && !is_lazy_pending_only_capabilities(answer);

    let msg_of = |primary: Option<&Map<String, Value>>| -> Option<String> {
        let p = primary?;
        if let Some(m) = p
            .get("message")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
        {
            return Some(m.to_string());
        }
        let reason_fix = [
            p.get("reason")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty()),
            p.get("fix")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty()),
        ]
        .into_iter()
        .flatten()
        .collect::<Vec<_>>()
        .join(" ");
        if !reason_fix.is_empty() {
            return Some(reason_fix);
        }
        p.get("engine_message")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(String::from)
    };

    if answer_refused || has_error_problems {
        let mut blocking_refusals: Vec<Value> = Vec::new();
        for r in &refusals {
            blocking_refusals.push(Value::Object(r.clone()));
        }
        for p in &error_problems {
            blocking_refusals.push(Value::Object((*p).clone()));
        }
        for rp in &scoped_refused_prompts {
            blocking_refusals.push(Value::Object(rp.clone()));
        }
        let primary = lint_incomplete_refusal
            .or_else(|| refusals.first())
            .or(lint_incomplete_problem)
            .or_else(|| error_problems.first().copied())
            .or_else(|| scoped_refused_prompts.first());
        let code = primary
            .and_then(|p| p.get("code").and_then(Value::as_str))
            .filter(|s| !s.is_empty())
            .or_else(|| {
                ans_obj
                    .get("reason_code")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
            })
            .unwrap_or(if lint_complete_false {
                "lint-incomplete"
            } else if capabilities_incomplete {
                "capabilities-incomplete"
            } else {
                "lint-refused"
            })
            .to_string();
        let message = msg_of(primary)
            .or_else(|| {
                ans_obj
                    .get("reason")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(String::from)
            })
            .unwrap_or_else(|| {
                if lint_complete_false {
                    "Lint checking did not finish. No pass was established.".to_string()
                } else if capabilities_incomplete {
                    "Capability analysis did not complete.".to_string()
                } else {
                    "The interpreter refused lint.".to_string()
                }
            });
        if blocking_refusals.is_empty() {
            blocking_refusals.push(serde_json::json!({
                "code": code,
                "message": message,
            }));
        }
        return Some(LintFailClosedVerdict {
            kind: LintFailClosedKind::Refused,
            code,
            message,
            answer_refused,
            lint_incomplete: lint_complete_false
                || lint_incomplete_problem.is_some()
                || lint_incomplete_refusal.is_some(),
            capabilities_incomplete,
            refusals: blocking_refusals,
        });
    }

    if lint_complete_false || capabilities_incomplete || lint_incomplete_problem.is_some() {
        let code = if lint_incomplete_problem.is_some() || lint_complete_false {
            "lint-incomplete"
        } else {
            "capabilities-incomplete"
        }
        .to_string();
        let message = msg_of(lint_incomplete_problem).unwrap_or_else(|| {
            if lint_complete_false || lint_incomplete_problem.is_some() {
                "Lint did not finish. No pass was established.".to_string()
            } else {
                "Capability analysis did not complete.".to_string()
            }
        });
        return Some(LintFailClosedVerdict {
            kind: LintFailClosedKind::Incomplete,
            code,
            message,
            answer_refused: false,
            lint_incomplete: lint_complete_false || lint_incomplete_problem.is_some(),
            capabilities_incomplete,
            refusals: Vec::new(),
        });
    }

    None
}

/// Extract per-test `compatibility` projection from a remote lint response
/// (`runtime-outcome.mjs::selectedCompatibility`).
pub fn selected_compatibility_for_test(answer: &Value, test_path: &str) -> Value {
    let result = answer.get("result");
    let report = result.and_then(|r| r.get("report"));
    // 1. Direct per-test compatibility inside `result.tests` or `result.report.lint.tests`.
    for list in [
        result
            .and_then(|r| r.get("tests"))
            .and_then(Value::as_array),
        report
            .and_then(|r| r.get("lint"))
            .and_then(|l| l.get("tests"))
            .and_then(Value::as_array),
    ]
    .into_iter()
    .flatten()
    {
        if let Some(entry) = list
            .iter()
            .find(|item| item.get("path").and_then(Value::as_str) == Some(test_path))
        {
            if let Some(compat) = entry.get("compatibility").filter(|v| v.is_object()) {
                return compat.clone();
            }
        }
    }
    // 2. Per-test capability report inside `result.capabilities` or `result.report.lint.capabilities`.
    for list in [
        result
            .and_then(|r| r.get("capabilities"))
            .and_then(Value::as_array),
        report
            .and_then(|r| r.get("lint"))
            .and_then(|l| l.get("capabilities"))
            .and_then(Value::as_array),
    ]
    .into_iter()
    .flatten()
    {
        if let Some(entry) = list
            .iter()
            .find(|item| item.get("path").and_then(Value::as_str) == Some(test_path))
        {
            if let Some(compat) = entry.get("compatibility").filter(|v| v.is_object()) {
                return compat.clone();
            }
            if let Some(cap_rep) = entry.get("report").and_then(Value::as_object) {
                let verdict = cap_rep
                    .get("verdict")
                    .and_then(Value::as_str)
                    .unwrap_or("unknown");
                let complete = cap_rep
                    .get("complete")
                    .and_then(Value::as_bool)
                    .unwrap_or(false);
                let state = if verdict == "supported" && complete {
                    "supported"
                } else if verdict == "compatible" && complete {
                    "compatible"
                } else if verdict == "unsupported" || verdict == "incompatible" {
                    "unsupported-capability"
                } else if verdict == "missing-binding" {
                    "missing-binding"
                } else if verdict == "invalid-source" {
                    "invalid-source"
                } else {
                    "unknown"
                };
                let mut reported = cap_rep.clone();
                attach_operation_client_advice(&mut reported);
                return serde_json::json!({
                    "reported": Value::Object(reported),
                    "state": state,
                    "association": "matched",
                    "issue": Value::Null,
                });
            }
        }
    }
    Value::Null
}

/// Extract per-test `call_preflight` from a remote lint response.
pub fn call_preflight_for_test(answer: &Value, test_path: &str) -> Value {
    let result = answer.get("result");
    let report = result.and_then(|r| r.get("report"));
    for list in [
        result
            .and_then(|r| r.get("tests"))
            .and_then(Value::as_array),
        report
            .and_then(|r| r.get("lint"))
            .and_then(|l| l.get("tests"))
            .and_then(Value::as_array),
    ]
    .into_iter()
    .flatten()
    {
        let matching: Vec<&Value> = list
            .iter()
            .filter(|item| item.get("path").and_then(Value::as_str) == Some(test_path))
            .collect();
        if matching.len() == 1 {
            return matching[0]
                .get("call_preflight")
                .cloned()
                .unwrap_or(Value::Null);
        }
    }
    Value::Null
}

/// Build `client_advice` from a compatibility reason code (`runtime-output.mjs::projectAnswer`).
pub fn client_advice_for_reason(reason: Option<&str>) -> Value {
    match reason {
        Some("binding-missing") => serde_json::json!({
            "owner": "application/binding author",
            "next_step": "Run pdd test --explain-bindings STORY. Fix the fixture resource/operation name, add the named binding, or declare the Story Runtime boundary. If the exact fixture is selected, ask the compatibility owner to diagnose the refusal before retrying."
        }),
        Some("source-mismatch" | "source-admission-refused") => serde_json::json!({
            "owner": "source/prompt author",
            "next_step": "Repair the reported source/admission problem."
        }),
        Some(
            "retained-attachment-unsupported"
            | "retained-mutation-unsupported"
            | "runtime-mode-unsupported",
        ) => serde_json::json!({
            "owner": "interpreter owner",
            "next_step": "Review the unsupported capability or mode."
        }),
        Some("engine-build-unknown") => serde_json::json!({
            "owner": "interpreter deployment owner",
            "next_step": "Identify the executing build."
        }),
        Some("supported") => serde_json::json!({
            "owner": "application author",
            "next_step": "Behavioral execution remains required. Installed-engine, host/profile and physical-observation proof remains unproved."
        }),
        Some("capability-association-mismatch") => serde_json::json!({
            "owner": "unresolved",
            "next_step": "Review captured source and interpreter deployment identity."
        }),
        _ => serde_json::json!({
            "owner": "unresolved",
            "next_step": "Review the source and interpreter evidence."
        }),
    }
}

fn attach_operation_client_advice(reported: &mut serde_json::Map<String, Value>) {
    for key in ["operations", "edges"] {
        if let Some(items) = reported.get_mut(key).and_then(Value::as_array_mut) {
            for item in items {
                if let Some(obj) = item.as_object_mut() {
                    if !obj.contains_key("client_advice") {
                        let rc = obj
                            .get("reason_code")
                            .and_then(Value::as_str)
                            .map(str::to_string);
                        obj.insert(
                            "client_advice".to_string(),
                            client_advice_for_reason(rc.as_deref()),
                        );
                    }
                }
            }
        }
    }
}

fn is_deferred_structural_compatibility(compat: &Value) -> bool {
    let Some(reported) = compat.get("reported").and_then(Value::as_object) else {
        return false;
    };
    let ops_empty = reported
        .get("operations")
        .and_then(Value::as_array)
        .is_some_and(Vec::is_empty);
    let edges_empty = reported
        .get("edges")
        .and_then(Value::as_array)
        .is_some_and(Vec::is_empty);
    let diags = reported.get("diagnostics").and_then(Value::as_array);
    let all_incomplete = diags.is_some_and(|list| {
        !list.is_empty()
            && list
                .iter()
                .all(|d| d.get("code").and_then(Value::as_str) == Some("analysis-incomplete"))
    });
    compat.get("state").and_then(Value::as_str) == Some("unknown")
        && compat.get("association").and_then(Value::as_str) == Some("matched")
        && compat.get("issue").is_none_or(Value::is_null)
        && reported.get("complete").and_then(Value::as_bool) == Some(false)
        && reported.get("verdict").and_then(Value::as_str) == Some("unknown")
        && ops_empty
        && edges_empty
        && all_incomplete
}

/// Extract per-test `client_advice` from a remote lint response (`runtime-output.mjs::projectAnswer`).
pub fn client_advice_for_test(answer: &Value, test_path: &str) -> Value {
    let result = answer.get("result");
    let report = result.and_then(|r| r.get("report"));
    for list in [
        result
            .and_then(|r| r.get("tests"))
            .and_then(Value::as_array),
        report
            .and_then(|r| r.get("lint"))
            .and_then(|l| l.get("tests"))
            .and_then(Value::as_array),
    ]
    .into_iter()
    .flatten()
    {
        if let Some(entry) = list
            .iter()
            .find(|item| item.get("path").and_then(Value::as_str) == Some(test_path))
        {
            if let Some(adv) = entry.get("client_advice").filter(|v| !v.is_null()) {
                return adv.clone();
            }
        }
    }
    let compat = selected_compatibility_for_test(answer, test_path);
    if compat.is_object() {
        let answer_state = answer.get("state").and_then(Value::as_str).unwrap_or("");
        if answer_state == "passed" && is_deferred_structural_compatibility(&compat) {
            return serde_json::json!({
                "owner": "application author",
                "next_step": "Structural lint passed; behavioral execution remains required."
            });
        }
        let issue = compat.get("issue").and_then(Value::as_str);
        let state = compat.get("state").and_then(Value::as_str);
        let reason = if let Some(iss) = issue {
            Some(iss)
        } else if state == Some("supported") {
            Some("supported")
        } else {
            let reported = compat.get("reported");
            let ops = reported
                .and_then(|r| r.get("operations"))
                .and_then(Value::as_array);
            let edges = reported
                .and_then(|r| r.get("edges"))
                .and_then(Value::as_array);
            ops.into_iter()
                .flatten()
                .chain(edges.into_iter().flatten())
                .find(|row| row.get("verdict").and_then(Value::as_str) == state)
                .and_then(|row| row.get("reason_code").and_then(Value::as_str))
        };
        return client_advice_for_reason(reason);
    }
    result
        .and_then(|r| r.get("client_advice"))
        .or_else(|| {
            report
                .and_then(|r| r.get("lint"))
                .and_then(|l| l.get("client_advice"))
        })
        .cloned()
        .unwrap_or(Value::Null)
}

/// Returns `Some((code, message))` if a per-test compatibility verdict must refuse lint.
pub fn compatibility_refusal(compat: &Value) -> Option<(String, String)> {
    let state = compat.get("state").and_then(Value::as_str)?;
    if matches!(
        state,
        "invalid-source" | "unsupported-capability" | "missing-binding"
    ) {
        let msg = compat
            .get("message")
            .or_else(|| compat.get("reason"))
            .and_then(Value::as_str)
            .map(String::from)
            .unwrap_or_else(|| format!("Compatibility check refused test ({state})."));
        return Some((state.to_string(), msg));
    }
    None
}

/// Render `pdd lint --remote` outcome (both JSON and text), preserving per-row `compatibility`,
/// `call_preflight`, `binding_plan`, `client_advice`, `batch`, and `coverage` (`#137`/`#140`).
#[allow(clippy::too_many_arguments)]
pub fn render_remote_lint_outcome(
    real_root: &std::path::Path,
    found: &pdd_core::discovery::DiscoveredProject,
    selected_tests: &[pdd_core::discovery::MatchedTest],
    captured: &crate::client::archive::CapturedSource,
    batch_id: &str,
    job: &Value,
    json: bool,
) -> i32 {
    render_remote_lint_outcome_with_cap(
        real_root,
        found,
        selected_tests,
        captured,
        batch_id,
        job,
        None,
        json,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn render_remote_lint_outcome_with_cap(
    real_root: &std::path::Path,
    found: &pdd_core::discovery::DiscoveredProject,
    selected_tests: &[pdd_core::discovery::MatchedTest],
    captured: &crate::client::archive::CapturedSource,
    batch_id: &str,
    job: &Value,
    requested_cap: Option<u64>,
    json: bool,
) -> i32 {
    render_remote_lint_outcome_with_origin(
        real_root,
        found,
        selected_tests,
        captured,
        batch_id,
        job,
        requested_cap,
        None,
        json,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn render_remote_lint_outcome_with_origin(
    real_root: &std::path::Path,
    found: &pdd_core::discovery::DiscoveredProject,
    selected_tests: &[pdd_core::discovery::MatchedTest],
    captured: &crate::client::archive::CapturedSource,
    batch_id: &str,
    job: &Value,
    requested_cap: Option<u64>,
    origin: Option<&str>,
    json: bool,
) -> i32 {
    remote_lint_outcome(
        real_root,
        found,
        selected_tests,
        captured,
        batch_id,
        job,
        requested_cap,
        origin,
    )
    .emit(json, false)
}

pub(super) struct RemoteLintOutcome {
    pub(super) exit_code: i32,
    pub(super) rows: Vec<BatchRow>,
    pub(super) summary: Value,
    problem_lines: Vec<String>,
}

impl RemoteLintOutcome {
    pub(super) fn emit(&self, json: bool, suppress_stdout: bool) -> i32 {
        if json {
            if !suppress_stdout {
                let _ = write_stdout_epipe_safe(&format!("{}\n", self.summary));
            }
        } else {
            for problem in &self.problem_lines {
                let clean =
                    normalize_runtime_hints(&pdd_infra::redact::redact_secrets(problem, &[]), true);
                write_stderr_safe(&format!("{clean}\n"));
            }
            if !suppress_stdout {
                if let Some(line) = self.summary["summary_line"].as_str() {
                    let _ = write_stdout_epipe_safe(&format!("{line}\n"));
                }
            }
        }
        self.exit_code
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn remote_lint_outcome(
    real_root: &std::path::Path,
    found: &pdd_core::discovery::DiscoveredProject,
    selected_tests: &[pdd_core::discovery::MatchedTest],
    captured: &crate::client::archive::CapturedSource,
    batch_id: &str,
    job: &Value,
    requested_cap: Option<u64>,
    origin: Option<&str>,
) -> RemoteLintOutcome {
    use crate::check::binding_plan::{build_binding_coverage, build_binding_plan};
    use crate::check::render::{self, rewrite_legacy_criterion_mismatch};

    let verdict = lint_fail_closed(job, &[], None);
    let raw_state = job
        .get("state")
        .and_then(Value::as_str)
        .unwrap_or("unknown");

    let mut problems: Vec<Value> = Vec::new();
    let mut problem_lines: Vec<String> = Vec::new();
    let raw_items: Vec<&Value> = job
        .get("result")
        .and_then(|r| {
            r.get("problems")
                .or_else(|| r.get("refusals"))
                .or_else(|| r.get("report").and_then(|rep| rep.get("problems")))
        })
        .and_then(Value::as_array)
        .map(|a| a.iter().collect())
        .unwrap_or_default();

    for item in raw_items {
        let path = item
            .get("file")
            .or_else(|| item.get("path"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let code = item.get("code").and_then(Value::as_str).unwrap_or("");
        let msg = item
            .get("message")
            .or_else(|| item.get("reason"))
            .and_then(Value::as_str)
            .unwrap_or_default();
        let rewritten = rewrite_legacy_criterion_mismatch(found, path, code, msg);
        let mut norm = item.clone();
        if let Some(obj) = norm.as_object_mut() {
            obj.insert("message".to_string(), Value::String(rewritten.clone()));
        }
        problems.push(norm);
        let prefix = if code.is_empty() {
            String::new()
        } else {
            format!("[{code}] ")
        };
        let line = if path.is_empty() {
            format!("{prefix}{rewritten}")
        } else {
            format!("{path}: {prefix}{rewritten}")
        };
        if !line.trim().is_empty() {
            problem_lines.push(line);
        }
    }

    // Check per-test compatibility refusals (`invalid-source`, `unsupported-capability`, `missing-binding`).
    let mut compat_refusal: Option<(String, String)> = None;
    let per_test_meta: Vec<(Value, Value, Value, Value)> = selected_tests
        .iter()
        .map(|t| {
            let compat = selected_compatibility_for_test(job, t.path());
            if compat_refusal.is_none() {
                compat_refusal = compatibility_refusal(&compat);
            }
            let preflight = call_preflight_for_test(job, t.path());
            let bplan = serde_json::to_value(build_binding_plan(real_root, found, t))
                .unwrap_or(Value::Null);
            let advice = client_advice_for_test(job, t.path());
            (compat, preflight, bplan, advice)
        })
        .collect();

    let (exit_code, lint_state, summary_line, reason_obj) = match verdict {
        Some(ref v) if v.kind == LintFailClosedKind::Refused => {
            if problem_lines.is_empty() {
                problem_lines.push(format!("[{}] {}", v.code, v.message));
            }
            if problems.is_empty() {
                problems.extend(v.refusals.iter().cloned());
            }
            let summary = format!(
                "Lint refused ({}): 0 of {} tests pass. 0 AI calls. No checks were sent.",
                v.code,
                selected_tests.len()
            );
            (
                4,
                "refused",
                summary,
                Some(serde_json::json!({ "code": v.code, "message": v.message })),
            )
        }
        Some(ref v) if v.kind == LintFailClosedKind::Incomplete => {
            if problem_lines.is_empty() {
                problem_lines.push(format!("[{}] {}", v.code, v.message));
            }
            let summary = format!(
                "Lint incomplete ({}): 0 of {} tests pass. 0 AI calls. No checks were sent.",
                v.code,
                selected_tests.len()
            );
            (
                5,
                "not run",
                summary,
                Some(serde_json::json!({ "code": v.code, "message": v.message })),
            )
        }
        _ if compat_refusal.is_some() => {
            let (code, msg) = compat_refusal.expect("checked");
            if problem_lines.is_empty() {
                problem_lines.push(format!("[{code}] {msg}"));
            }
            let summary = format!(
                "Lint refused ({code}): 0 of {} tests pass. 0 AI calls. No checks were sent.",
                selected_tests.len()
            );
            (
                4,
                "refused",
                summary,
                Some(serde_json::json!({ "code": code, "message": msg })),
            )
        }
        _ if raw_state == "passed" => {
            let summary = format!(
                "Lint: {} of {} tests pass. 0 AI calls. No checks were sent.",
                selected_tests.len(),
                selected_tests.len()
            );
            (0, "passed", summary, None)
        }
        _ => {
            let code = job
                .get("reason_code")
                .or_else(|| job.get("error").and_then(|e| e.get("code")))
                .and_then(Value::as_str)
                .unwrap_or("lint-refused");
            let msg = job
                .get("reason")
                .or_else(|| job.get("error").and_then(|e| e.get("message")))
                .and_then(Value::as_str)
                .unwrap_or("The interpreter did not establish a lint pass.");
            if problem_lines.is_empty() {
                problem_lines.push(format!("[{code}] {msg}"));
            }
            let ec = render::exit_for(raw_state);
            let summary = format!(
                "Lint refused ({code}): 0 of {} tests pass. 0 AI calls. No checks were sent.",
                selected_tests.len()
            );
            (
                if ec == 0 { 4 } else { ec },
                raw_state,
                summary,
                Some(serde_json::json!({ "code": code, "message": msg })),
            )
        }
    };

    let cap_complete = job
        .get("result")
        .and_then(|r| {
            r.get("capabilities_complete").or_else(|| {
                r.get("report")
                    .and_then(|rep| rep.get("lint"))
                    .and_then(|l| l.get("capabilities_complete"))
            })
        })
        .and_then(Value::as_bool);
    let call_preflight_context = job
        .get("result")
        .and_then(|r| {
            r.get("call_preflight_context").or_else(|| {
                r.get("report")
                    .and_then(|rep| rep.get("lint"))
                    .and_then(|l| l.get("call_preflight_context"))
            })
        })
        .cloned()
        .unwrap_or(Value::Null);
    let coverage = build_binding_coverage(real_root, found, selected_tests);

    let (rows, summary_rows): (Vec<_>, Vec<_>) = selected_tests
        .iter()
        .zip(per_test_meta)
        .map(|(t, (compat, preflight, bplan, advice))| {
            let story_title = t
                .story_path()
                .and_then(|sp| {
                    found
                        .stories()
                        .iter()
                        .find(|s| s.path() == sp)
                        .and_then(|s| s.title())
                })
                .unwrap_or_else(|| t.story());
            let mut row = empty_batch_row(t, lint_state, requested_cap);
            row.title = Some(story_title.to_owned());
            row.reason_code = reason_obj
                .as_ref()
                .and_then(|reason| reason["code"].as_str())
                .map(str::to_owned);
            row.reason = reason_obj
                .as_ref()
                .and_then(|reason| reason["message"].as_str())
                .map(str::to_owned);
            row.binding_plan = bplan.is_object().then(|| bplan.clone());
            let mut row_map = serde_json::Map::new();
            row_map.insert("story".to_string(), Value::String(t.story().to_string()));
            row_map.insert("title".to_string(), Value::String(story_title.to_string()));
            row_map.insert("test".to_string(), Value::String(t.path().to_string()));
            row_map.insert("state".to_string(), Value::String(lint_state.to_string()));
            row_map.insert(
                "reason".to_string(),
                reason_obj.clone().unwrap_or(Value::Null),
            );
            row_map.insert("refusals".to_string(), Value::Array(Vec::new()));
            row_map.insert("call_preflight".to_string(), preflight);
            let has_bplan = bplan.is_object();
            row_map.insert("binding_plan".to_string(), bplan);
            if has_bplan {
                row_map.insert("binding_diagnostics".to_string(), Value::Array(Vec::new()));
            }
            row_map.insert("compatibility".to_string(), compat);
            row_map.insert("client_advice".to_string(), advice);
            (row, Value::Object(row_map))
        })
        .unzip();
    let summary = serde_json::json!({
        "batch": batch_id,
        "repo": real_root.to_string_lossy(),
        "exit_code": exit_code,
        "lint_state": lint_state,
        "state": lint_state,
        "reason": reason_obj,
        "report_url": job
            .get("report_url")
            .and_then(Value::as_str)
            .and_then(|u| match origin {
                Some(orig) => crate::client::valid_browser_link(
                    u,
                    orig,
                    crate::client::BrowserLinkKind::Report,
                ),
                None => crate::client::is_safe_http_browser_url(u).then(|| u.to_string()),
            })
            .map(Value::String)
            .unwrap_or(Value::Null),
        "summary_line": summary_line,
        "capabilities_complete": cap_complete,
        "coverage": coverage,
        "problems": problems,
        "rows": summary_rows,
        "warnings": if selected_tests.len() < found.tests().len() {
            captured
                .warnings()
                .iter()
                .filter(|w| !w.contains(" has no test: expected "))
                .cloned()
                .collect::<Vec<_>>()
        } else {
            captured.warnings().to_vec()
        },
        "call_preflight_context": call_preflight_context,
        "call_preflight_requested_cap": requested_cap.map(Value::from).unwrap_or(Value::Null),
    });
    RemoteLintOutcome {
        exit_code,
        rows,
        summary,
        problem_lines,
    }
}

pub(crate) fn maybe_promote_targeted_slice(
    row: &mut BatchRow,
    job: &Value,
    eligible_slices: &HashMap<String, TargetedScenarioClassification>,
) -> bool {
    let Some(cls) = eligible_slices.get(&row.test) else {
        return false;
    };
    let not_checked_downgrade = (row.state == "not_run" || row.state == "not run")
        && row.reason_code.as_deref() == Some("criteria-not-checked")
        && row.failed_checks.as_ref().is_none_or(Vec::is_empty)
        && row.refusals.as_ref().is_none_or(Vec::is_empty);
    if !not_checked_downgrade {
        return false;
    }
    let allowed: HashSet<&str> = cls.sibling_covered_ids.iter().map(String::as_str).collect();
    let not_checked = job
        .get("result")
        .and_then(|r| r.get("not_checked"))
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    if !not_checked.is_empty()
        && !not_checked.iter().all(|item| {
            item.get("criterion_id")
                .and_then(Value::as_str)
                .is_some_and(|id| allowed.contains(id))
        })
    {
        return false;
    }
    row.state = "passed".to_string();
    row.reason_code = None;
    row.reason = None;
    row.targeted_scenario = Some(true);
    let sibling_vals: Vec<Value> = if !not_checked.is_empty() {
        not_checked
    } else {
        cls.sibling_covered_ids
            .iter()
            .map(|id| serde_json::json!({ "criterion_id": id }))
            .collect()
    };
    row.sibling_covered_criteria = Some(sibling_vals);
    true
}

pub(crate) fn emit_unreachable_runtime_outcome(
    selected_tests: &[MatchedTest],
    max_calls: Option<u64>,
    json: bool,
    code: &str,
    message: &str,
    warnings: &[String],
) -> i32 {
    let clean_msg = normalize_runtime_hints(message, true);
    write_stderr_safe(&format!("{clean_msg}\n"));
    if json {
        let rows: Vec<BatchRow> = selected_tests
            .iter()
            .map(|t| {
                let mut row = empty_batch_row(t, "not_run", max_calls);
                row.reason_code = Some(code.to_string());
                row.reason = Some(clean_msg.clone());
                row.calls = Some(Value::Number(0.into()));
                row.accounting_complete = Some(true);
                row.note = Some(serde_json::json!({ "code": Value::Null, "message": clean_msg }));
                row
            })
            .collect();
        let raw_json = render_json(&rows, None, None, warnings);
        if let Ok(mut doc) = serde_json::from_str::<Value>(&raw_json) {
            if let Some(obj) = doc.as_object_mut() {
                obj.insert("exit_code".to_string(), Value::Number(4.into()));
            }
            let _ = write_stdout_epipe_safe(&format!("{doc}\n"));
        } else {
            let _ = write_stdout_epipe_safe(&raw_json);
        }
        return 4;
    }
    4
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_maintenance_runtime_outcome(
    selected_tests: &[MatchedTest],
    max_calls: Option<u64>,
    lint_only: bool,
    json: bool,
    code: &str,
    message: &str,
    maintenance: Option<&crate::client::MaintenanceDetails>,
    warnings: &[String],
) -> i32 {
    let clean_msg = normalize_runtime_hints(message, true);
    write_stderr_safe(&format!("{clean_msg}\n"));
    if json {
        let rows: Vec<BatchRow> = selected_tests
            .iter()
            .map(|t| {
                let mut row = empty_batch_row(t, "not_run", max_calls);
                row.reason_code = Some(code.to_string());
                row.reason = Some(clean_msg.clone());
                row.calls = Some(Value::Number(0.into()));
                row.accounting_complete = Some(true);
                row.note = Some(serde_json::json!({ "code": code, "message": clean_msg }));
                row
            })
            .collect();
        let raw_json = render_json(&rows, None, None, warnings);
        if let Ok(mut doc) = serde_json::from_str::<Value>(&raw_json) {
            if let Some(obj) = doc.as_object_mut() {
                obj.insert("exit_code".to_string(), Value::Number(5.into()));
                obj.insert("code".to_string(), Value::String(code.to_string()));
                obj.insert("overall".to_string(), Value::String("not_run".to_string()));
                obj.insert("message".to_string(), Value::String(clean_msg.clone()));
                obj.insert(
                    "reason".to_string(),
                    serde_json::json!({ "code": code, "message": clean_msg }),
                );
                if lint_only {
                    obj.insert(
                        "lint_state".to_string(),
                        Value::String("not_run".to_string()),
                    );
                    obj.entry("problems".to_string())
                        .or_insert_with(|| Value::Array(Vec::new()));
                }
                if let Some(m) = maintenance {
                    obj.insert("maintenance".to_string(), m.to_json_value());
                    obj.insert(
                        "retry_after".to_string(),
                        Value::Number(m.effective_retry_after_secs().into()),
                    );
                }
            }
            let _ = write_stdout_epipe_safe(&format!("{doc}\n"));
        } else {
            let _ = write_stdout_epipe_safe(&raw_json);
        }
    }
    5
}

pub(crate) fn is_clause_table_invalid_request(reply: &crate::client::HttpReply) -> bool {
    if reply.status() != 400 {
        return false;
    }
    let Some(doc) = reply.json() else {
        return false;
    };
    let err_code = doc
        .get("error")
        .and_then(|e| e.get("code"))
        .or_else(|| doc.get("code"))
        .and_then(Value::as_str);
    if err_code == Some("invalid-request") {
        return true;
    }
    doc.get("state").and_then(Value::as_str) == Some("refused")
        && doc.to_string().contains("invalid-request")
}

pub(crate) fn format_sse_stage_progress(test_path: &str, doc: &Value) -> Option<(String, String)> {
    let state = doc.get("state").and_then(Value::as_str).unwrap_or("");
    let prog = doc.get("progress").and_then(Value::as_object);
    let stage = doc
        .get("stage")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())
        .or_else(|| prog.and_then(|p| p.get("stage")).and_then(Value::as_str))
        .unwrap_or(state);
    let steps_done = prog
        .and_then(|p| p.get("steps_done"))
        .and_then(Value::as_u64);
    let steps_total = prog
        .and_then(|p| p.get("steps_total"))
        .and_then(Value::as_u64)
        .filter(|&t| t > 0);
    let step_name = prog
        .and_then(|p| p.get("step"))
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty());
    let step_part = match (steps_done, steps_total) {
        (Some(done), Some(total)) => {
            let idx = (done + 1).min(total);
            if let Some(name) = step_name {
                format!("step {idx}/{total} ({name})")
            } else {
                format!("step {idx}/{total}")
            }
        }
        _ => step_name.unwrap_or(stage).to_string(),
    };
    if step_part.is_empty() {
        return None;
    }
    let key = format!(
        "{state}|{}|{}|{}",
        doc.get("stage").and_then(Value::as_str).unwrap_or(""),
        steps_done.map(|n| n.to_string()).unwrap_or_default(),
        step_name.unwrap_or("")
    );
    Some((key, format!("{test_path}: {step_part}")))
}

pub(crate) fn post_error_batch_row(
    test: &MatchedTest,
    cap: Option<u64>,
    err: &crate::client::RuntimeHttpError,
    all_req_ids: &[String],
    seconds: f64,
    restarted_once: bool,
) -> BatchRow {
    let mut row = empty_batch_row(
        test,
        if err.exit_code() == 5 {
            "not_run"
        } else {
            "unknown"
        },
        cap,
    );
    row.reason_code = Some(err.code().to_string());
    row.reason = Some(err.message().to_string());
    row.request_ids = all_req_ids.to_vec();
    row.calls = Some(Value::String("unknown".to_string()));
    row.accounting_complete = Some(false);
    row.seconds = Some(seconds);
    row.restarted_once = restarted_once.then_some(true);
    row
}
