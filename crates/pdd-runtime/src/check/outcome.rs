// Prompt: prompts/cli/runtime-seam.prompt.md

//! Fail-closed remote lint assessment and capability completeness checks.
//! Exact pure-Rust port of `@promptdriven/runtime-client@1.1.4/src/runtime/runtime-outcome.mjs`
//! (`lintFailClosed` + `isLazyPendingOnlyCapabilities`).

use crate::check::ergonomics::EligibleTargetedSlice;
use crate::check::parse::empty_batch_row;
use crate::check::render::{normalize_runtime_hints, render_json};
use crate::client::archive::{is_exact_check_obj, CapturedCriterionPlan, NotCheckedCriterion};
use crate::client::state::BatchRow;
use pdd_core::discovery::MatchedTest;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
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
    use crate::check::binding_plan::{build_binding_coverage, build_binding_plan};
    use crate::check::render::{self, normalize_runtime_hints, rewrite_legacy_criterion_mismatch};
    use pdd_infra::redact::redact_secrets;
    use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};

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

    let mut per_row_not_checked: Vec<Vec<NotCheckedCriterion>> =
        vec![Vec::new(); selected_tests.len()];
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
            per_row_not_checked =
                reconcile_story_lint_rows(selected_tests, captured.criterion_plans());
            let mut unique_missing: HashSet<(String, String)> = HashSet::new();
            for (test, rem) in selected_tests.iter().zip(&per_row_not_checked) {
                let group_key = story_group_key(test.story_path(), test.story())
                    .unwrap_or_else(|| format!("test:{}", test.path()));
                let plan_opt = captured.criterion_plans().get(test.path());
                for item in rem {
                    let crit_key = plan_opt
                        .and_then(|p| p.story_key_for(&item.criterion_id))
                        .map(String::from)
                        .unwrap_or_else(|| format!("id:{}", item.criterion_id));
                    unique_missing.insert((group_key.clone(), crit_key));
                    problem_lines.push(format!(
                        "{} {}: not checked: {}",
                        test.path(),
                        item.criterion_id,
                        item.reason
                    ));
                }
            }
            let total_unchecked = unique_missing.len();
            if total_unchecked == 0 {
                let summary = format!(
                    "Lint: {} of {} tests pass. 0 AI calls. No checks were sent.",
                    selected_tests.len(),
                    selected_tests.len()
                );
                (0, "passed", summary, None)
            } else {
                let passing = per_row_not_checked.iter().filter(|r| r.is_empty()).count();
                let noun = if total_unchecked == 1 {
                    "criterion"
                } else {
                    "criteria"
                };
                let summary = format!(
                    "Lint: {passing} of {} tests pass. {total_unchecked} {noun} not checked. The Story is not a full pass. 0 AI calls. No checks were sent.",
                    selected_tests.len()
                );
                (
                    5,
                    "not run",
                    summary,
                    Some(serde_json::json!({
                        "code": "criteria-not-checked",
                        "message": CRITERIA_NOT_CHECKED_MESSAGE,
                    })),
                )
            }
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

    if json {
        let rows: Vec<Value> = selected_tests
            .iter()
            .zip(per_test_meta)
            .zip(per_row_not_checked)
            .map(
                |((t, (compat, preflight, bplan, advice)), rem_not_checked)| {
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
                    let (row_state, row_reason) = if lint_state == "not run"
                        && reason_obj
                            .as_ref()
                            .and_then(|r| r.get("code"))
                            .and_then(Value::as_str)
                            == Some("criteria-not-checked")
                    {
                        if rem_not_checked.is_empty() {
                            ("passed", Value::Null)
                        } else {
                            ("not run", reason_obj.clone().unwrap_or(Value::Null))
                        }
                    } else {
                        (lint_state, reason_obj.clone().unwrap_or(Value::Null))
                    };
                    let mut row_map = serde_json::Map::new();
                    row_map.insert("story".to_string(), Value::String(t.story().to_string()));
                    row_map.insert("title".to_string(), Value::String(story_title.to_string()));
                    row_map.insert("test".to_string(), Value::String(t.path().to_string()));
                    row_map.insert("state".to_string(), Value::String(row_state.to_string()));
                    row_map.insert("reason".to_string(), row_reason);
                    row_map.insert("refusals".to_string(), Value::Array(Vec::new()));
                    if !rem_not_checked.is_empty() {
                        if let Ok(nc_val) = serde_json::to_value(&rem_not_checked) {
                            row_map.insert("not_checked".to_string(), nc_val);
                        }
                    }
                    row_map.insert("call_preflight".to_string(), preflight);
                    let has_bplan = bplan.is_object();
                    row_map.insert("binding_plan".to_string(), bplan);
                    if has_bplan {
                        row_map.insert("binding_diagnostics".to_string(), Value::Array(Vec::new()));
                    }
                    row_map.insert("compatibility".to_string(), compat);
                    row_map.insert("client_advice".to_string(), advice);
                    Value::Object(row_map)
                },
            )
            .collect();
        let payload = serde_json::json!({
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
            "rows": rows,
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
        let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
    } else {
        for p in &problem_lines {
            let clean = normalize_runtime_hints(&redact_secrets(p, &[]), true);
            write_stderr_safe(&format!("{clean}\n"));
        }
        let _ = write_stdout_epipe_safe(&format!("{summary_line}\n"));
    }
    exit_code
}

const CRITERIA_NOT_CHECKED_MESSAGE: &str =
    "The Story is not a full pass: some criteria were not checked.";

fn story_group_key(story_path: Option<&str>, story: &str) -> Option<String> {
    if let Some(sp) = story_path.map(str::trim).filter(|s| !s.is_empty()) {
        return Some(format!("path:{sp}"));
    }
    let st = story.trim();
    if !st.is_empty() && st != "-" {
        return Some(format!("story:{st}"));
    }
    None
}

/// Reconcile Story-level criterion coverage across selected sibling files for `pdd lint --remote`
/// (`runtime-client.mjs::reconcileStoryCriteria` in lint-only mode).
/// Uses the canonical Story-scoped slot keys from `CapturedCriterionPlan`.
pub fn reconcile_story_lint_rows(
    selected_tests: &[MatchedTest],
    criterion_plans: &BTreeMap<String, CapturedCriterionPlan>,
) -> Vec<Vec<NotCheckedCriterion>> {
    let mut remaining: Vec<Vec<NotCheckedCriterion>> = vec![Vec::new(); selected_tests.len()];
    let mut groups: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, test) in selected_tests.iter().enumerate() {
        if let Some(key) = story_group_key(test.story_path(), test.story()) {
            groups.entry(key).or_default().push(idx);
        } else if let Some(plan) = criterion_plans.get(test.path()) {
            remaining[idx] = plan.not_checked.clone();
        }
    }

    for group in groups.values() {
        let mut covered: HashSet<String> = HashSet::new();
        if group.len() > 1 {
            for &idx in group {
                let Some(plan) = criterion_plans.get(selected_tests[idx].path()) else {
                    continue;
                };
                let own_unchecked: HashSet<&str> = plan
                    .not_checked
                    .iter()
                    .map(|nc| nc.criterion_id.as_str())
                    .collect();
                for (id, _) in &plan.criteria {
                    if !own_unchecked.contains(id.as_str()) {
                        if let Some(k) = plan.story_key_for(id) {
                            covered.insert(k.to_string());
                        }
                    }
                }
            }
        }

        for &idx in group {
            let Some(plan) = criterion_plans.get(selected_tests[idx].path()) else {
                continue;
            };
            if plan.not_checked.is_empty() {
                continue;
            }
            if group.len() > 1 {
                remaining[idx] = plan
                    .not_checked
                    .iter()
                    .filter(|item| {
                        plan.story_key_for(&item.criterion_id)
                            .is_none_or(|key| !covered.contains(key))
                    })
                    .cloned()
                    .collect();
            } else {
                remaining[idx] = plan.not_checked.clone();
            }
        }
    }

    remaining
}

fn row_passed_own_checks(row: &BatchRow) -> bool {
    if row.refusals.as_ref().is_some_and(|r| !r.is_empty())
        || row.failed_checks.as_ref().is_some_and(|f| !f.is_empty())
    {
        return false;
    }
    if row.state == "passed" {
        return true;
    }
    (row.state == "not_run" || row.state == "not run")
        && row.reason_code.as_deref() == Some("criteria-not-checked")
}

fn row_failed_own_checks(row: &BatchRow) -> bool {
    if row.refusals.as_ref().is_some_and(|r| !r.is_empty()) {
        return false;
    }
    row.state == "failed"
}

fn downgrade_criteria_not_checked(row: &mut BatchRow) {
    if row.state == "passed" {
        row.state = "not_run".to_string();
        row.reason_code = Some("criteria-not-checked".to_string());
        row.reason = Some(CRITERIA_NOT_CHECKED_MESSAGE.to_string());
        row.note = Some(serde_json::json!({
            "code": "criteria-not-checked",
            "message": CRITERIA_NOT_CHECKED_MESSAGE,
        }));
    }
}

fn check_evidence_is_exact(
    chk: &Value,
    step_id_hint: Option<&str>,
    cid: &str,
    plan: &CapturedCriterionPlan,
) -> bool {
    let Some(obj) = chk.as_object() else {
        return false;
    };
    if obj.get("op").and_then(Value::as_str).is_some() {
        return is_exact_check_obj(obj);
    }
    if let Some(exact) = obj.get("exact").and_then(Value::as_bool) {
        return exact;
    }
    let step_id = obj
        .get("step_id")
        .and_then(Value::as_str)
        .or(step_id_hint)
        .filter(|s| !s.is_empty());
    if let Some(sid) = step_id {
        return plan.step_checks_only_exact(sid, cid);
    }
    plan.all_checks_exact_for(cid)
}

fn executed_exact_criterion_ids_from_evidence(
    row: &BatchRow,
    job: Option<&Value>,
    plan: &CapturedCriterionPlan,
) -> HashSet<String> {
    let mut executed = HashSet::new();
    let check_was_executed = |item: &Value| {
        matches!(
            item.get("status").and_then(Value::as_str),
            Some("passed" | "failed")
        ) || item.get("passed").and_then(Value::as_bool).is_some()
    };

    if let Some(j) = job {
        let result = j.get("result");
        if let Some(results) = result
            .and_then(|r| r.get("report"))
            .and_then(|rep| rep.get("criterion_results"))
            .and_then(Value::as_array)
        {
            for item in results {
                let status_ok = matches!(
                    item.get("status").and_then(Value::as_str),
                    Some("passed" | "failed")
                );
                let exact_ok = item.get("exact").and_then(Value::as_bool) != Some(false)
                    && item
                        .get("op")
                        .and_then(Value::as_str)
                        .is_none_or(|_| item.as_object().is_some_and(is_exact_check_obj));
                if status_ok && exact_ok {
                    if let Some(cid) = item.get("criterion_id").and_then(Value::as_str) {
                        executed.insert(cid.to_string());
                    }
                }
            }
        }
        for step_arr in [
            result
                .and_then(|r| r.get("report"))
                .and_then(|rep| rep.get("step_results"))
                .and_then(Value::as_array),
            result
                .and_then(|r| r.get("step_results"))
                .and_then(Value::as_array),
        ]
        .into_iter()
        .flatten()
        {
            for step in step_arr {
                let step_id_hint = step.get("step_id").and_then(Value::as_str);
                if let Some(checks) = step.get("checks").and_then(Value::as_array) {
                    for chk in checks {
                        if check_was_executed(chk) {
                            if let Some(cid) = chk.get("criterion_id").and_then(Value::as_str) {
                                if check_evidence_is_exact(chk, step_id_hint, cid, plan) {
                                    executed.insert(cid.to_string());
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if let Some(ref checks) = row.checks {
        for chk in checks {
            if check_was_executed(chk) {
                if let Some(cid) = chk.get("criterion_id").and_then(Value::as_str) {
                    if check_evidence_is_exact(chk, None, cid, plan) {
                        executed.insert(cid.to_string());
                    }
                }
            }
        }
    }
    if let Some(ref fchecks) = row.failed_checks {
        for chk in fchecks {
            if let Some(cid) = chk.get("criterion_id").and_then(Value::as_str) {
                if check_evidence_is_exact(chk, None, cid, plan) {
                    executed.insert(cid.to_string());
                }
            }
        }
    }
    executed
}

fn receipt_not_checked_items(job: Option<&Value>) -> Vec<NotCheckedCriterion> {
    let Some(raw) = job
        .and_then(|j| j.get("result"))
        .and_then(|r| r.get("not_checked"))
    else {
        return Vec::new();
    };
    if raw.is_null() {
        return Vec::new();
    }
    let Some(arr) = raw.as_array() else {
        return vec![NotCheckedCriterion {
            criterion_id: String::new(),
            text: String::new(),
            reason: "malformed receipt not_checked entry".to_string(),
        }];
    };
    arr.iter()
        .map(|item| {
            let cid = item
                .get("criterion_id")
                .and_then(Value::as_str)
                .map(str::trim)
                .unwrap_or("");
            let text = item
                .get("text")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let reason = item
                .get("reason")
                .and_then(Value::as_str)
                .filter(|s| !s.trim().is_empty())
                .unwrap_or("criterion was not checked")
                .to_string();
            NotCheckedCriterion {
                criterion_id: cid.to_string(),
                text,
                reason,
            }
        })
        .collect()
}

fn combine_not_checked_items(
    plan_nc: &[NotCheckedCriterion],
    job_nc: Vec<NotCheckedCriterion>,
) -> Vec<NotCheckedCriterion> {
    let mut combined: Vec<NotCheckedCriterion> = plan_nc.to_vec();
    let mut seen_ids: HashSet<String> = combined
        .iter()
        .filter(|item| !item.criterion_id.is_empty())
        .map(|item| item.criterion_id.clone())
        .collect();
    for item in job_nc {
        if item.criterion_id.is_empty() || seen_ids.insert(item.criterion_id.clone()) {
            combined.push(item);
        }
    }
    combined
}

/// Reconcile Story-level criterion coverage across executed sibling files in the same `pdd test`
/// batch (`runtime-client.mjs::reconcileStoryCriteria`).
/// Uses canonical Story-scoped slot keys from `CapturedCriterionPlan`, preserves unresolved
/// receipt `result.not_checked` entries (including blank/missing IDs), excludes receipt-reported
/// omissions from that row's contributed coverage, and credits failed sibling rows strictly from
/// executed exact check evidence.
pub fn reconcile_story_check_rows(
    rows: &mut [BatchRow],
    job_docs: &HashMap<String, Value>,
    criterion_plans: &BTreeMap<String, CapturedCriterionPlan>,
) -> Vec<Vec<NotCheckedCriterion>> {
    let mut remaining_by_row: Vec<Vec<NotCheckedCriterion>> = vec![Vec::new(); rows.len()];
    let mut groups: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (idx, row) in rows.iter().enumerate() {
        if let Some(key) = story_group_key(row.story_path.as_deref(), &row.story) {
            groups.entry(key).or_default().push(idx);
        } else {
            let plan_nc: &[NotCheckedCriterion] = criterion_plans
                .get(&row.test)
                .map_or(&[], |p| p.not_checked.as_slice());
            let job_nc = receipt_not_checked_items(job_docs.get(&row.test));
            let combined = combine_not_checked_items(plan_nc, job_nc);
            if !combined.is_empty() {
                remaining_by_row[idx] = combined;
            }
        }
    }

    for (idx, rem) in remaining_by_row.iter().enumerate() {
        if !rem.is_empty() {
            downgrade_criteria_not_checked(&mut rows[idx]);
        }
    }

    for group in groups.values() {
        let mut covered: HashSet<String> = HashSet::new();
        let mut unresolved_failed: HashSet<String> = HashSet::new();

        if group.len() > 1 {
            for &idx in group {
                let row = &rows[idx];
                let Some(plan) = criterion_plans.get(&row.test) else {
                    continue;
                };
                let job = job_docs.get(&row.test);
                let job_nc = receipt_not_checked_items(job);
                let has_unresolved_receipt_omission =
                    job_nc.iter().any(|nc| nc.criterion_id.is_empty());
                // Exclude BOTH local plan omissions and receipt-reported omissions from
                // the criteria this row is allowed to contribute as covered.
                let mut own_unchecked: HashSet<&str> = plan
                    .not_checked
                    .iter()
                    .map(|nc| nc.criterion_id.as_str())
                    .collect();
                for nc in &job_nc {
                    if !nc.criterion_id.is_empty() {
                        own_unchecked.insert(nc.criterion_id.as_str());
                    }
                }

                // For a failed sibling row, derive coverage strictly from executed exact check
                // evidence in the receipt — never credit unexecuted planned checks or inexact
                // checks when a later exact check did not execute.
                if row_failed_own_checks(row) {
                    let executed_ids = executed_exact_criterion_ids_from_evidence(row, job, plan);
                    for cid in executed_ids {
                        if !own_unchecked.contains(cid.as_str()) {
                            if let Some(k) = plan.story_key_for(&cid) {
                                covered.insert(k.to_string());
                            }
                        }
                    }
                    continue;
                }

                let criterion_results = job
                    .and_then(|j| j.get("result"))
                    .and_then(|r| r.get("report"))
                    .and_then(|rep| rep.get("criterion_results"))
                    .and_then(Value::as_array);

                if let Some(results) = criterion_results {
                    for item in results {
                        if item.get("status").and_then(Value::as_str) == Some("failed") {
                            if let Some(cid) = item.get("criterion_id").and_then(Value::as_str) {
                                if let Some(k) = plan.story_key_for(cid) {
                                    unresolved_failed.insert(k.to_string());
                                }
                            }
                        }
                    }
                }
                if let Some(ref fchecks) = row.failed_checks {
                    for chk in fchecks {
                        if let Some(cid) = chk.get("criterion_id").and_then(Value::as_str) {
                            if let Some(k) = plan.story_key_for(cid) {
                                unresolved_failed.insert(k.to_string());
                            }
                        }
                    }
                }

                if row_passed_own_checks(row) {
                    if let Some(results) = criterion_results {
                        for item in results {
                            if item.get("status").and_then(Value::as_str) == Some("passed") {
                                if let Some(cid) = item.get("criterion_id").and_then(Value::as_str)
                                {
                                    if !own_unchecked.contains(cid) {
                                        if let Some(k) = plan.story_key_for(cid) {
                                            covered.insert(k.to_string());
                                        }
                                    }
                                }
                            }
                        }
                    } else if row.state == "passed" && !has_unresolved_receipt_omission {
                        for (id, _) in &plan.criteria {
                            if !own_unchecked.contains(id.as_str()) {
                                if let Some(k) = plan.story_key_for(id) {
                                    covered.insert(k.to_string());
                                }
                            }
                        }
                    }
                }
            }
            for failed_key in &unresolved_failed {
                covered.remove(failed_key);
            }
        }

        for &idx in group {
            let plan_opt = criterion_plans.get(&rows[idx].test);
            let job_nc = receipt_not_checked_items(job_docs.get(&rows[idx].test));
            let plan_nc: &[NotCheckedCriterion] =
                plan_opt.map_or(&[], |p| p.not_checked.as_slice());

            if plan_nc.is_empty() && job_nc.is_empty() {
                continue;
            }

            let combined = combine_not_checked_items(plan_nc, job_nc);

            let rem: Vec<NotCheckedCriterion> = if group.len() > 1
                && (row_passed_own_checks(&rows[idx]) || row_failed_own_checks(&rows[idx]))
            {
                combined
                    .into_iter()
                    .filter(|item| {
                        if item.criterion_id.is_empty() {
                            return true;
                        }
                        plan_opt
                            .and_then(|p| p.story_key_for(&item.criterion_id))
                            .is_none_or(|key| !covered.contains(key))
                    })
                    .collect()
            } else {
                combined
            };

            if rem.is_empty() {
                if (rows[idx].state == "not_run" || rows[idx].state == "not run")
                    && rows[idx].reason_code.as_deref() == Some("criteria-not-checked")
                {
                    rows[idx].state = "passed".to_string();
                    rows[idx].reason_code = None;
                    rows[idx].reason = None;
                    rows[idx].note = None;
                }
            } else {
                downgrade_criteria_not_checked(&mut rows[idx]);
            }
            remaining_by_row[idx] = rem;
        }
    }

    remaining_by_row
}

pub fn maybe_promote_targeted_slice(
    row: &mut BatchRow,
    remaining_not_checked: &[NotCheckedCriterion],
    eligible_slices: &HashMap<String, EligibleTargetedSlice>,
) -> bool {
    let Some(slice) = eligible_slices.get(&row.test) else {
        return false;
    };
    let not_checked_downgrade = (row.state == "not_run" || row.state == "not run")
        && row.reason_code.as_deref() == Some("criteria-not-checked")
        && row.failed_checks.as_ref().is_none_or(Vec::is_empty)
        && row.refusals.as_ref().is_none_or(Vec::is_empty);
    if !not_checked_downgrade || remaining_not_checked.is_empty() {
        return false;
    }
    // Every remaining omission left after batch reconciliation (combining local plan and
    // receipt `result.not_checked`) must map to a canonical Story key covered on disk by an
    // UNSELECTED sibling. Selected siblings rely exclusively on batch reconciliation evidence.
    if !remaining_not_checked.iter().all(|item| {
        !item.criterion_id.is_empty()
            && slice
                .story_key_by_id
                .get(&item.criterion_id)
                .is_some_and(|k| slice.unselected_sibling_covered_keys.contains(k))
    }) {
        return false;
    }
    row.state = "passed".to_string();
    row.reason_code = None;
    row.reason = None;
    row.note = None;
    row.targeted_scenario = Some(true);
    let sibling_vals: Vec<Value> = remaining_not_checked
        .iter()
        .filter_map(|item| serde_json::to_value(item).ok())
        .collect();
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
