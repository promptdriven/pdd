//! Read-only CHECK receipt, batch, and stale-reservation reconciliation (`--reconcile`, `--reconcile-stale`).
//! Port of `src/core/reconcile-format.mjs` + reconciliation projection & fail-closed contract.

use crate::client::state::{list_repo_batches, load_batch, save_batch};
use crate::client::{RuntimeClient, RuntimeHttpError};
use regex::Regex;
use serde_json::{Map, Value};
use std::path::Path;
use std::sync::OnceLock;

pub fn is_valid_uuid(s: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$")
            .expect("re")
    })
    .is_match(s.trim())
}

pub fn is_valid_batch_id(s: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^\d{8}-\d{6}-[a-z0-9]{4}$").expect("re"))
        .is_match(s.trim())
}

fn clean_text(value: &str, max: usize) -> String {
    let mut collapsed = String::with_capacity(value.len().min(max));
    let mut last_space = true;
    for ch in value.chars() {
        let code = ch as u32;
        let is_ctrl = code <= 0x1f || (0x7f..=0x9f).contains(&code);
        if is_ctrl || ch.is_whitespace() {
            if !last_space {
                collapsed.push(' ');
                last_space = true;
            }
        } else {
            collapsed.push(ch);
            last_space = false;
        }
    }
    collapsed.trim().chars().take(max).collect()
}

fn val_str<'a>(obj: &'a Map<String, Value>, key: &str) -> Option<&'a str> {
    obj.get(key).and_then(Value::as_str)
}

fn fmt_count(value: Option<&Value>) -> String {
    match value {
        None | Some(Value::Null) => "unknown".to_string(),
        Some(Value::String(s)) if s == "unknown" => "unknown".to_string(),
        Some(Value::Number(n)) => {
            if let Some(u) = n.as_u64() {
                u.to_string()
            } else {
                clean_text(&n.to_string(), 32)
            }
        }
        Some(Value::String(s)) => clean_text(s, 32),
        Some(other) => clean_text(&other.to_string(), 32),
    }
}

const SCHEMA_VERSION: &str = "pdd-runtime.check-reconciliation.v1";
const DEFAULT_UNKNOWN_ACTION: &str = "Retained evidence is unavailable, incomplete, or contradictory. Retain unknown usage and keep the retry block; do not replay the original request or release its reservation automatically.";

fn is_valid_state(s: &str) -> bool {
    matches!(
        s,
        "queued" | "running" | "passed" | "failed" | "refused" | "unknown"
    )
}

fn is_terminal_state(s: &str) -> bool {
    matches!(s, "passed" | "failed" | "refused" | "unknown")
}

fn is_valid_dispatch(s: &str) -> bool {
    matches!(
        s,
        "not_started" | "dispatched" | "unproved" | "contradictory"
    )
}

fn is_valid_accounting(s: &str) -> bool {
    matches!(s, "complete_zero" | "complete_dispatched" | "unknown")
}

fn is_valid_report_status(s: &str) -> bool {
    matches!(s, "present" | "missing" | "invalid" | "expired")
}

fn is_valid_report_dispatch(s: &str) -> bool {
    matches!(s, "not_started" | "started" | "completed" | "unknown")
}

fn is_valid_prepared_status(s: &str) -> bool {
    matches!(s, "valid" | "absent" | "invalid")
}

fn is_valid_ledger_status(s: &str) -> bool {
    matches!(s, "trusted" | "absent" | "untrusted")
}

fn is_valid_provision_phase(v: Option<&Value>) -> bool {
    match v {
        None | Some(Value::Null) => true,
        Some(Value::String(s)) => matches!(
            s.as_str(),
            "never_provisioned" | "provisioning" | "dispatched" | "invalid"
        ),
        _ => false,
    }
}

fn is_valid_custody(v: Option<&Value>) -> bool {
    match v {
        None | Some(Value::Null) => true,
        Some(Value::String(s)) => matches!(s.as_str(), "protected" | "invalid"),
        _ => false,
    }
}

fn bounded_str(value: Option<&Value>, max: usize) -> Option<String> {
    let s = value.and_then(Value::as_str)?;
    if !s.is_empty() && s.len() <= max {
        Some(s.to_string())
    } else {
        None
    }
}

fn safe_code(value: Option<&Value>) -> Option<String> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"^[a-z0-9][a-z0-9._:-]{0,95}$").expect("re"));
    let s = value.and_then(Value::as_str)?;
    re.is_match(s).then(|| s.to_string())
}

fn safe_code_list(value: Option<&Value>) -> Option<Vec<String>> {
    let arr = value.and_then(Value::as_array)?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        out.push(safe_code(Some(item))?);
    }
    Some(out)
}

fn safe_source_list(value: Option<&Value>) -> Vec<String> {
    let Some(arr) = value.and_then(Value::as_array) else {
        return Vec::new();
    };
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(s) = item.as_str() else {
            return Vec::new();
        };
        if s.is_empty() || s.len() > 64 || s.contains('/') || s.contains('\\') {
            return Vec::new();
        }
        out.push(s.to_string());
    }
    out
}

fn non_neg_int(value: Option<&Value>) -> Option<u64> {
    let n = value.and_then(Value::as_u64)?;
    (n <= 9_007_199_254_740_991).then_some(n)
}

fn unknown_projection(
    request_id: &str,
    http_status: u16,
    error_code: &str,
    contradiction: Option<&str>,
    safe_next_action: &str,
    body: Option<&Value>,
) -> Value {
    let obj = body.and_then(Value::as_object);
    let disp = obj
        .and_then(|o| o.get("disposition"))
        .and_then(Value::as_object);
    let prov = obj
        .and_then(|o| o.get("provenance"))
        .and_then(Value::as_object);
    let ev = obj
        .and_then(|o| o.get("evidence"))
        .and_then(Value::as_object);
    let acct = obj
        .and_then(|o| o.get("accounting"))
        .and_then(Value::as_object);
    let dispatch = obj
        .and_then(|o| o.get("dispatch"))
        .and_then(Value::as_object);

    let state = disp
        .and_then(|d| val_str(d, "state"))
        .filter(|s| is_valid_state(s))
        .unwrap_or("unknown");
    let verdict = disp
        .and_then(|d| val_str(d, "verdict"))
        .filter(|s| is_terminal_state(s));

    let mut contradictions =
        safe_code_list(ev.and_then(|e| e.get("contradictions"))).unwrap_or_default();
    if let Some(c) = contradiction {
        if !contradictions.iter().any(|existing| existing == c) {
            contradictions.push(c.to_string());
        }
    }

    let dispatch_status = match dispatch
        .and_then(|d| val_str(d, "status"))
        .filter(|s| is_valid_dispatch(s))
    {
        Some("dispatched") => "dispatched",
        Some("contradictory") => "contradictory",
        _ => "unproved",
    };
    let dispatch_proven = dispatch.and_then(|d| val_str(d, "status")) == Some("dispatched")
        && dispatch
            .and_then(|d| d.get("proven"))
            .and_then(Value::as_bool)
            == Some(true);

    let known_calls = acct
        .and_then(|a| non_neg_int(a.get("known_calls")))
        .filter(|&n| n > 0)
        .map(|n| Value::Number(serde_json::Number::from(n)))
        .unwrap_or(Value::Null);
    let unknown_calls = acct
        .and_then(|a| non_neg_int(a.get("unknown_calls")))
        .filter(|&n| n > 0)
        .map(|n| Value::Number(serde_json::Number::from(n)))
        .unwrap_or_else(|| Value::String("unknown".to_string()));
    let cap = acct
        .and_then(|a| non_neg_int(a.get("cap")))
        .map(|n| Value::Number(serde_json::Number::from(n)))
        .unwrap_or(Value::Null);

    let report_status = ev
        .and_then(|e| val_str(e, "report_status"))
        .filter(|s| is_valid_report_status(s))
        .unwrap_or(if http_status == 410 {
            "expired"
        } else {
            "missing"
        });
    let report_dispatch = ev
        .and_then(|e| val_str(e, "report_dispatch"))
        .filter(|s| is_valid_report_dispatch(s))
        .map(|s| Value::String(s.to_string()))
        .unwrap_or(Value::Null);
    let report_acct_complete = ev
        .and_then(|e| e.get("report_accounting_complete"))
        .and_then(Value::as_bool)
        .map(Value::Bool)
        .unwrap_or(Value::Null);
    let prepared_status = ev
        .and_then(|e| val_str(e, "prepared_receipt_status"))
        .filter(|s| is_valid_prepared_status(s))
        .unwrap_or("absent");
    let provision_phase = ev
        .and_then(|e| e.get("provision_phase"))
        .filter(|v| is_valid_provision_phase(Some(v)))
        .cloned()
        .unwrap_or(Value::Null);
    let custody = ev
        .and_then(|e| e.get("accounting_custody"))
        .filter(|v| is_valid_custody(Some(v)))
        .cloned()
        .unwrap_or(Value::Null);
    let ledger_status = ev
        .and_then(|e| val_str(e, "call_ledger_status"))
        .filter(|s| is_valid_ledger_status(s))
        .unwrap_or("absent");
    let ledger_started = ev
        .and_then(|e| e.get("call_ledger_started"))
        .and_then(Value::as_bool)
        .map(Value::Bool)
        .unwrap_or(Value::Null);

    let next_action = if safe_next_action.is_empty() {
        DEFAULT_UNKNOWN_ACTION
    } else {
        safe_next_action
    };

    serde_json::json!({
        "schema_version": SCHEMA_VERSION,
        "read_only": true,
        "available": false,
        "http_status": http_status,
        "error_code": error_code,
        "request_id": request_id,
        "job_id": obj.and_then(|o| bounded_str(o.get("job_id"), 36)),
        "command": "check",
        "disposition": {
            "state": state,
            "verdict": verdict,
            "terminal": is_terminal_state(state),
            "refusal_code": disp.and_then(|d| safe_code(d.get("refusal_code"))),
            "created_at": disp.and_then(|d| bounded_str(d.get("created_at"), 64)),
            "finished_at": disp.and_then(|d| bounded_str(d.get("finished_at"), 64)),
            "expired": http_status == 410 || disp.and_then(|d| d.get("expired")).and_then(Value::as_bool) == Some(true),
            "purged": disp.and_then(|d| d.get("purged")).and_then(Value::as_bool) == Some(true)
        },
        "dispatch": {
            "status": dispatch_status,
            "proven": dispatch_proven
        },
        "accounting": {
            "status": "unknown",
            "accounting_complete": false,
            "calls": "unknown",
            "known_calls": known_calls,
            "unknown_calls": unknown_calls,
            "cap": cap
        },
        "retry": {
            "blocked": true,
            "safe_next_action": next_action
        },
        "evidence": {
            "proof_basis": [],
            "contradictions": contradictions,
            "ledger_row_present": ev.and_then(|e| e.get("ledger_row_present")).and_then(Value::as_bool) == Some(true),
            "report_status": report_status,
            "report_dispatch": report_dispatch,
            "report_accounting_complete": report_acct_complete,
            "prepared_receipt_status": prepared_status,
            "provision_phase": provision_phase,
            "accounting_custody": custody,
            "call_records_count": ev.and_then(|e| non_neg_int(e.get("call_records_count"))).unwrap_or(0),
            "call_ledger_status": ledger_status,
            "call_ledger_started": ledger_started,
            "call_ledger_counts": Value::Null
        },
        "provenance": {
            "source_sha256": prov.and_then(|p| bounded_str(p.get("source_sha256"), 64)),
            "server_commit": prov.and_then(|p| bounded_str(p.get("server_commit"), 128)),
            "engine_sha": prov.and_then(|p| bounded_str(p.get("engine_sha"), 128)),
            "sources_consulted": safe_source_list(prov.and_then(|p| p.get("sources_consulted")))
        }
    })
}

/// Normalize & fail-closed validate a CHECK reconciliation HTTP response.
/// Strict port of `runtime-check-reconcile.mjs::projectCheckReconciliation`.
pub fn project_check_reconciliation(
    request_id: &str,
    http_status: u16,
    body: Option<&Value>,
) -> Value {
    let req_id = request_id.trim();
    if http_status == 404 {
        return unknown_projection(
            req_id,
            404,
            "run-not-found",
            Some("run-not-found"),
            &format!(
                "No CHECK request \"{req_id}\" was found for this owner. Retain unknown usage and keep the retry block; do not replay or release reservations automatically."
            ),
            None,
        );
    }

    if http_status == 410 {
        return unknown_projection(
            req_id,
            410,
            "result-expired",
            Some("evidence-expired"),
            &format!(
                "Retained evidence for CHECK \"{req_id}\" has expired. Retain unknown usage and keep the retry block; inspect a pre-expiry operator backup snapshot if available, and do not replay or release reservations automatically."
            ),
            body,
        );
    }

    let Some(obj) = (http_status == 200)
        .then(|| body.and_then(Value::as_object))
        .flatten()
    else {
        return unknown_projection(
            req_id,
            http_status,
            "reconciliation-unavailable",
            Some("reconciliation-unavailable"),
            &format!(
                "Reconciliation lookup for CHECK \"{req_id}\" is unavailable (HTTP {http_status}). Retain unknown usage and keep the retry block; do not replay or release reservations automatically."
            ),
            None,
        );
    };

    let job_id = bounded_str(obj.get("job_id"), 36);
    let disp = obj.get("disposition").and_then(Value::as_object);
    let dispatch = obj.get("dispatch").and_then(Value::as_object);
    let acct = obj.get("accounting").and_then(Value::as_object);
    let retry = obj.get("retry").and_then(Value::as_object);
    let ev = obj.get("evidence").and_then(Value::as_object);
    let prov = obj.get("provenance").and_then(Value::as_object);

    let base_valid = val_str(obj, "schema_version") == Some(SCHEMA_VERSION)
        && obj.get("read_only").and_then(Value::as_bool) == Some(true)
        && val_str(obj, "request_id") == Some(req_id)
        && val_str(obj, "command") == Some("check")
        && job_id.is_some()
        && disp.is_some_and(|d| {
            val_str(d, "state").is_some_and(is_valid_state)
                && d.get("terminal").and_then(Value::as_bool).is_some()
                && d.get("expired").and_then(Value::as_bool).is_some()
                && d.get("purged").and_then(Value::as_bool).is_some()
        })
        && dispatch.is_some_and(|d| {
            val_str(d, "status").is_some_and(is_valid_dispatch)
                && d.get("proven").and_then(Value::as_bool).is_some()
        })
        && acct.is_some_and(|a| {
            val_str(a, "status").is_some_and(is_valid_accounting)
                && a.get("accounting_complete")
                    .and_then(Value::as_bool)
                    .is_some()
        })
        && retry.is_some_and(|r| {
            r.get("blocked").and_then(Value::as_bool).is_some()
                && val_str(r, "safe_next_action").is_some_and(|s| !s.is_empty() && s.len() <= 512)
        })
        && ev.is_some_and(|e| {
            val_str(e, "report_status").is_some_and(is_valid_report_status)
                && val_str(e, "prepared_receipt_status").is_some_and(is_valid_prepared_status)
                && val_str(e, "call_ledger_status").is_some_and(is_valid_ledger_status)
                && is_valid_provision_phase(e.get("provision_phase"))
                && is_valid_custody(e.get("accounting_custody"))
                && non_neg_int(e.get("call_records_count")).is_some()
        })
        && prov.is_some();

    let proof_basis = if base_valid {
        safe_code_list(ev.and_then(|e| e.get("proof_basis")))
    } else {
        None
    };
    let contradictions = if base_valid {
        safe_code_list(ev.and_then(|e| e.get("contradictions")))
    } else {
        None
    };

    if !base_valid || proof_basis.is_none() || contradictions.is_none() {
        return unknown_projection(
            req_id,
            http_status,
            "contradictory-reconciliation",
            Some("invalid-reconciliation-payload"),
            DEFAULT_UNKNOWN_ACTION,
            body,
        );
    }

    let job_id = job_id.expect("checked");
    let disp = disp.expect("checked");
    let dispatch = dispatch.expect("checked");
    let acct = acct.expect("checked");
    let retry = retry.expect("checked");
    let ev = ev.expect("checked");
    let prov = prov.expect("checked");
    let proof_basis = proof_basis.expect("checked");
    let contradictions = contradictions.expect("checked");

    let ledger_counts = match ev.get("call_ledger_counts") {
        None | Some(Value::Null) => Value::Null,
        Some(Value::Object(lc)) => {
            match (
                non_neg_int(lc.get("known")),
                non_neg_int(lc.get("unknown")),
                non_neg_int(lc.get("unused")),
            ) {
                (Some(known), Some(unknown), Some(unused)) => {
                    serde_json::json!({ "known": known, "unknown": unknown, "unused": unused })
                }
                _ => {
                    return unknown_projection(
                        req_id,
                        http_status,
                        "contradictory-reconciliation",
                        Some("invalid-reconciliation-payload"),
                        DEFAULT_UNKNOWN_ACTION,
                        body,
                    );
                }
            }
        }
        _ => {
            return unknown_projection(
                req_id,
                http_status,
                "contradictory-reconciliation",
                Some("invalid-reconciliation-payload"),
                DEFAULT_UNKNOWN_ACTION,
                body,
            );
        }
    };

    let disp_state = val_str(disp, "state").expect("checked");
    let disp_terminal = disp
        .get("terminal")
        .and_then(Value::as_bool)
        .expect("checked");
    let disp_expired = disp
        .get("expired")
        .and_then(Value::as_bool)
        .expect("checked");
    let disp_purged = disp
        .get("purged")
        .and_then(Value::as_bool)
        .expect("checked");
    let dispatch_status = val_str(dispatch, "status").expect("checked");
    let dispatch_proven = dispatch
        .get("proven")
        .and_then(Value::as_bool)
        .expect("checked");
    let acct_status = val_str(acct, "status").expect("checked");
    let acct_complete = acct
        .get("accounting_complete")
        .and_then(Value::as_bool)
        .expect("checked");
    let retry_blocked = retry
        .get("blocked")
        .and_then(Value::as_bool)
        .expect("checked");
    let safe_next_action = val_str(retry, "safe_next_action").expect("checked");
    let call_records_count = non_neg_int(ev.get("call_records_count")).expect("checked");

    if acct_status == "complete_zero" {
        let valid_zero = (disp_state == "refused" || (disp_state == "passed" && retry_blocked))
            && disp_terminal
            && !disp_expired
            && !disp_purged
            && dispatch_status == "not_started"
            && dispatch_proven
            && acct_complete
            && non_neg_int(acct.get("calls")) == Some(0)
            && non_neg_int(acct.get("known_calls")) == Some(0)
            && non_neg_int(acct.get("unknown_calls")) == Some(0)
            && call_records_count == 0
            && !proof_basis.is_empty()
            && contradictions.is_empty();
        if !valid_zero {
            return unknown_projection(
                req_id,
                http_status,
                "contradictory-reconciliation",
                Some("unproved-complete-zero"),
                DEFAULT_UNKNOWN_ACTION,
                body,
            );
        }
    } else if acct_status == "complete_dispatched" {
        let calls_int = non_neg_int(acct.get("calls"));
        let valid_dispatched = disp_terminal
            && !disp_expired
            && !disp_purged
            && dispatch_status == "dispatched"
            && dispatch_proven
            && acct_complete
            && calls_int.is_some()
            && non_neg_int(acct.get("known_calls")) == calls_int
            && non_neg_int(acct.get("unknown_calls")) == Some(0)
            && retry_blocked
            && !proof_basis.is_empty()
            && contradictions.is_empty();
        if !valid_dispatched {
            return unknown_projection(
                req_id,
                http_status,
                "contradictory-reconciliation",
                Some("unproved-dispatched-accounting"),
                DEFAULT_UNKNOWN_ACTION,
                body,
            );
        }
    } else {
        // Unknown accounting must always keep accounting_complete=false, calls="unknown", retry.blocked=true,
        // and reject not_started with positive known_calls.
        let calls_is_unknown = acct.get("calls").and_then(Value::as_str) == Some("unknown");
        if acct_complete || !calls_is_unknown || !retry_blocked {
            return unknown_projection(
                req_id,
                http_status,
                "contradictory-reconciliation",
                Some("contradictory-unknown-accounting"),
                DEFAULT_UNKNOWN_ACTION,
                body,
            );
        }
        if dispatch_status == "not_started"
            && non_neg_int(acct.get("known_calls")).is_some_and(|n| n > 0)
        {
            return unknown_projection(
                req_id,
                http_status,
                "contradictory-reconciliation",
                Some("not-started-with-known-calls"),
                DEFAULT_UNKNOWN_ACTION,
                body,
            );
        }
    }

    let known_calls_out = non_neg_int(acct.get("known_calls"))
        .map(|n| Value::Number(serde_json::Number::from(n)))
        .unwrap_or(Value::Null);
    let unknown_calls_out = non_neg_int(acct.get("unknown_calls"))
        .map(|n| Value::Number(serde_json::Number::from(n)))
        .unwrap_or_else(|| Value::String("unknown".to_string()));
    let cap_out = non_neg_int(acct.get("cap"))
        .map(|n| Value::Number(serde_json::Number::from(n)))
        .unwrap_or(Value::Null);
    let calls_out = acct
        .get("calls")
        .cloned()
        .unwrap_or_else(|| Value::String("unknown".to_string()));

    serde_json::json!({
        "schema_version": SCHEMA_VERSION,
        "read_only": true,
        "available": true,
        "http_status": 200,
        "error_code": Value::Null,
        "request_id": req_id,
        "job_id": job_id,
        "command": "check",
        "disposition": {
            "state": disp_state,
            "verdict": val_str(disp, "verdict").filter(|s| is_terminal_state(s)),
            "terminal": disp_terminal,
            "refusal_code": safe_code(disp.get("refusal_code")),
            "created_at": bounded_str(disp.get("created_at"), 64),
            "finished_at": bounded_str(disp.get("finished_at"), 64),
            "expired": disp_expired,
            "purged": disp_purged
        },
        "dispatch": {
            "status": dispatch_status,
            "proven": dispatch_proven
        },
        "accounting": {
            "status": acct_status,
            "accounting_complete": acct_complete,
            "calls": calls_out,
            "known_calls": known_calls_out,
            "unknown_calls": unknown_calls_out,
            "cap": cap_out
        },
        "retry": {
            "blocked": retry_blocked,
            "safe_next_action": safe_next_action
        },
        "evidence": {
            "proof_basis": proof_basis,
            "contradictions": contradictions,
            "ledger_row_present": ev.get("ledger_row_present").and_then(Value::as_bool) == Some(true),
            "report_status": val_str(ev, "report_status").expect("checked"),
            "report_dispatch": val_str(ev, "report_dispatch").filter(|s| is_valid_report_dispatch(s)),
            "report_accounting_complete": ev.get("report_accounting_complete").and_then(Value::as_bool),
            "prepared_receipt_status": val_str(ev, "prepared_receipt_status").expect("checked"),
            "provision_phase": ev.get("provision_phase").cloned().unwrap_or(Value::Null),
            "accounting_custody": ev.get("accounting_custody").cloned().unwrap_or(Value::Null),
            "call_records_count": call_records_count,
            "call_ledger_status": val_str(ev, "call_ledger_status").expect("checked"),
            "call_ledger_started": ev.get("call_ledger_started").and_then(Value::as_bool),
            "call_ledger_counts": ledger_counts
        },
        "provenance": {
            "source_sha256": bounded_str(prov.get("source_sha256"), 64),
            "server_commit": bounded_str(prov.get("server_commit"), 128),
            "engine_sha": bounded_str(prov.get("engine_sha"), 128),
            "sources_consulted": safe_source_list(prov.get("sources_consulted"))
        }
    })
}

/// Perform read-only `GET /v1/runs/<request_id>/reconciliation`. Never sends any POST.
pub fn reconcile_check_receipt(
    client: &RuntimeClient,
    request_id: &str,
) -> Result<Value, RuntimeHttpError> {
    if !is_valid_uuid(request_id) {
        return Err(RuntimeHttpError::new(
            2,
            "invalid-request-id",
            format!(
                "Invalid CHECK request UUID \"{}\". Pass the original external request UUID.",
                clean_text(request_id, 64)
            ),
        ));
    }
    let reply = client.get_reconciliation(request_id)?;
    if reply.status() == 405 || reply.status() == 501 {
        return Err(RuntimeHttpError::new(
            5,
            "reconciliation-unsupported",
            "This interpreter server does not support CHECK receipt reconciliation.",
        ));
    }
    Ok(project_check_reconciliation(
        request_id,
        reply.status(),
        reply.json(),
    ))
}

pub(crate) fn is_unresolved_state(state: &str, accounting_complete: Option<bool>) -> bool {
    matches!(state, "unknown" | "waiting" | "sent" | "queued" | "running")
        || accounting_complete == Some(false)
}

pub fn reconcile_check_batch(
    client: &RuntimeClient,
    state_dir: &Path,
    batch_id: &str,
) -> Result<Value, RuntimeHttpError> {
    if !is_valid_batch_id(batch_id) {
        return Err(RuntimeHttpError::new(
            2,
            "invalid-batch-id",
            format!(
                "Invalid local batch ID \"{}\". Pass a batch ID like 20261107-182617-8r61.",
                clean_text(batch_id, 64)
            ),
        ));
    }
    let mut record = load_batch(state_dir, batch_id)
        .map_err(|msg| RuntimeHttpError::new(2, "invalid-batch-id", msg))?;

    let mut settled_count = 0u64;
    let mut terminated_count = 0u64;
    let mut expired_count = 0u64;
    let mut cleared_count = 0u64;
    let mut remaining_unresolved_count = 0u64;
    let mut row_reports: Vec<Value> = Vec::new();
    let mut modified = false;

    for row in &mut record.rows {
        if !is_unresolved_state(&row.state, row.accounting_complete) {
            continue;
        }
        let Some(req_id) = row.request_ids.last().cloned() else {
            remaining_unresolved_count += 1;
            row_reports.push(serde_json::json!({
                "test": row.test,
                "status": "unresolved",
                "calls": row.calls.clone().unwrap_or(Value::String("unknown".to_string())),
                "cleared": false,
                "reason": "no recorded request ID"
            }));
            continue;
        };
        let rec = reconcile_check_receipt(client, &req_id)?;
        let http_status = rec.get("http_status").and_then(Value::as_u64).unwrap_or(0);
        let available = rec
            .get("available")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let disp = rec.get("disposition").and_then(Value::as_object);
        let disp_state = disp.and_then(|d| val_str(d, "state")).unwrap_or("unknown");
        let disp_terminal = disp
            .and_then(|d| d.get("terminal"))
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let expired = disp
            .and_then(|d| d.get("expired"))
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let purged = disp
            .and_then(|d| d.get("purged"))
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let refusal_code = disp.and_then(|d| val_str(d, "refusal_code"));
        let acct = rec.get("accounting").and_then(Value::as_object);
        let acct_status = acct.and_then(|a| val_str(a, "status")).unwrap_or("unknown");
        let calls = acct
            .and_then(|a| a.get("calls"))
            .cloned()
            .unwrap_or(Value::String("unknown".to_string()));
        let complete = acct
            .and_then(|a| a.get("accounting_complete"))
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let reconciled_at = crate::client::auth::now_epoch_ms();

        // Settle completed runs (complete_zero and complete_dispatched) regardless of retry.blocked!
        // Live runtime.promptdriven.ai ALWAYS sets retry.blocked=true on settled terminal runs.
        let (status, cleared, row_acct_complete, row_calls, reason) = if available
            && complete
            && acct_status == "complete_zero"
        {
            settled_count += 1;
            cleared_count += 1;
            row.state = disp_state.to_string();
            row.recovery_state = Some(disp_state.to_string());
            row.calls = Some(Value::Number(serde_json::Number::from(0)));
            row.accounting_complete = Some(true);
            row.reason_code = refusal_code.map(String::from);
            row.reservation_reconciled = Some(serde_json::json!({
                "cleared": true,
                "status": "settled",
                "source": "server-reconciliation",
                "at": reconciled_at,
                "request_ids": [req_id],
                "calls": 0
            }));
            modified = true;
            (
                "settled",
                true,
                true,
                Value::Number(serde_json::Number::from(0)),
                "Authoritative server reconciliation confirmed 0 calls and no dispatch."
                    .to_string(),
            )
        } else if available && complete && acct_status == "complete_dispatched" {
            let known_calls = acct
                .and_then(|a| a.get("known_calls"))
                .and_then(Value::as_u64)
                .unwrap_or_else(|| calls.as_u64().unwrap_or(0));
            let calls_val = Value::Number(serde_json::Number::from(known_calls));
            settled_count += 1;
            cleared_count += 1;
            row.state = disp_state.to_string();
            row.recovery_state = Some(disp_state.to_string());
            row.calls = Some(calls_val.clone());
            row.accounting_complete = Some(true);
            row.reason_code = refusal_code.map(String::from);
            row.reservation_reconciled = Some(serde_json::json!({
                "cleared": true,
                "status": "settled",
                "source": "server-reconciliation",
                "at": reconciled_at,
                "request_ids": [req_id],
                "calls": known_calls
            }));
            modified = true;
            (
                "settled",
                true,
                true,
                calls_val,
                format!(
                    "Authoritative server reconciliation confirmed terminal {disp_state} ({known_calls} calls)."
                ),
            )
        } else if http_status == 410 || expired || purged {
            // Expired receipts retain honest unknown accounting (accounting_complete: false) and clear stale reservation.
            expired_count += 1;
            cleared_count += 1;
            row.reason_code = Some("result-expired".to_string());
            row.accounting_complete = Some(false);
            row.reservation_reconciled = Some(serde_json::json!({
                "cleared": true,
                "status": "expired",
                "source": "server-reconciliation",
                "at": reconciled_at,
                "request_ids": [req_id]
            }));
            modified = true;
            let retained_calls = row
                .calls
                .clone()
                .unwrap_or_else(|| Value::String("unknown".to_string()));
            (
                "expired",
                true,
                false,
                retained_calls,
                "Hosted run evidence has expired on the server; historical unknown usage retained."
                    .to_string(),
            )
        } else if available && disp_terminal {
            terminated_count += 1;
            cleared_count += 1;
            row.accounting_complete = Some(false);
            row.reason_code = refusal_code.map(String::from);
            row.reservation_reconciled = Some(serde_json::json!({
                "cleared": true,
                "status": "terminated",
                "source": "server-reconciliation",
                "at": reconciled_at,
                "request_ids": [req_id]
            }));
            modified = true;
            let retained_calls = row
                .calls
                .clone()
                .unwrap_or_else(|| Value::String("unknown".to_string()));
            (
                "terminated",
                true,
                false,
                retained_calls,
                format!("Hosted run terminated ({disp_state}); historical unknown usage retained."),
            )
        } else {
            remaining_unresolved_count += 1;
            let why = rec
                .get("retry")
                .and_then(|r| r.get("safe_next_action"))
                .and_then(Value::as_str)
                .unwrap_or("reservation still unresolved")
                .to_string();
            ("unresolved", false, false, calls, why)
        };

        row_reports.push(serde_json::json!({
            "test": row.test,
            "request_id": req_id,
            "status": status,
            "calls": row_calls,
            "accounting_complete": row_acct_complete,
            "cleared": cleared,
            "reason": reason
        }));
    }

    if modified {
        let _ = save_batch(state_dir, &record);
    }

    let batch_status = if row_reports.is_empty() {
        "already-resolved"
    } else if remaining_unresolved_count == 0 {
        "reconciled"
    } else {
        "partial"
    };

    let active_count = row_reports
        .iter()
        .filter(|r| r.get("status").and_then(Value::as_str) == Some("active"))
        .count() as u64;
    let unavailable_count = row_reports
        .iter()
        .filter(|r| {
            matches!(
                r.get("status").and_then(Value::as_str),
                Some("unresolved" | "unavailable")
            )
        })
        .count() as u64;
    Ok(serde_json::json!({
        "schema_version": "pdd-runtime.batch-reconciliation.v1",
        "batch": batch_id,
        "repo": record.root,
        "reconciled_at": now_iso_utc(),
        "ttl_hours": default_reconcile_ttl_hours(),
        "status": batch_status,
        "active_count": active_count,
        "settled_count": settled_count,
        "terminated_count": terminated_count,
        "expired_count": expired_count,
        "unavailable_count": unavailable_count,
        "cleared_count": cleared_count,
        "remaining_unresolved_count": remaining_unresolved_count,
        "rows": row_reports
    }))
}

pub fn reconcile_stale_reservations(
    client: &RuntimeClient,
    state_dir: &Path,
    real_root: &Path,
) -> Result<Value, RuntimeHttpError> {
    let batches = list_repo_batches(state_dir, real_root);
    let mut inspected = 0u64;
    let mut total_cleared = 0u64;
    let mut total_remaining = 0u64;
    let mut reports = Vec::new();

    for b in batches {
        let has_unresolved = b
            .rows
            .iter()
            .any(|r| is_unresolved_state(&r.state, r.accounting_complete));
        if !has_unresolved {
            continue;
        }
        inspected += 1;
        match reconcile_check_batch(client, state_dir, &b.batch) {
            Ok(rep) => {
                let cleared = rep
                    .get("cleared_count")
                    .and_then(Value::as_u64)
                    .unwrap_or(0);
                let rem = rep
                    .get("remaining_unresolved_count")
                    .and_then(Value::as_u64)
                    .unwrap_or(0);
                total_cleared += cleared;
                total_remaining += rem;
                reports.push(rep);
            }
            Err(err) => {
                total_remaining += 1;
                reports.push(serde_json::json!({
                    "batch": b.batch,
                    "status": "error",
                    "cleared_count": 0,
                    "remaining_unresolved_count": 1,
                    "reason": err.message()
                }));
            }
        }
    }

    let batches_cleared = reports
        .iter()
        .filter(|r| r.get("cleared_count").and_then(Value::as_u64).unwrap_or(0) > 0)
        .count() as u64;
    Ok(serde_json::json!({
        "schema_version": "pdd-runtime.stale-reconciliation.v1",
        "repo": real_root.to_string_lossy(),
        "reconciled_at": now_iso_utc(),
        "ttl_hours": default_reconcile_ttl_hours(),
        "batches_inspected": inspected,
        "batches_cleared": batches_cleared,
        "cleared_count": total_cleared,
        "remaining_unresolved_count": total_remaining,
        "batches": reports
    }))
}

pub fn format_check_reconciliation(record: &Value) -> String {
    let Some(obj) = record.as_object() else {
        return "CHECK reconciliation: unavailable (malformed response).".to_string();
    };
    let req_id = clean_text(val_str(obj, "request_id").unwrap_or("unknown"), 64);
    let http_status = obj.get("http_status").and_then(Value::as_u64).unwrap_or(0);
    let disp = obj.get("disposition").and_then(Value::as_object);
    let dispatch = obj.get("dispatch").and_then(Value::as_object);
    let acct = obj.get("accounting").and_then(Value::as_object);
    let retry = obj.get("retry").and_then(Value::as_object);
    let ev = obj.get("evidence").and_then(Value::as_object);
    let prov = obj.get("provenance").and_then(Value::as_object);

    let mut lines = vec![format!(
        "CHECK reconciliation {req_id} (read-only; HTTP {http_status})"
    )];

    let disp_state = disp.and_then(|d| val_str(d, "state")).unwrap_or("unknown");
    let mut disp_parts = vec![format!("state={}", clean_text(disp_state, 64))];
    if let Some(v) = disp.and_then(|d| val_str(d, "verdict")) {
        if v != disp_state {
            disp_parts.push(format!("verdict={}", clean_text(v, 64)));
        }
    }
    if let Some(rc) = disp.and_then(|d| val_str(d, "refusal_code")) {
        if !rc.is_empty() {
            disp_parts.push(format!("refusal={}", clean_text(rc, 96)));
        }
    }
    if disp.and_then(|d| d.get("expired")).and_then(Value::as_bool) == Some(true) {
        disp_parts.push("expired=yes".to_string());
    }
    if disp.and_then(|d| d.get("purged")).and_then(Value::as_bool) == Some(true) {
        disp_parts.push("purged=yes".to_string());
    }
    lines.push(format!("Disposition: {}", disp_parts.join(", ")));

    let d_status = dispatch
        .and_then(|d| val_str(d, "status"))
        .unwrap_or("unproved");
    let d_proven = dispatch
        .and_then(|d| d.get("proven"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    lines.push(format!(
        "Dispatch: {} ({})",
        clean_text(d_status, 64),
        if d_proven { "proven" } else { "unproved" }
    ));

    let acct_complete = acct
        .and_then(|a| a.get("accounting_complete"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let mut acct_parts = vec![
        format!("complete={}", if acct_complete { "yes" } else { "no" }),
        format!("calls={}", fmt_count(acct.and_then(|a| a.get("calls")))),
        format!(
            "known={}",
            fmt_count(acct.and_then(|a| a.get("known_calls")))
        ),
        format!(
            "unknown={}",
            fmt_count(acct.and_then(|a| a.get("unknown_calls")))
        ),
    ];
    if let Some(cap) = acct.and_then(|a| a.get("cap")).and_then(Value::as_u64) {
        acct_parts.push(format!("cap={cap}"));
    }
    let acct_status = acct.and_then(|a| val_str(a, "status")).unwrap_or("unknown");
    lines.push(format!(
        "Accounting: {} ({})",
        clean_text(acct_status, 64),
        acct_parts.join(", ")
    ));

    let blocked = retry
        .and_then(|r| r.get("blocked"))
        .and_then(Value::as_bool)
        .unwrap_or(true);
    lines.push(format!(
        "Retry blocked: {}",
        if blocked { "yes" } else { "no" }
    ));
    if let Some(next) = retry.and_then(|r| val_str(r, "safe_next_action")) {
        if !next.is_empty() {
            lines.push(format!("Next: {}", clean_text(next, 512)));
        }
    }
    if let Some(ec) = val_str(obj, "error_code") {
        if !ec.is_empty() {
            lines.push(format!("Error: {}", clean_text(ec, 96)));
        }
    }
    if let Some(basis) = ev
        .and_then(|e| e.get("proof_basis"))
        .and_then(Value::as_array)
        .filter(|a| !a.is_empty())
    {
        let items: Vec<String> = basis
            .iter()
            .filter_map(Value::as_str)
            .map(|s| clean_text(s, 96))
            .collect();
        if !items.is_empty() {
            lines.push(format!("Proof basis: {}", items.join(", ")));
        }
    }
    if let Some(contras) = ev
        .and_then(|e| e.get("contradictions"))
        .and_then(Value::as_array)
        .filter(|a| !a.is_empty())
    {
        let items: Vec<String> = contras
            .iter()
            .filter_map(Value::as_str)
            .map(|s| clean_text(s, 96))
            .collect();
        if !items.is_empty() {
            lines.push(format!("Contradictions: {}", items.join(", ")));
        }
    }
    if let Some(p) = prov {
        let mut prov_parts = Vec::new();
        if let Some(s) = val_str(p, "source_sha256") {
            let c = clean_text(s, 64);
            prov_parts.push(format!("source={}", &c[..c.len().min(12)]));
        }
        if let Some(s) = val_str(p, "engine_sha") {
            let c = clean_text(s, 64);
            prov_parts.push(format!("engine={}", &c[..c.len().min(12)]));
        }
        let snapshot_commit = val_str(p, "snapshot_commit")
            .map(|s| clean_text(s, 64))
            .filter(|c| !c.is_empty())
            .or_else(|| {
                val_str(p, "server_commit")
                    .map(|s| clean_text(s, 64))
                    .filter(|c| !c.is_empty())
            });
        if let Some(c) = snapshot_commit {
            let prefix: String = c.chars().take(12).collect();
            prov_parts.push(format!("snapshot={prefix}"));
        }
        if let Some(srcs) = p
            .get("sources_consulted")
            .and_then(Value::as_array)
            .filter(|a| !a.is_empty())
        {
            let joined: Vec<String> = srcs
                .iter()
                .filter_map(Value::as_str)
                .map(|s| clean_text(s, 64))
                .collect();
            if !joined.is_empty() {
                prov_parts.push(format!("sources={}", joined.join(",")));
            }
        }
        if !prov_parts.is_empty() {
            lines.push(format!("Provenance: {}", prov_parts.join(", ")));
        }
    }
    lines.join("\n")
}

pub fn format_batch_reconciliation(record: &Value) -> String {
    let Some(obj) = record.as_object() else {
        return "Batch reconciliation: unavailable (malformed response).".to_string();
    };
    let batch = clean_text(val_str(obj, "batch").unwrap_or("unknown"), 64);
    let rows = obj
        .get("rows")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    if rows.is_empty() && val_str(obj, "status") == Some("already-resolved") {
        return format!("Batch {batch}: no unresolved prior reservations remain.");
    }
    let mut parts = Vec::new();
    if let Some(n) = obj
        .get("settled_count")
        .and_then(Value::as_u64)
        .filter(|&n| n > 0)
    {
        parts.push(format!("{n} settled"));
    }
    if let Some(n) = obj
        .get("terminated_count")
        .and_then(Value::as_u64)
        .filter(|&n| n > 0)
    {
        parts.push(format!("{n} terminated"));
    }
    if let Some(n) = obj
        .get("expired_count")
        .and_then(Value::as_u64)
        .filter(|&n| n > 0)
    {
        parts.push(format!("{n} expired"));
    }
    let breakdown = if parts.is_empty() {
        String::new()
    } else {
        format!(" ({})", parts.join(", "))
    };
    let cleared = obj
        .get("cleared_count")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let remaining = obj
        .get("remaining_unresolved_count")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let mut lines = vec![format!(
        "Reconciled batch {batch}: {cleared} cleared{breakdown}, {remaining} remaining unresolved."
    )];
    for row in rows {
        let Some(ro) = row.as_object() else {
            continue;
        };
        let test_name = clean_text(val_str(ro, "test").unwrap_or("-"), 160);
        let status = clean_text(val_str(ro, "status").unwrap_or("unknown"), 64);
        let calls = fmt_count(ro.get("calls"));
        let cleared_flag = if ro.get("cleared").and_then(Value::as_bool) == Some(true) {
            "yes"
        } else {
            "no"
        };
        let reason = clean_text(val_str(ro, "reason").unwrap_or(""), 240);
        let suffix = if reason.is_empty() {
            String::new()
        } else {
            format!(" — {reason}")
        };
        lines.push(format!(
            "  {test_name}: {status} (calls: {calls}; cleared: {cleared_flag}){suffix}"
        ));
    }
    lines.join("\n")
}

pub fn format_stale_reconciliation(record: &Value) -> String {
    let Some(obj) = record.as_object() else {
        return "Stale reservation reconciliation: unavailable (malformed response).".to_string();
    };
    let batches = obj
        .get("batches")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let inspected = obj
        .get("batches_inspected")
        .and_then(Value::as_u64)
        .unwrap_or(batches.len() as u64);
    if inspected == 0 {
        return "No unresolved prior reservations found for this repository.".to_string();
    }
    let cleared = obj
        .get("cleared_count")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let remaining = obj
        .get("remaining_unresolved_count")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let mut lines = vec![format!(
        "Reconciled {inspected} prior batch{}: {cleared} reservation{} cleared, {remaining} remaining unresolved.",
        if inspected == 1 { "" } else { "es" },
        if cleared == 1 { "" } else { "s" },
    )];
    for batch in batches {
        let Some(bo) = batch.as_object() else {
            continue;
        };
        let batch_id = clean_text(val_str(bo, "batch").unwrap_or("unknown"), 64);
        let status = clean_text(val_str(bo, "status").unwrap_or("unknown"), 64);
        if let Some(reason) = val_str(bo, "reason").filter(|s| !s.is_empty()) {
            lines.push(format!(
                "  {batch_id}: {status} — {}",
                clean_text(reason, 240)
            ));
        } else {
            let bc = bo.get("cleared_count").and_then(Value::as_u64).unwrap_or(0);
            let br = bo
                .get("remaining_unresolved_count")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            lines.push(format!(
                "  {batch_id}: {status} ({bc} cleared, {br} remaining)"
            ));
        }
    }
    lines.join("\n")
}

pub(crate) fn now_iso_utc() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    let h = rem / 3_600;
    let m = (rem % 3_600) / 60;
    let s = rem % 60;
    // Howard Hinnant civil_from_days algorithm (exact proleptic Gregorian UTC)
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let mo = if mp < 10 { mp + 3 } else { mp - 9 };
    let yr = if mo <= 2 { y + 1 } else { y };
    format!("{yr:04}-{mo:02}-{d:02}T{h:02}:{m:02}:{s:02}.000Z")
}

pub(crate) fn default_reconcile_ttl_hours() -> u64 {
    std::env::var("PDD_PRIOR_RESERVATION_TTL_HOURS")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
        .filter(|&h| h > 0)
        .unwrap_or(24)
}
