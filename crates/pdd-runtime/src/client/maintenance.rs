//! Maintenance wire-format parsing matching `@promptdriven/runtime-client@2.0.1`
//! (`GET /v1/capacity` real `HTTP 200 {"maintenance": {"until": "<future ISO>", ...}}`,
//! non-JSON 503, and mid-run `POST /v1/check|lint|try` 503 maintenance replies).

use super::{classify_http_access_error, CapacityInfo, HttpReply, RuntimeHttpError};
use pdd_infra::redact::redact_secrets;
use serde_json::{Map, Value};

#[derive(Debug, Clone)]
pub struct MaintenanceDetails {
    pub until: Option<String>,
    pub reason: Option<String>,
    pub retry_after_secs: Option<u64>,
}

impl MaintenanceDetails {
    /// Normalize to `{ "until": ..., "reason": ..., "retry_after": ... }` matching
    /// `@promptdriven/runtime-client@2.0.1` (`normalizeMaintenance` / `maintenanceFromReply`).
    pub fn to_json_value(&self) -> Value {
        let retry_after = self.effective_retry_after_secs();
        let until = self.until.clone().unwrap_or_else(|| {
            (chrono::Utc::now() + chrono::Duration::seconds(retry_after as i64))
                .to_rfc3339_opts(chrono::SecondsFormat::Millis, true)
        });
        serde_json::json!({
            "until": until,
            "reason": self.reason,
            "retry_after": retry_after,
        })
    }

    pub fn effective_retry_after_secs(&self) -> u64 {
        if let Some(secs) = self.retry_after_secs.filter(|&s| s > 0) {
            return secs.min(3600);
        }
        if let Some(until_dt) = self.until.as_deref().and_then(parse_iso_timestamp_utc) {
            let remaining = (until_dt - chrono::Utc::now()).num_seconds();
            if remaining > 0 {
                return (remaining as u64).clamp(5, 3600);
            }
        }
        5
    }
}

pub fn parse_iso_timestamp_utc(raw: &str) -> Option<chrono::DateTime<chrono::Utc>> {
    chrono::DateTime::parse_from_rfc3339(raw.trim())
        .ok()
        .map(|dt| dt.with_timezone(&chrono::Utc))
}

pub fn is_future_iso_timestamp(raw: &str, now: chrono::DateTime<chrono::Utc>) -> bool {
    parse_iso_timestamp_utc(raw).is_some_and(|dt| dt > now)
}

fn json_positive_u64(v: Option<&Value>) -> Option<u64> {
    v.and_then(|val| {
        val.as_u64().or_else(|| {
            val.as_f64()
                .filter(|f| f.is_finite() && *f > 0.0)
                .map(|f| f.ceil() as u64)
        })
    })
    .filter(|&n| n > 0)
}

fn extract_maintenance_fields_from_obj(
    obj: &Map<String, Value>,
    header_retry_after: Option<u64>,
) -> (Option<String>, Option<String>, Option<u64>) {
    let maint_obj = obj.get("maintenance").and_then(Value::as_object);
    let err_details = obj
        .get("error")
        .and_then(|e| e.get("details"))
        .and_then(Value::as_object);

    let until = obj
        .get("maintenance_until")
        .or_else(|| obj.get("until"))
        .or_else(|| maint_obj.and_then(|m| m.get("until")))
        .or_else(|| err_details.and_then(|d| d.get("until")))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|s| redact_secrets(s, &[]));

    let reason = maint_obj
        .and_then(|m| m.get("reason").or_else(|| m.get("message")))
        .or_else(|| err_details.and_then(|d| d.get("reason").or_else(|| d.get("message"))))
        .or_else(|| obj.get("reason"))
        .or_else(|| obj.get("message"))
        .or_else(|| obj.get("error").and_then(|e| e.get("message")))
        .and_then(Value::as_str)
        .map(|s| redact_secrets(s, &[]).trim().to_string())
        .filter(|s| !s.is_empty());

    let body_retry = json_positive_u64(maint_obj.and_then(|m| {
        m.get("retry_after")
            .or_else(|| m.get("retry_after_seconds"))
    }))
    .or_else(|| {
        json_positive_u64(err_details.and_then(|d| {
            d.get("retry_after")
                .or_else(|| d.get("retry_after_seconds"))
        }))
    })
    .or_else(|| {
        json_positive_u64(
            obj.get("retry_after")
                .or_else(|| obj.get("retry_after_seconds")),
        )
    });

    (until, reason, body_retry.or(header_retry_after))
}

fn non_html_503_reason(body: &str) -> Option<String> {
    let trimmed = body.trim();
    if trimmed.is_empty() || trimmed.starts_with('<') {
        return Some("Service temporarily unavailable (HTTP 503)".to_string());
    }
    let first = trimmed.lines().next().unwrap_or("").trim();
    let clean = redact_secrets(first, &[]);
    if clean.is_empty() {
        Some("Service temporarily unavailable (HTTP 503)".to_string())
    } else {
        Some(clean.chars().take(160).collect())
    }
}

/// Detect mid-run `POST /v1/check|lint|try` HTTP 503 maintenance replies matching
/// `@promptdriven/runtime-client@2.0.1` (`judgePost` lines 2573-2581) without risking
/// double-dispatch when execution accounting is uncertain (`job_created: true` or
/// `dispatch: "unknown"`).
pub fn extract_post_maintenance(reply: &HttpReply) -> Option<MaintenanceDetails> {
    if reply.status != 503 {
        return None;
    }
    if reply.json.is_none() {
        if reply.body_text.contains("The runtime opens soon.") {
            return None;
        }
        return Some(MaintenanceDetails {
            until: None,
            reason: non_html_503_reason(&reply.body_text),
            retry_after_secs: reply.retry_after_secs,
        });
    }
    let obj = reply.json()?.as_object()?;
    if obj.get("job_created").and_then(Value::as_bool) == Some(true)
        || obj.get("dispatch").and_then(Value::as_str) == Some("unknown")
    {
        return None;
    }
    let err_obj = obj.get("error").and_then(Value::as_object);
    let err_code = err_obj
        .and_then(|e| e.get("code"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let err_details = err_obj
        .and_then(|e| e.get("details"))
        .and_then(Value::as_object);
    if err_details
        .and_then(|d| d.get("retryable"))
        .and_then(Value::as_bool)
        == Some(false)
    {
        return None;
    }
    let maint_val = obj.get("maintenance");
    let maint_bool = maint_val.and_then(Value::as_bool) == Some(true);
    let maint_obj = maint_val.and_then(Value::as_object);
    let status_maint = obj.get("status").and_then(Value::as_str) == Some("maintenance");
    let (until, reason, retry_after_secs) =
        extract_maintenance_fields_from_obj(obj, reply.retry_after_secs);
    let now = chrono::Utc::now();
    let until_future = until
        .as_deref()
        .is_some_and(|u| is_future_iso_timestamp(u, now));
    let active_obj = maint_obj.is_some_and(|m| {
        m.get("active").and_then(Value::as_bool) == Some(true)
            || m.get("until")
                .and_then(Value::as_str)
                .is_some_and(|u| is_future_iso_timestamp(u, now))
            || (err_code == "maintenance")
            || status_maint
    });
    if err_code == "maintenance" || maint_bool || active_obj || status_maint || until_future {
        return Some(MaintenanceDetails {
            until,
            reason,
            retry_after_secs,
        });
    }
    None
}

/// Parse `GET /v1/capacity` matching `@promptdriven/runtime-client@2.0.1` (`runtime-client.mjs`
/// lines 1929-1939 and 2514-2516):
/// - Real interpreter returns `HTTP 200 {"maintenance": {"until": "<future ISO>", "reason": "...", "retry_after": ...}}`.
/// - Also supports `maintenance: true`, `maintenance.active: true`, JSON 503 maintenance, and non-JSON 503 maintenance.
pub fn parse_capacity_reply(
    reply: &HttpReply,
    login: &str,
    now: chrono::DateTime<chrono::Utc>,
) -> Result<Option<CapacityInfo>, RuntimeHttpError> {
    if reply.status == 404 || reply.status == 405 {
        return Ok(None);
    }
    if let Some(err) = classify_http_access_error(reply.status, reply.json(), login) {
        return Err(err);
    }
    let Some(obj) = reply.json().and_then(Value::as_object) else {
        if reply.status == 503 {
            if reply.body_text.contains("The runtime opens soon.") {
                return Err(RuntimeHttpError::new(
                    5,
                    "blocked",
                    "The runtime opens soon.",
                ));
            }
            return Ok(Some(CapacityInfo {
                ok: false,
                maintenance: true,
                maintenance_until: None,
                maintenance_reason: non_html_503_reason(&reply.body_text),
                engine_sha: None,
                features: Vec::new(),
                retry_after_secs: reply.retry_after_secs,
            }));
        }
        return Ok(None);
    };
    let features = obj
        .get("features")
        .and_then(Value::as_array)
        .map(|a| {
            a.iter()
                .filter_map(Value::as_str)
                .map(String::from)
                .collect()
        })
        .unwrap_or_default();
    let maint_obj = obj.get("maintenance").and_then(Value::as_object);
    let (maintenance_until, maintenance_reason, retry_after_secs) =
        extract_maintenance_fields_from_obj(obj, reply.retry_after_secs);
    let until_is_future = maintenance_until
        .as_deref()
        .is_some_and(|u| is_future_iso_timestamp(u, now));
    let explicit_bool_maint = obj.get("maintenance").and_then(Value::as_bool) == Some(true);
    let explicit_obj_active =
        maint_obj.and_then(|m| m.get("active").and_then(Value::as_bool)) == Some(true);
    let err_code = obj
        .get("error")
        .and_then(|e| e.get("code"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let status_is_maint = obj.get("status").and_then(Value::as_str) == Some("maintenance");
    let status_503_maint = reply.status == 503
        && (err_code == "maintenance"
            || status_is_maint
            || explicit_bool_maint
            || explicit_obj_active
            || maint_obj.is_some()
            || until_is_future
            || err_code.is_empty());
    let maintenance =
        explicit_bool_maint || explicit_obj_active || until_is_future || status_503_maint;
    let ok = if maintenance {
        false
    } else {
        obj.get("ok")
            .and_then(Value::as_bool)
            .unwrap_or(reply.status == 200)
    };
    Ok(Some(CapacityInfo {
        ok,
        maintenance,
        maintenance_until,
        maintenance_reason,
        engine_sha: obj
            .get("engine_sha")
            .and_then(Value::as_str)
            .map(String::from),
        features,
        retry_after_secs,
    }))
}

#[cfg(test)]
mod maintenance_tests {
    use super::*;
    use chrono::TimeZone;

    fn make_reply(
        status: u16,
        body: &str,
        json: Option<Value>,
        retry_after_secs: Option<u64>,
    ) -> HttpReply {
        HttpReply {
            status,
            content_type: if json.is_some() {
                "application/json".to_string()
            } else {
                "text/plain".to_string()
            },
            retry_after_secs,
            body_text: body.to_string(),
            json,
            recovery: None,
            retry_request_id: None,
        }
    }

    #[test]
    fn parses_real_interpreter_200_future_until_maintenance() {
        let now = chrono::Utc.with_ymd_and_hms(2026, 12, 2, 16, 0, 0).unwrap();
        let body = serde_json::json!({
            "maintenance": {
                "until": "2026-12-02T16:30:00Z",
                "reason": "Deploying interpreter update",
                "retry_after": 30
            },
            "features": ["lazy-interfaces", "blob-sync-v1"],
            "engine_sha": "abcdef123456"
        });
        let reply = make_reply(200, "", Some(body), None);
        let cap = parse_capacity_reply(&reply, "tester", now)
            .expect("ok")
            .expect("some");
        assert!(cap.maintenance);
        assert!(!cap.ok);
        assert_eq!(
            cap.maintenance_until.as_deref(),
            Some("2026-12-02T16:30:00Z")
        );
        assert_eq!(
            cap.maintenance_reason.as_deref(),
            Some("Deploying interpreter update")
        );
        assert_eq!(cap.retry_after_secs, Some(30));
    }

    #[test]
    fn ignores_past_until_maintenance_on_200() {
        let now = chrono::Utc.with_ymd_and_hms(2026, 12, 2, 16, 0, 0).unwrap();
        let body = serde_json::json!({
            "maintenance": {
                "until": "2026-12-02T15:00:00Z",
                "reason": "Completed deploy"
            },
            "features": ["lazy-interfaces"]
        });
        let reply = make_reply(200, "", Some(body), None);
        let cap = parse_capacity_reply(&reply, "tester", now)
            .expect("ok")
            .expect("some");
        assert!(!cap.maintenance);
        assert!(cap.ok);
    }

    #[test]
    fn detects_non_json_503_as_maintenance_and_gate_text_as_blocked() {
        let now = chrono::Utc.with_ymd_and_hms(2026, 12, 2, 16, 0, 0).unwrap();
        let reply = make_reply(503, "Upstream maintenance in progress", None, Some(15));
        let cap = parse_capacity_reply(&reply, "tester", now)
            .expect("ok")
            .expect("some");
        assert!(cap.maintenance);
        assert!(!cap.ok);
        assert_eq!(cap.retry_after_secs, Some(15));
        assert_eq!(
            cap.maintenance_reason.as_deref(),
            Some("Upstream maintenance in progress")
        );

        let gate = make_reply(503, "The runtime opens soon.", None, None);
        let err = parse_capacity_reply(&gate, "tester", now).unwrap_err();
        assert_eq!(err.exit_code(), 5);
        assert_eq!(err.message(), "The runtime opens soon.");
    }

    #[test]
    fn extract_post_maintenance_handles_503_and_respects_job_created_guard() {
        let safe = make_reply(
            503,
            "",
            Some(serde_json::json!({
                "state": "refused",
                "dispatch": "not_started",
                "job_created": false,
                "error": {
                    "code": "maintenance",
                    "message": "Deploying",
                    "details": {
                        "until": "2099-01-01T00:00:00Z",
                        "reason": "Mid-run deploy",
                        "retry_after": 25
                    }
                }
            })),
            None,
        );
        let details = extract_post_maintenance(&safe).expect("maintenance");
        assert_eq!(details.reason.as_deref(), Some("Mid-run deploy"));
        assert_eq!(details.retry_after_secs, Some(25));

        let unsafe_started = make_reply(
            503,
            "",
            Some(serde_json::json!({
                "job_created": true,
                "error": { "code": "maintenance" }
            })),
            None,
        );
        assert!(extract_post_maintenance(&unsafe_started).is_none());
    }
}
