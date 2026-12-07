//! Daily read-only 4-bucket Ladder-of-Fixes investigator
//! (`src/autopilot/investigator/investigator.mjs`).

use crate::core::funnel::DEFAULT_STANDUP_TIMEZONE;
use crate::core::tz::{local_date_parts, parse_calendar_date, parse_timestamp_ms, utc_ms_to_iso};
use crate::incidents::regressions::parse_flake_ledger;
use crate::incidents::reports::list_report_drafts;
use pdd_infra::fs_safe::{assert_safe_private_dir, write_atomic_private};
use pdd_infra::redact::redact_secrets;
use regex::Regex;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub const INVESTIGATOR_SCHEMA: &str = "pdd.autopilot.investigator.v1";
pub const INVESTIGATOR_MARKER_PREFIX: &str = "<!-- pdd:investigator:v1:";
pub const INVESTIGATOR_BUCKETS: &[&str] =
    &["orchestrator", "agent-quality", "environment", "real-hold"];
pub const LADDER_OF_FIXES: &[&str] = &[
    "architecture-api",
    "lint-checker",
    "runtime-proof",
    "skill-prose",
];

pub fn stuck_bucket_label(bucket: &str) -> &'static str {
    match bucket {
        "real-hold" => "repo/spec problem",
        "agent-quality" => "agent-quality",
        "orchestrator" => "pdd/harness bug",
        "environment" => "infra/quota/flake",
        _ => "unknown",
    }
}

pub fn ladder_rank(rung: &str) -> u8 {
    match rung {
        "architecture-api" => 1,
        "lint-checker" => 2,
        "runtime-proof" => 3,
        "skill-prose" => 4,
        _ => 9,
    }
}

pub fn defang_mentions(text: &str) -> String {
    static MENTION_RE: OnceLock<Regex> = OnceLock::new();
    let re = MENTION_RE
        .get_or_init(|| Regex::new(r"(^|[^\w/])@([a-zA-Z0-9][a-zA-Z0-9_-]{0,38})\b").expect("re"));
    let mut out = String::with_capacity(text.len());
    let mut in_code = false;
    let mut seg = String::new();

    let flush = |s: &str, out_buf: &mut String, was_after_code: bool| {
        let clean = s.replace('`', "'");
        let replaced = re.replace_all(&clean, |caps: &regex::Captures<'_>| {
            let lead = caps.get(1).map(|m| m.as_str()).unwrap_or("");
            let user = caps.get(2).map(|m| m.as_str()).unwrap_or("");
            let needs_space =
                lead.is_empty() && was_after_code && caps.get(0).is_some_and(|m| m.start() == 0);
            if needs_space {
                format!(" `@{user}`")
            } else {
                format!("{lead}`@{user}`")
            }
        });
        out_buf.push_str(&replaced);
    };

    let mut prev_code = false;
    for ch in text.chars() {
        if ch == '`' {
            if in_code {
                out.push('`');
                out.push_str(&seg);
                out.push('`');
                seg.clear();
                in_code = false;
                prev_code = true;
            } else {
                flush(&seg, &mut out, prev_code);
                seg.clear();
                in_code = true;
                prev_code = false;
            }
        } else if ch == '\n' && in_code {
            let stray = format!("'{seg}\n");
            flush(&stray, &mut out, false);
            seg.clear();
            in_code = false;
            prev_code = false;
        } else {
            seg.push(ch);
        }
    }
    if in_code {
        let stray = format!("'{seg}");
        flush(&stray, &mut out, false);
    } else if !seg.is_empty() {
        flush(&seg, &mut out, prev_code);
    }
    out
}

pub fn scrub_local_paths(value: &str) -> String {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| {
        Regex::new(r#"(?:/private/(?:tmp|var/folders)/[^\s'"`<>)\]]+|/(?:Users|home|root)/[^\s'"`<>)\]]+|/var/folders/[^\s'"`<>)\]]+|/tmp/[^\s'"`<>)\]]+|~/[^\s'"`<>)\]]+|[A-Za-z]:[\\/]Users[\\/][^\s'"`<>)\]]+)"#).expect("re")
    });
    re.replace_all(value, "[local-path]").into_owned()
}

fn safe_snippet(value: &str, max: usize, secrets: &[String]) -> String {
    let red = redact_secrets(value, secrets);
    let scrubbed = scrub_local_paths(&red);
    let mut collapsed = String::with_capacity(scrubbed.len());
    let mut prev_ws = false;
    for ch in scrubbed.chars() {
        if ch.is_control() || ch.is_whitespace() {
            if !prev_ws && !collapsed.is_empty() {
                collapsed.push(' ');
                prev_ws = true;
            }
        } else {
            collapsed.push(ch);
            prev_ws = false;
        }
    }
    defang_mentions(collapsed.trim())
        .chars()
        .take(max)
        .collect()
}

fn sanitize_code(raw: &str, secrets: &[String]) -> Option<String> {
    let red = redact_secrets(raw, secrets)
        .replace("[REDACTED]", "")
        .replace("[redacted]", "")
        .to_ascii_lowercase();
    let mut out = String::new();
    let mut prev_dash = false;
    for ch in red.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch);
            prev_dash = false;
        } else if matches!(ch, '_' | '.' | '/' | '-' | ' ' | '\t') && !prev_dash && !out.is_empty()
        {
            out.push('-');
            prev_dash = true;
        }
    }
    let clean: String = out.trim_matches('-').chars().take(64).collect();
    if clean.is_empty() {
        None
    } else {
        Some(clean)
    }
}

fn normalize_signature_text(raw: &str, secrets: &[String]) -> String {
    static TS_RE: OnceLock<Regex> = OnceLock::new();
    static UUID_RE: OnceLock<Regex> = OnceLock::new();
    static SHA_RE: OnceLock<Regex> = OnceLock::new();
    static DUR_RE: OnceLock<Regex> = OnceLock::new();
    static REF_RE: OnceLock<Regex> = OnceLock::new();
    let mut s = safe_snippet(raw, 200, secrets).to_ascii_lowercase();
    s = TS_RE
        .get_or_init(|| {
            Regex::new(r"\b\d{4}-\d{2}-\d{2}t\d{2}:\d{2}:\d{2}(?:\.\d+)?z\b").expect("re")
        })
        .replace_all(&s, "<ts>")
        .into_owned();
    s = UUID_RE
        .get_or_init(|| {
            Regex::new(r"\b[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}\b")
                .expect("re")
        })
        .replace_all(&s, "<uuid>")
        .into_owned();
    s = SHA_RE
        .get_or_init(|| Regex::new(r"\b[0-9a-f]{7,40}\b").expect("re"))
        .replace_all(&s, "<sha>")
        .into_owned();
    s = DUR_RE
        .get_or_init(|| {
            Regex::new(r"\b\d+(?:\.\d+)?\s*(?:ms|s|sec|secs|seconds|m|min|mins|minutes)\b")
                .expect("re")
        })
        .replace_all(&s, "<dur>")
        .into_owned();
    s = REF_RE
        .get_or_init(|| Regex::new(r"(?:\b(?:pr|issue)\s+)?#[1-9]\d*\b").expect("re"))
        .replace_all(&s, "<ref>")
        .into_owned();
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn structured_code_lookup(code: &str) -> Option<(&'static str, &'static str)> {
    match code {
        "real-hold" => Some(("real-hold", "real-hold")),
        "protected-path" | "codeowners-hold" => Some(("real-hold", "protected-path")),
        "human-decision" | "needs-decision" | "needs-person" | "no-decision"
        | "policy-decision" => Some(("real-hold", "human-decision")),
        "unclear-or-unsound" => Some(("real-hold", "unclear-or-unsound")),
        "cross-repo" | "needs-other-repo" => Some(("real-hold", "cross-repo")),
        "unverifiable-boundary" => Some(("real-hold", "unverifiable-boundary")),
        "blocker-closed-not-planned" | "re-triage-not-planned" | "not-planned-retriage" => {
            Some(("real-hold", "not-planned-retriage"))
        }
        "blocker-unavailable-404" => Some(("real-hold", "blocker-unavailable-404")),
        "duplicate" => Some(("real-hold", "duplicate")),
        "assigned-to-human" => Some(("real-hold", "assigned-to-human")),
        "human-stop" => Some(("real-hold", "human-stop")),
        "no-test-command" => Some(("real-hold", "no-test-command")),
        "base-check" => Some(("real-hold", "base-check")),
        "base-moving" => Some(("real-hold", "base-moving")),
        "pr-closed" => Some(("real-hold", "pr-closed")),
        "head-moved" => Some(("real-hold", "head-moved")),

        "environment" | "flaky-infra" | "ci-infra" | "suspect-ci" | "flaked-then-passed"
        | "checks-stuck" | "base-test-red" | "github-unavailable" | "network-timeout" => {
            Some(("environment", "flaky-infra"))
        }
        "missing-capability" | "missing-capacity" | "no-worker-slot" => {
            Some(("environment", "missing-capability"))
        }
        "quota" | "quota-exhausted" | "quota-or-rate-limit" | "rate-limit" | "rate-limited" => {
            Some(("environment", "quota-or-rate-limit"))
        }
        "auth-expired" | "token-expired" | "login-exhausted" => {
            Some(("environment", "auth-expired"))
        }
        "sigterm" | "runner-sigterm" => Some(("environment", "runner-sigterm")),
        "sigkill" | "oom" | "runner-oom" => Some(("environment", "runner-oom")),
        "machine-sleep" => Some(("environment", "machine-sleep")),

        "orchestrator" | "orchestrator-bug" => Some(("orchestrator", "orchestrator-bug")),
        "harness" | "harness-bug" => Some(("orchestrator", "harness-bug")),
        "lease-expired" => Some(("orchestrator", "lease-expired")),
        "lease-bug" => Some(("orchestrator", "lease-bug")),
        "claim-collision" => Some(("orchestrator", "claim-collision")),
        "claim-expired" => Some(("orchestrator", "claim-expired")),
        "lock-timeout" => Some(("orchestrator", "lock-timeout")),
        "state-corrupt" | "state-corruption" => Some(("orchestrator", "state-corrupt")),
        "worktree-leak" => Some(("orchestrator", "worktree-leak")),
        "dispatch-bug" => Some(("orchestrator", "dispatch-bug")),
        "tick-crash" => Some(("orchestrator", "tick-crash")),
        "merge-gate-bug" => Some(("orchestrator", "merge-gate-bug")),
        "gate-bypass" => Some(("orchestrator", "gate-bypass")),
        "evidence-wiring" => Some(("orchestrator", "evidence-wiring")),
        "autopilot-bug" => Some(("orchestrator", "autopilot-bug")),
        "duplicate-write" => Some(("orchestrator", "duplicate-write")),
        "suite-broken" => Some(("orchestrator", "suite-broken")),
        "runtime-bug" => Some(("orchestrator", "runtime-bug")),

        "missed-proof" => Some(("agent-quality", "missed-proof")),
        "missed-ac" => Some(("agent-quality", "missed-ac")),
        "weakened-assertion" => Some(("agent-quality", "weakened-assertion")),
        "stale-prompt" | "prompt-drift" => Some(("agent-quality", "stale-prompt")),
        "bad-code" => Some(("agent-quality", "bad-code")),
        "bad-test" => Some(("agent-quality", "bad-test")),
        "suite-fail" => Some(("agent-quality", "suite-fail")),
        "review-fail" => Some(("agent-quality", "review-fail")),
        "runtime-fail" => Some(("agent-quality", "runtime-fail")),
        "vectors-fail" => Some(("agent-quality", "vectors-fail")),
        "formal-fail" => Some(("agent-quality", "formal-fail")),
        "checks-red" => Some(("agent-quality", "checks-red")),
        "hung" | "hung-command" => Some(("agent-quality", "hung-command")),
        "reopened-regression" | "post-merge-reopen" | "reopened" => {
            Some(("agent-quality", "reopened-regression"))
        }
        "reverted-regression" | "post-merge-revert" | "revert" | "reverted" => {
            Some(("agent-quality", "reverted-regression"))
        }
        "post-merge-ci" | "post-merge-ci-regression" | "ci-broken" => {
            Some(("agent-quality", "post-merge-ci-regression"))
        }
        _ => None,
    }
}

#[derive(Debug, Clone)]
pub struct BucketClassification {
    pub bucket: String,
    pub reason_code: String,
    pub rule: String,
}

/// Deterministic non-compensatory 4-bucket classifier (structured codes strictly beat free text).
pub fn classify_incident_bucket(incident: &Value, secrets: &[String]) -> BucketClassification {
    let structured_fields: Vec<String> = [
        "reasonCode",
        "reason_code",
        "code",
        "holdReason",
        "category",
        "kind",
    ]
    .iter()
    .filter_map(|k| incident.get(*k).and_then(Value::as_str))
    .filter_map(|s| sanitize_code(s, secrets))
    .collect();

    for code in &structured_fields {
        if let Some((bucket, rc)) = structured_code_lookup(code) {
            return BucketClassification {
                bucket: bucket.to_string(),
                reason_code: rc.to_string(),
                rule: format!("{bucket}-structured-code"),
            };
        }
    }

    let exit_code = incident.get("exitCode").and_then(Value::as_i64);
    let sig = incident
        .get("exitSignal")
        .or_else(|| incident.get("signal"))
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_ascii_uppercase();
    if sig == "SIGTERM" || exit_code == Some(143) {
        return BucketClassification {
            bucket: "environment".to_string(),
            reason_code: "runner-sigterm".to_string(),
            rule: "environment-signal".to_string(),
        };
    }
    if sig == "SIGKILL" || exit_code == Some(137) {
        return BucketClassification {
            bucket: "environment".to_string(),
            reason_code: "runner-oom".to_string(),
            rule: "environment-signal".to_string(),
        };
    }
    if incident.get("harnessBug").and_then(Value::as_bool) == Some(true)
        || incident.get("gateBypassed").and_then(Value::as_bool) == Some(true)
    {
        let rc = if incident.get("gateBypassed").and_then(Value::as_bool) == Some(true) {
            "gate-bypass"
        } else {
            "harness-bug"
        };
        return BucketClassification {
            bucket: "orchestrator".to_string(),
            reason_code: rc.to_string(),
            rule: "orchestrator-flag".to_string(),
        };
    }
    if incident.get("missedProof").and_then(Value::as_bool) == Some(true) {
        return BucketClassification {
            bucket: "agent-quality".to_string(),
            reason_code: "missed-proof".to_string(),
            rule: "agent-quality-flag".to_string(),
        };
    }
    if incident.get("reverted").and_then(Value::as_bool) == Some(true) {
        return BucketClassification {
            bucket: "agent-quality".to_string(),
            reason_code: "reverted-regression".to_string(),
            rule: "agent-quality-flag".to_string(),
        };
    }
    if incident.get("reopened").and_then(Value::as_bool) == Some(true) {
        return BucketClassification {
            bucket: "agent-quality".to_string(),
            reason_code: "reopened-regression".to_string(),
            rule: "agent-quality-flag".to_string(),
        };
    }

    let text = [
        "title", "reason", "summary", "detail", "error", "stderr", "snippet",
    ]
    .iter()
    .filter_map(|k| incident.get(*k).and_then(Value::as_str))
    .collect::<Vec<_>>()
    .join(" ")
    .to_ascii_lowercase();

    if text.contains("protected path")
        || text.contains("codeowners")
        || text.contains("human decision")
        || text.contains("needs-decision")
        || text.contains("needs-person")
        || text.contains("cross-repo")
    {
        return BucketClassification {
            bucket: "real-hold".to_string(),
            reason_code: "human-hold".to_string(),
            rule: "real-hold-text".to_string(),
        };
    }
    if text.contains("sigterm")
        || text.contains("sigkill")
        || text.contains("out of memory")
        || text.contains("enomem")
    {
        let rc = if text.contains("sigterm") {
            "runner-sigterm"
        } else {
            "runner-oom"
        };
        return BucketClassification {
            bucket: "environment".to_string(),
            reason_code: rc.to_string(),
            rule: "environment-text".to_string(),
        };
    }
    if text.contains("quota exceeded") || text.contains("rate limit") || text.contains("429") {
        return BucketClassification {
            bucket: "environment".to_string(),
            reason_code: "quota-or-rate-limit".to_string(),
            rule: "environment-text".to_string(),
        };
    }
    if text.contains("token expired") || text.contains("401") || text.contains("login expired") {
        return BucketClassification {
            bucket: "environment".to_string(),
            reason_code: "auth-expired".to_string(),
            rule: "environment-text".to_string(),
        };
    }
    if text.contains("missing capability") || text.contains("no worker slot") {
        return BucketClassification {
            bucket: "environment".to_string(),
            reason_code: "missing-capability".to_string(),
            rule: "environment-text".to_string(),
        };
    }
    if text.contains("econnreset") || text.contains("etimedout") || text.contains("flaky") {
        return BucketClassification {
            bucket: "environment".to_string(),
            reason_code: "flaky-infra".to_string(),
            rule: "environment-text".to_string(),
        };
    }
    if text.contains("orchestrator")
        || text.contains("harness bug")
        || text.contains("lock timeout")
        || text.contains("worktree leak")
        || text.contains("gate bypass")
    {
        return BucketClassification {
            bucket: "orchestrator".to_string(),
            reason_code: "orchestrator-bug".to_string(),
            rule: "orchestrator-text".to_string(),
        };
    }

    let aq = if text.contains("weakened assertion") || text.contains("mock only") {
        "weakened-assertion".to_string()
    } else if text.contains("stale prompt") || text.contains("prompt drift") {
        "stale-prompt".to_string()
    } else if text.contains("missed proof") || text.contains("missing proof") {
        "missed-proof".to_string()
    } else if text.contains("revert") {
        "reverted-regression".to_string()
    } else if text.contains("reopen") {
        "reopened-regression".to_string()
    } else {
        structured_fields
            .first()
            .filter(|c| !matches!(c.as_str(), "regression" | "ci-failed"))
            .cloned()
            .unwrap_or_else(|| "agent-quality-defect".to_string())
    };
    BucketClassification {
        bucket: "agent-quality".to_string(),
        reason_code: aq,
        rule: "agent-quality-contract".to_string(),
    }
}

pub fn propose_root_cause_fix(
    cls: &BucketClassification,
    incident: &Value,
    secrets: &[String],
) -> Value {
    let rc =
        sanitize_code(&cls.reason_code, secrets).unwrap_or_else(|| "unknown-incident".to_string());
    let target_raw = incident
        .get("target")
        .or_else(|| incident.get("file"))
        .or_else(|| incident.get("module"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let target = safe_snippet(target_raw, 120, secrets);
    let t_suffix = if target.is_empty() {
        String::new()
    } else {
        format!(" ({target})")
    };

    let make = |rung: &str, title: String, action: String| {
        let rank = ladder_rank(rung);
        let deferred: Vec<&str> = LADDER_OF_FIXES
            .iter()
            .skip(rank as usize)
            .copied()
            .collect();
        json!({
            "rung": rung,
            "rank": rank,
            "title": safe_snippet(&title, 180, secrets),
            "action": safe_snippet(&action, 360, secrets),
            "deferredRungs": deferred,
        })
    };

    match cls.bucket.as_str() {
        "orchestrator" => make(
            "architecture-api",
            format!("Harden orchestrator boundary for {rc}"),
            format!("Eliminate {rc} by enforcing the invariant at the owning Autopilot state/lease/gate API boundary so invalid transitions cannot occur."),
        ),
        "environment" => {
            if matches!(
                rc.as_str(),
                "runner-sigterm"
                    | "runner-oom"
                    | "missing-capability"
                    | "quota-or-rate-limit"
                    | "auth-expired"
                    | "machine-sleep"
            ) {
                make(
                    "architecture-api",
                    format!("Enforce {rc} resource/capability boundary in harness"),
                    format!("Prevent {rc} by enforcing worker capability preflight, bounded concurrency/memory guards, or deterministic auth/quota backoff in the harness API."),
                )
            } else {
                make(
                    "runtime-proof",
                    format!("Add isolated real-host reproduction & flake guard for {rc}"),
                    format!("Reproduce {rc}{t_suffix} with an isolated `pdd prove` / real-host check and stabilize flaky external dependency boundaries."),
                )
            }
        }
        "agent-quality" => {
            if matches!(
                rc.as_str(),
                "missed-proof"
                    | "missed-ac"
                    | "reopened-regression"
                    | "reverted-regression"
                    | "post-merge-ci-regression"
                    | "runtime-fail"
                    | "vectors-fail"
                    | "formal-fail"
                    | "suite-fail"
                    | "checks-red"
                    | "hung-command"
            ) {
                make(
                    "runtime-proof",
                    format!("Add verify.paths / pdd prove runtime proof for {rc}"),
                    format!("Require a real-host `verify.paths` / `pdd prove` verification recipe covering {rc}{t_suffix} so unproved regressions cannot merge."),
                )
            } else {
                make(
                    "lint-checker",
                    format!("Add deterministic lint checker for {rc}"),
                    format!("Enforce a mechanical lint rule blocking {rc}{t_suffix} with a 4-part agent-teaching diagnostic (rule, invariant, fix, rerun)."),
                )
            }
        }
        _ => make(
            "skill-prose",
            format!("Clarify human-hold triage guidance for {rc}"),
            format!("Keep held (legitimate {rc}); optionally add lightweight triage/template guidance only if recurring ambiguity slows human decisions."),
        ),
    }
}

pub fn incident_fingerprint(
    incident: &Value,
    cls: &BucketClassification,
    secrets: &[String],
) -> String {
    let repo = incident
        .get("repo")
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    let target_raw = incident
        .get("fingerprintKey")
        .or_else(|| incident.get("target"))
        .or_else(|| incident.get("file"))
        .or_else(|| incident.get("module"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let target = normalize_signature_text(target_raw, secrets);
    // Keys stay in sorted order so the fingerprint bytes do not change.
    let payload = json!({
        "bucket": cls.bucket,
        "reasonCode": cls.reason_code,
        "repo": repo,
        "target": target,
    });
    let mut h = Sha256::new();
    h.update(payload.to_string().as_bytes());
    hex::encode(h.finalize())[..16].to_string()
}

/// Fast deterministic diagnosis run before labeling an issue `pdd:stuck`.
pub fn diagnose_stuck_cause(
    incident: &Value,
    secrets: &[String],
    report_ref: Option<&str>,
    log_name: Option<&str>,
) -> Value {
    let cls = classify_incident_bucket(incident, secrets);
    let proposal = propose_root_cause_fix(&cls, incident, secrets);
    let label = stuck_bucket_label(&cls.bucket);
    let clean_log = log_name
        .and_then(|p| Path::new(p).file_name())
        .map(|n| safe_snippet(&n.to_string_lossy(), 120, secrets))
        .filter(|s| !s.is_empty());
    let rc = cls.reason_code.as_str();

    let (summary, next_step) = match cls.bucket.as_str() {
        "real-hold" => match rc {
            "no-test-command" => (
                "Repository has no configured or auto-detected full test command.".to_string(),
                "Configure `autopilot.testCommand` (or a repository test script) in `pdd.json`, then remove `pdd:stuck` to retry.".to_string(),
            ),
            "base-check" | "base-moving" => (
                "Base branch check or repeated base-branch merge conflicts blocked completion.".to_string(),
                "Update or stabilize the repository base branch, resolve conflicts, and remove `pdd:stuck` to retry.".to_string(),
            ),
            _ => (
                format!("Issue requires a repository/specification decision or configuration fix ({rc})."),
                "Clarify the issue acceptance criteria, protected-path rules, or repository config, then remove `pdd:stuck` to retry.".to_string(),
            ),
        },
        "orchestrator" => {
            if rc == "claim-expired" {
                (
                    "Autopilot claim lease expired before the job completed.".to_string(),
                    "Check why the Autopilot timer paused or missed heartbeats on this machine, then remove `pdd:stuck` to retry.".to_string(),
                )
            } else if let Some(rref) = report_ref {
                (
                    format!("PDD/harness failure ({rc}) blocked the run; tracked by {rref}."),
                    format!("Wait for or resolve {rref}, then remove `pdd:stuck` to retry."),
                )
            } else {
                (
                    format!("PDD/harness failure ({rc}) prevented the job from completing."),
                    "Inspect the PDD/harness report (`pdd autopilot report`) and job log, fix the harness error, then remove `pdd:stuck` to retry.".to_string(),
                )
            }
        }
        "environment" => match rc {
            "quota-or-rate-limit" => (
                "AI or GitHub quota/rate limit interrupted execution.".to_string(),
                "Wait for quota reset or verify account capacity (`pdd accounts status`), then remove `pdd:stuck` to retry.".to_string(),
            ),
            "auth-expired" => (
                "An AI provider or GitHub login/token expired or was rejected.".to_string(),
                "Refresh authentication (`pdd accounts status` / `gh auth status`), then remove `pdd:stuck` to retry.".to_string(),
            ),
            "runner-oom" | "runner-sigterm" => (
                format!("Worker or test runner was terminated by the environment ({rc})."),
                "Check machine/CI memory and reduce concurrency (`--runs` / `--share`), then remove `pdd:stuck` to retry.".to_string(),
            ),
            _ => (
                format!("External infrastructure or CI flake ({rc}) interrupted the run."),
                "Verify external CI/network health, rerun the flaky check, and remove `pdd:stuck` to retry.".to_string(),
            ),
        },
        _ => (
            format!("Agent run could not produce a passing fix ({rc})."),
            format!(
                "Inspect {} and PR diff, clarify failing checks or scope, then remove `pdd:stuck` to retry.",
                clean_log.as_deref().map(|l| format!("`{l}`")).unwrap_or_else(|| "the job log".to_string())
            ),
        ),
    };

    json!({
        "bucket": cls.bucket,
        "label": label,
        "reasonCode": cls.reason_code,
        "rule": cls.rule,
        "summary": defang_mentions(&scrub_local_paths(&redact_secrets(&summary, secrets))),
        "nextStep": defang_mentions(&scrub_local_paths(&redact_secrets(&next_step, secrets))),
        "proposal": proposal,
    })
}

/// Harvest local Autopilot incidents from `<stem>-core` (`history.jsonl`, `flakes.jsonl`, `reports/drafts/`).
pub fn collect_core_local_incidents(
    root: &Path,
    repo: Option<&str>,
    since_ms: Option<i64>,
) -> Vec<Value> {
    if fs::symlink_metadata(root).is_ok_and(|m| m.file_type().is_symlink()) {
        return Vec::new();
    }
    let within = |raw_ts: Option<&Value>| -> bool {
        let Some(cutoff) = since_ms else {
            return true;
        };
        let Some(v) = raw_ts else { return true };
        let ms = v
            .as_i64()
            .or_else(|| v.as_str().and_then(parse_timestamp_ms));
        ms.is_none_or(|t| t >= cutoff)
    };
    let mut incidents = Vec::new();

    if let Ok(raw_hist) = fs::read_to_string(root.join("history.jsonl")) {
        for line in raw_hist.lines() {
            let Ok(row) = serde_json::from_str::<Value>(line.trim()) else {
                continue;
            };
            if !row.is_object() {
                continue;
            }
            if row.get("postMerge").and_then(Value::as_bool) == Some(true) {
                if !within(row.get("signalAt").or_else(|| row.get("at"))) {
                    continue;
                }
                let kind = row.get("kind").and_then(Value::as_str).unwrap_or("");
                let code = row
                    .get("code")
                    .and_then(Value::as_str)
                    .filter(|s| !s.trim().is_empty())
                    .unwrap_or(match kind {
                        "reopened" => "post-merge-reopen",
                        "revert" | "reverted" => "post-merge-revert",
                        _ => "post-merge-ci",
                    });
                incidents.push(json!({
                    "repo": row.get("repo").and_then(Value::as_str).or(repo),
                    "issue": row.get("issue"),
                    "pr": row.get("pr"),
                    "code": code,
                    "reopened": kind == "reopened" || code == "post-merge-reopen",
                    "reverted": kind == "revert" || kind == "reverted" || code == "post-merge-revert",
                    "component": "post-merge",
                    "reason": row.get("text").and_then(Value::as_str).unwrap_or(""),
                    "detail": row.get("text").and_then(Value::as_str).unwrap_or(""),
                    "stage": "post-merge",
                }));
                continue;
            }
            let outcome = row.get("outcome").and_then(Value::as_str).unwrap_or("");
            let is_inc = matches!(outcome, "ended" | "failed" | "stopped" | "abandoned")
                || row.get("hold").and_then(Value::as_bool) == Some(true)
                || row.get("noResult").and_then(Value::as_bool) == Some(true)
                || row.get("poolExhausted").and_then(Value::as_bool) == Some(true);
            if !is_inc || !within(row.get("at")) {
                continue;
            }
            let text = row.get("text").and_then(Value::as_str).unwrap_or("");
            let code = if outcome == "stopped"
                && text.to_ascii_lowercase().starts_with("stopped by a person")
            {
                "human-stop"
            } else if let Some(dc) = row
                .get("diagnosis")
                .and_then(|d| d.get("reasonCode"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                dc
            } else if let Some(rc) = row
                .get("code")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            {
                rc
            } else if row.get("poolExhausted").and_then(Value::as_bool) == Some(true) {
                "quota-exhausted"
            } else {
                outcome
            };
            incidents.push(json!({
                "repo": row.get("repo").and_then(Value::as_str).or(repo),
                "issue": row.get("issue"),
                "pr": row.get("pr"),
                "code": code,
                "reason": text,
                "detail": text,
                "stage": outcome,
            }));
        }
    }

    if let Ok(raw_flakes) = fs::read_to_string(root.join("flakes.jsonl")) {
        for e in parse_flake_ledger(&raw_flakes) {
            if let Some(cutoff) = since_ms {
                if parse_timestamp_ms(&e.ts).is_some_and(|t| t < cutoff) {
                    continue;
                }
            }
            incidents.push(json!({
                "repo": e.repo.as_deref().or(repo),
                "issue": e.issue,
                "pr": e.pr,
                "code": e.outcome,
                "target": e.target,
                "reason": e.detail.unwrap_or_else(|| "flake".to_string()),
                "stage": "suite",
            }));
        }
    }

    for draft in list_report_drafts(&root.join("reports")) {
        incidents.push(json!({
            "repo": repo,
            "code": draft.get("code").and_then(Value::as_str).unwrap_or("harness-bug"),
            "component": draft.get("component").and_then(Value::as_str).unwrap_or("autopilot"),
            "title": draft.get("title").and_then(Value::as_str).unwrap_or(""),
            "reason": draft.get("detail").and_then(Value::as_str).unwrap_or(""),
            "stage": draft.get("step").and_then(Value::as_str).unwrap_or("report"),
        }));
    }
    incidents
}

/// Pure read-only daily investigator: 4-bucket classification, Ladder-of-Fixes prioritization,
/// secret redaction, mention defanging, and fingerprint deduplication.
pub fn investigate_incidents(
    incidents: &[Value],
    repo: Option<&str>,
    date: Option<&str>,
    timezone: Option<&str>,
    now_ms: i64,
    known_fingerprints: &BTreeSet<String>,
    secrets: &[String],
) -> Value {
    let tz = timezone.unwrap_or(DEFAULT_STANDUP_TIMEZONE);
    let report_date = match date.and_then(|d| parse_calendar_date(d).ok()) {
        Some((text, _, _, _)) => text,
        None => local_date_parts(now_ms, tz)
            .map(|p| format!("{:04}-{:02}-{:02}", p.year, p.month, p.day))
            .unwrap_or_else(|_| utc_ms_to_iso(now_ms)[..10].to_string()),
    };

    let mut by_fp: BTreeMap<String, Value> = BTreeMap::new();
    let mut total_inputs = 0usize;
    let mut deduplicated_count = 0usize;

    for raw in incidents {
        if !raw.is_object() {
            continue;
        }
        total_inputs += 1;
        let mut enriched = raw.clone();
        if enriched.get("repo").is_none_or(Value::is_null) {
            if let Some(r) = repo {
                enriched["repo"] = json!(r);
            }
        }
        let cls = classify_incident_bucket(&enriched, secrets);
        let fp = incident_fingerprint(&enriched, &cls, secrets);
        let already_seen = known_fingerprints.contains(&fp);
        if let Some(existing) = by_fp.get_mut(&fp) {
            let occ = existing
                .get("occurrences")
                .and_then(Value::as_u64)
                .unwrap_or(1)
                + 1;
            existing["occurrences"] = json!(occ);
            deduplicated_count += 1;
            continue;
        }
        if already_seen {
            deduplicated_count += 1;
        }
        let proposal = propose_root_cause_fix(&cls, &enriched, secrets);
        let title = safe_snippet(
            enriched
                .get("title")
                .and_then(Value::as_str)
                .or_else(|| proposal.get("title").and_then(Value::as_str))
                .unwrap_or("Incident"),
            180,
            secrets,
        );
        by_fp.insert(
            fp.clone(),
            json!({
                "fingerprint": fp,
                "marker": format!("{INVESTIGATOR_MARKER_PREFIX}{fp} -->"),
                "bucket": cls.bucket,
                "reasonCode": cls.reason_code,
                "rule": cls.rule,
                "isDuplicateOfPrior": already_seen,
                "occurrences": 1,
                "title": title,
                "proposal": proposal,
                "provenance": [json!({
                    "repo": enriched.get("repo"),
                    "issue": enriched.get("issue"),
                    "pr": enriched.get("pr"),
                    "stage": enriched.get("stage"),
                    "snippet": safe_snippet(
                        enriched.get("detail").or_else(|| enriched.get("reason")).and_then(Value::as_str).unwrap_or(""),
                        360,
                        secrets,
                    ),
                })],
            }),
        );
    }

    let mut findings: Vec<Value> = by_fp.into_values().collect();
    findings.sort_by(|a, b| {
        let ra = a
            .get("proposal")
            .and_then(|p| p.get("rank"))
            .and_then(Value::as_u64)
            .unwrap_or(9);
        let rb = b
            .get("proposal")
            .and_then(|p| p.get("rank"))
            .and_then(Value::as_u64)
            .unwrap_or(9);
        let oa = a.get("occurrences").and_then(Value::as_u64).unwrap_or(1);
        let ob = b.get("occurrences").and_then(Value::as_u64).unwrap_or(1);
        let fa = a.get("fingerprint").and_then(Value::as_str).unwrap_or("");
        let fb = b.get("fingerprint").and_then(Value::as_str).unwrap_or("");
        ra.cmp(&rb)
            .then_with(|| ob.cmp(&oa))
            .then_with(|| fa.cmp(fb))
    });

    let new_findings: Vec<Value> = findings
        .iter()
        .filter(|f| f.get("isDuplicateOfPrior").and_then(Value::as_bool) != Some(true))
        .cloned()
        .collect();
    let mut bucket_map = serde_json::Map::new();
    for &b in INVESTIGATOR_BUCKETS {
        let matched: Vec<&Value> = findings
            .iter()
            .filter(|f| f.get("bucket").and_then(Value::as_str) == Some(b))
            .collect();
        let occ: u64 = matched
            .iter()
            .map(|f| f.get("occurrences").and_then(Value::as_u64).unwrap_or(1))
            .sum();
        let fps: Vec<&str> = matched
            .iter()
            .filter_map(|f| f.get("fingerprint").and_then(Value::as_str))
            .collect();
        bucket_map.insert(
            b.to_string(),
            json!({ "count": matched.len(), "occurrences": occ, "fingerprints": fps }),
        );
    }
    let mut ladder_map = serde_json::Map::new();
    for &r in LADDER_OF_FIXES {
        let cnt = findings
            .iter()
            .filter(|f| {
                f.get("proposal")
                    .and_then(|p| p.get("rung"))
                    .and_then(Value::as_str)
                    == Some(r)
            })
            .count();
        ladder_map.insert(r.to_string(), json!(cnt));
    }

    json!({
        "schema": INVESTIGATOR_SCHEMA,
        "readOnly": true,
        "date": report_date,
        "timezone": tz,
        "generatedAt": utc_ms_to_iso(now_ms),
        "repo": repo.map(|r| safe_snippet(r, 120, secrets)),
        "summary": {
            "totalInputs": total_inputs,
            "uniqueFindings": findings.len(),
            "newFindings": new_findings.len(),
            "deduplicatedCount": deduplicated_count,
            "createdIssuesCount": 0,
            "buckets": bucket_map,
            "ladder": ladder_map,
        },
        "findings": findings,
        "newFindings": new_findings,
        "createdIssues": [],
    })
}

pub fn load_investigation_ledger(state_dir: &Path) -> (BTreeSet<String>, BTreeSet<String>) {
    let path = state_dir.join("investigations").join("fingerprints.json");
    let Ok(raw) = fs::read_to_string(&path) else {
        return (BTreeSet::new(), BTreeSet::new());
    };
    let Ok(val) = serde_json::from_str::<Value>(&raw) else {
        return (BTreeSet::new(), BTreeSet::new());
    };
    let seen = val
        .get("seen")
        .or_else(|| val.get("fingerprints"))
        .and_then(Value::as_object)
        .map(|o| o.keys().cloned().collect())
        .unwrap_or_default();
    let filed = val
        .get("filed")
        .and_then(Value::as_object)
        .map(|o| o.keys().cloned().collect())
        .unwrap_or_default();
    (seen, filed)
}

/// Atomically persist the daily investigation report and fingerprint dedup ledger.
pub fn persist_daily_investigation_report(
    state_dir: &Path,
    report: &Value,
    now_ms: i64,
) -> Result<(PathBuf, PathBuf), String> {
    let date = report
        .get("date")
        .and_then(Value::as_str)
        .ok_or_else(|| "persistDailyInvestigationReport requires a valid date".to_string())?;
    let (clean_date, _, _, _) = parse_calendar_date(date)?;
    let dir = state_dir.join("investigations");
    assert_safe_private_dir(&dir, false, None, "investigations dir")?;
    let report_path = dir.join(format!("{clean_date}.json"));
    let ledger_path = dir.join("fingerprints.json");
    let now_iso = utc_ms_to_iso(now_ms);

    let (mut seen_set, filed_set) = load_investigation_ledger(state_dir);
    let mut seen_obj = serde_json::Map::new();
    for fp in &seen_set {
        seen_obj.insert(fp.clone(), json!({ "lastSeenAt": now_iso }));
    }
    if let Some(arr) = report.get("findings").and_then(Value::as_array) {
        for f in arr {
            if let Some(fp) = f.get("fingerprint").and_then(Value::as_str) {
                seen_set.insert(fp.to_string());
                seen_obj.insert(
                    fp.to_string(),
                    json!({
                        "date": clean_date,
                        "bucket": f.get("bucket"),
                        "lastSeenAt": now_iso,
                    }),
                );
            }
        }
    }
    let mut filed_obj = serde_json::Map::new();
    for fp in filed_set {
        filed_obj.insert(fp, json!({ "date": clean_date }));
    }

    let rep_text = serde_json::to_string_pretty(report).map_err(|e| e.to_string())?;
    let led_val = json!({
        "schema": INVESTIGATOR_SCHEMA,
        "updatedAt": now_iso,
        "seen": seen_obj,
        "filed": filed_obj,
    });
    let led_text = serde_json::to_string_pretty(&led_val).map_err(|e| e.to_string())?;
    write_atomic_private(
        &report_path,
        format!("{rep_text}\n").as_bytes(),
        0o700,
        0o600,
    )?;
    write_atomic_private(
        &ledger_path,
        format!("{led_text}\n").as_bytes(),
        0o700,
        0o600,
    )?;
    Ok((report_path, ledger_path))
}

pub fn read_latest_daily_investigation(state_dir: &Path) -> Option<Value> {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"^\d{4}-\d{2}-\d{2}\.json$").expect("re"));
    let dir = state_dir.join("investigations");
    let entries = fs::read_dir(&dir).ok()?;
    let mut names: Vec<String> = entries
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| re.is_match(n))
        .collect();
    names.sort();
    names.reverse();
    for name in names {
        let p = dir.join(&name);
        if fs::symlink_metadata(&p).is_ok_and(|m| m.file_type().is_symlink()) {
            continue;
        }
        if let Ok(raw) = fs::read_to_string(&p) {
            if let Ok(v) = serde_json::from_str::<Value>(&raw) {
                if v.get("summary").is_some_and(Value::is_object) {
                    return Some(v);
                }
            }
        }
    }
    None
}

pub fn format_investigation_markdown(report: &Value, secrets: &[String]) -> String {
    let date = report
        .get("date")
        .and_then(Value::as_str)
        .unwrap_or("unknown");
    let summary = report.get("summary");
    let uniq = summary
        .and_then(|s| s.get("uniqueFindings"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let new_f = summary
        .and_then(|s| s.get("newFindings"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let dedup = summary
        .and_then(|s| s.get("deduplicatedCount"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let mode = if report.get("readOnly").and_then(Value::as_bool) == Some(false) {
        "write-issues"
    } else {
        "read-only"
    };
    let mut lines = vec![
        format!("# Daily Autopilot Investigation ({date})"),
        format!("Mode: {mode} | Unique findings: {uniq} | New: {new_f} | Deduplicated: {dedup}"),
        String::new(),
        "## 4-Bucket Breakdown".to_string(),
    ];
    for &b in INVESTIGATOR_BUCKETS {
        let b_obj = summary
            .and_then(|s| s.get("buckets"))
            .and_then(|m| m.get(b));
        let c = b_obj
            .and_then(|o| o.get("count"))
            .and_then(Value::as_u64)
            .unwrap_or(0);
        let occ = b_obj
            .and_then(|o| o.get("occurrences"))
            .and_then(Value::as_u64)
            .unwrap_or(0);
        lines.push(format!("- `{b}`: {c} unique ({occ} incidents)"));
    }
    lines.push(String::new());
    lines.push("## Prioritized Root-Cause Proposals (Ladder of Fixes)".to_string());
    let findings = report
        .get("findings")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    if findings.is_empty() {
        lines.push("- None".to_string());
    } else {
        for f in findings {
            let p = f.get("proposal");
            let rank = p
                .and_then(|x| x.get("rank"))
                .and_then(Value::as_u64)
                .unwrap_or(9);
            let rung = p
                .and_then(|x| x.get("rung"))
                .and_then(Value::as_str)
                .unwrap_or("fix");
            let bucket = f.get("bucket").and_then(Value::as_str).unwrap_or("unknown");
            let rc = f
                .get("reasonCode")
                .and_then(Value::as_str)
                .unwrap_or("unknown");
            let occ = f.get("occurrences").and_then(Value::as_u64).unwrap_or(1);
            let fp = f.get("fingerprint").and_then(Value::as_str).unwrap_or("");
            let title = p
                .and_then(|x| x.get("title"))
                .and_then(Value::as_str)
                .unwrap_or("");
            let action = p
                .and_then(|x| x.get("action"))
                .and_then(Value::as_str)
                .unwrap_or("");
            lines.push(format!(
                "- [#{rank} `{rung}`] (`{bucket}` / `{rc}`, {occ}x, fp:`{fp}`) {title}: {action}"
            ));
        }
    }
    defang_mentions(&redact_secrets(&lines.join("\n"), secrets))
}
