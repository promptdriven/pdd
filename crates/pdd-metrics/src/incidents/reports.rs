//! Autopilot report draft scrubbing, non-defect filtering, cross-version dedup,
//! and conversion-drop summary (`src/autopilot-reports.mjs`).

use crate::core::tz::utc_ms_to_iso;
use crate::incidents::regressions::parse_gh_include_reply;
use pdd_infra::fs_safe::{assert_safe_private_dir, write_atomic_private};
use pdd_infra::redact::redact_secrets;
use pdd_infra::subprocess::run_command_with_stdin;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub const REPORT_REPOSITORY: &str = "promptdriven/pdd";
pub const DEFAULT_RUNTIME_REPORT_REPOSITORY: &str = "promptdriven/prompt-runtime";
pub const DEFAULT_DAILY_REPORT_LIMIT: usize = 3;
const DAY_MS: i64 = 86_400_000;

fn slug_max(raw: &str, max: usize) -> String {
    let mut out = String::new();
    let mut prev_dash = false;
    for ch in raw.to_ascii_lowercase().chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch);
            prev_dash = false;
        } else if !prev_dash && !out.is_empty() {
            out.push('-');
            prev_dash = true;
        }
    }
    let trimmed = out.trim_matches('-');
    trimmed.chars().take(max).collect()
}

fn minor_version(v: Option<&str>) -> String {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"^(\d+)\.(\d+)").expect("re"));
    v.and_then(|s| re.captures(s))
        .map(|c| format!("{}.{}", &c[1], &c[2]))
        .unwrap_or_else(|| "unknown".to_string())
}

fn known_version(v: Option<&str>) -> String {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE.get_or_init(|| Regex::new(r"^[\w.+-]{1,40}$").expect("re"));
    match v {
        Some(s) if re.is_match(s) => s.to_string(),
        _ => "unknown".to_string(),
    }
}

pub fn report_fingerprint(
    kind: &str,
    component: &str,
    code: &str,
    version: Option<&str>,
) -> String {
    let k = slug_max(kind, 40);
    let c = slug_max(component, 40);
    let cd = slug_max(code, 40);
    format!(
        "{}.{}.{}.{}",
        if k.is_empty() { "pdd" } else { &k },
        if c.is_empty() { "unknown" } else { &c },
        if cd.is_empty() { "unknown" } else { &cd },
        minor_version(version),
    )
}

pub fn report_marker(fingerprint: &str) -> String {
    format!("<!-- pdd:autopilot-report:{fingerprint} -->")
}

pub fn scrub_inline(text: &str, redact_words: &[String]) -> String {
    static KV_RE: OnceLock<Regex> = OnceLock::new();
    static FLAG_RE: OnceLock<Regex> = OnceLock::new();
    static URL_RE: OnceLock<Regex> = OnceLock::new();
    static WIN_PATH_RE: OnceLock<Regex> = OnceLock::new();
    static UNIX_PATH_RE: OnceLock<Regex> = OnceLock::new();

    let mut val = redact_secrets(text, &[]);
    let kv = KV_RE.get_or_init(|| {
        Regex::new(
            r"(?i)\b[A-Z][A-Z0-9_]*(?:TOKEN|KEY|SECRET|PASSWORD|PASS|AUTH|BEARER|COOKIE)\s*=\s*\S+",
        )
        .expect("re")
    });
    let fl = FLAG_RE.get_or_init(|| {
        Regex::new(
            r"(?i)(--(?:token|api-key|apikey|secret|password|auth|authorization)(?:=|\s+))\S+",
        )
        .expect("re")
    });
    let url = URL_RE.get_or_init(|| Regex::new(r"https?://\S+").expect("re"));
    let wp = WIN_PATH_RE.get_or_init(|| Regex::new(r"[A-Za-z]:\\[\w.\\@+-]+").expect("re"));
    let up =
        UNIX_PATH_RE.get_or_init(|| Regex::new(r"(?:~|\.{0,2})?(?:/[\w.@+-]+){2,}/?").expect("re"));

    val = kv.replace_all(&val, "[REDACTED]").into_owned();
    val = fl.replace_all(&val, "${1}[REDACTED]").into_owned();
    val = url.replace_all(&val, "[url]").into_owned();
    val = wp.replace_all(&val, "[path]").into_owned();
    val = up.replace_all(&val, "[path]").into_owned();
    for w in redact_words {
        if w.len() > 2 {
            val = val.replace(w, "[repository]");
        }
    }
    val
}

pub fn safe_tail(text: &str, redact_words: &[String]) -> String {
    let scrubbed = scrub_inline(text, redact_words);
    let lines: Vec<String> = scrubbed
        .lines()
        .map(|l| l.chars().take(200).collect::<String>())
        .filter(|l| !l.trim().is_empty())
        .collect();
    let start = lines.len().saturating_sub(20);
    lines[start..].join("\n")
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct NonDefectClassification {
    reason: String,
    category: String,
    owner: String,
}

impl NonDefectClassification {
    pub fn reason(&self) -> &str {
        &self.reason
    }

    pub fn category(&self) -> &str {
        &self.category
    }

    pub fn owner(&self) -> &str {
        &self.owner
    }
}

/// Rule 1: Filter out non-defect causes (quota/credit, auth expiry, operator stops,
/// maintenance/capacity, transient network blips, repository content / allowed not-run).
pub fn classify_non_defect(cause_or_draft: &Value) -> Option<NonDefectClassification> {
    if !cause_or_draft.is_object() {
        return None;
    }
    if cause_or_draft.get("operatorStop").and_then(Value::as_bool) == Some(true)
        || cause_or_draft
            .get("cause")
            .and_then(|c| c.get("operatorStop"))
            .and_then(Value::as_bool)
            == Some(true)
    {
        return Some(NonDefectClassification {
            reason: "operator-stop".to_string(),
            category: "operator".to_string(),
            owner: "operator".to_string(),
        });
    }

    let raw_tokens = [
        cause_or_draft.get("rawCode").and_then(Value::as_str),
        cause_or_draft.get("code").and_then(Value::as_str),
        cause_or_draft.get("reason").and_then(Value::as_str),
        cause_or_draft
            .get("cause")
            .and_then(|c| c.get("rawCode"))
            .and_then(Value::as_str),
        cause_or_draft
            .get("cause")
            .and_then(|c| c.get("code"))
            .and_then(Value::as_str),
    ];
    let code_tokens: Vec<String> = raw_tokens
        .into_iter()
        .flatten()
        .map(|s| slug_max(s, 120))
        .filter(|s| !s.is_empty())
        .collect();
    let mut sample_parts = Vec::new();
    for k in ["text", "detail"] {
        if let Some(s) = cause_or_draft.get(k).and_then(Value::as_str) {
            if !s.trim().is_empty() {
                sample_parts.push(s);
            }
        }
    }
    if let Some(c) = cause_or_draft.get("cause") {
        if let Some(s) = c.as_str() {
            if !s.trim().is_empty() {
                sample_parts.push(s);
            }
        } else {
            for k in ["text", "detail"] {
                if let Some(s) = c.get(k).and_then(Value::as_str) {
                    if !s.trim().is_empty() {
                        sample_parts.push(s);
                    }
                }
            }
        }
    }
    let sample_text = sample_parts.join("\n");

    struct Rule {
        category: &'static str,
        owner: &'static str,
        reason: &'static str,
        slug_re: &'static str,
        text_re: Option<&'static str>,
    }
    const RULES: &[Rule] = &[
        Rule {
            category: "quota_or_service",
            owner: "quota_or_service",
            reason: "quota-or-credit",
            slug_re: r"(?:^|-)(?:quota|rate-limit|ratelimit|usage-limit|billing|credit|credits|out-of-quota|insufficient-quota|429)(?:-|$)",
            text_re: Some(
                r"(?i)\b(?:out of quota|quota exceeded|insufficient[ _-]quota|rate[ _-]limit(?:ed| exceeded)?|usage[ _-]limit|credit balance|out of credits|billing hard limit)\b",
            ),
        },
        Rule {
            category: "auth",
            owner: "quota_or_service",
            reason: "auth-expiry",
            slug_re: r"(?:^|-)(?:auth|authentication|token-expired|expired-token|unauthorized|unauthenticated|login|relogin|401)(?:-|$)",
            text_re: Some(
                r"(?i)\b(?:token expired|authentication failed|401 unauthorized|please log in|login expired|not logged in)\b",
            ),
        },
        Rule {
            category: "operator",
            owner: "operator",
            reason: "operator-stop",
            slug_re: r"(?:^|-)(?:operator-stop|operator|cancelled|canceled|user-stop|caller|caller-stop|aborted|sigint|sigterm)(?:-|$)",
            text_re: Some(
                r"(?i)\b(?:stopped by operator|cancelled by user|canceled by user|operator stop|caller cancelled)\b",
            ),
        },
        Rule {
            category: "maintenance",
            owner: "quota_or_service",
            reason: "maintenance-or-capacity",
            slug_re: r"(?:^|-)(?:maintenance|capacity|overloaded|provider-capacity|model-overloaded)(?:-|$)",
            text_re: Some(
                r"(?i)\b(?:in maintenance|under maintenance|overloaded_error|at capacity|model is overloaded)\b",
            ),
        },
        Rule {
            category: "network_blip",
            owner: "quota_or_service",
            reason: "transient-network-blip",
            slug_re: r"(?:^|-)(?:econnreset|etimedout|enotfound|econnrefused|ehostunreach|enetunreach|eai-again|network-blip|socket-hang-up)(?:-|$)",
            text_re: Some(r"\b(?:ECONNRESET|ETIMEDOUT|ENOTFOUND|EAI_AGAIN|socket hang up)\b"),
        },
        Rule {
            category: "content",
            owner: "content",
            reason: "content-or-not-run",
            slug_re: r"(?:^|-)(?:no-story|not-run|unchecked-criteria|story-criterion-mismatch|content|missing-story|repo-content|native-only|no-prompt)(?:-|$)",
            text_re: None,
        },
    ];

    for rule in RULES {
        let sre = Regex::new(rule.slug_re).expect("re");
        if let Some(hit) = code_tokens.iter().find(|t| sre.is_match(t)) {
            let reason = if rule.category == "content" {
                hit.clone()
            } else {
                rule.reason.to_string()
            };
            return Some(NonDefectClassification {
                reason,
                category: rule.category.to_string(),
                owner: rule.owner.to_string(),
            });
        }
        if let Some(tre_src) = rule.text_re {
            let tre = Regex::new(tre_src).expect("re");
            if !sample_text.is_empty() && tre.is_match(&sample_text) {
                return Some(NonDefectClassification {
                    reason: rule.reason.to_string(),
                    category: rule.category.to_string(),
                    owner: rule.owner.to_string(),
                });
            }
        }
    }
    None
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DraftValidation {
    ok: bool,
    state: String,
    reason: Option<String>,
    owner: Option<String>,
    target_repository: String,
}

impl DraftValidation {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn state(&self) -> &str {
        &self.state
    }

    pub fn reason(&self) -> Option<&str> {
        self.reason.as_deref()
    }

    pub fn target_repository(&self) -> &str {
        &self.target_repository
    }
}

fn valid_repo_slug(raw: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[\w.-]+/[\w.-]+$").expect("re"))
        .is_match(raw)
}

/// Rule 2: Verified owner and scrubbed proof check before auto-filing a draft to GitHub.
pub fn validate_report_draft(
    draft: &Value,
    runtime_repo: Option<&str>,
    daily_filed_count: usize,
    daily_limit: usize,
) -> DraftValidation {
    if !draft.is_object() {
        return DraftValidation {
            ok: false,
            state: "draft".to_string(),
            reason: Some("invalid-draft".to_string()),
            owner: None,
            target_repository: REPORT_REPOSITORY.to_string(),
        };
    }
    let kind = if draft.get("kind").and_then(Value::as_str) == Some("runtime") {
        "runtime"
    } else {
        "pdd"
    };
    let dest = draft
        .get("runtimeRepo")
        .and_then(Value::as_str)
        .or(runtime_repo)
        .unwrap_or(DEFAULT_RUNTIME_REPORT_REPOSITORY);
    let target_repository = if kind == "runtime" && valid_repo_slug(dest) {
        dest.to_string()
    } else {
        REPORT_REPOSITORY.to_string()
    };

    if let Some(nd) = classify_non_defect(draft) {
        return DraftValidation {
            ok: false,
            state: "filtered".to_string(),
            reason: Some(nd.reason),
            owner: Some(nd.owner),
            target_repository,
        };
    }

    let step = slug_max(draft.get("step").and_then(Value::as_str).unwrap_or(""), 40);
    let has_step = !step.is_empty() && step != "unknown";
    let has_cmd = draft
        .get("command")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty());
    if !has_step && !has_cmd {
        return DraftValidation {
            ok: false,
            state: "draft".to_string(),
            reason: Some("missing-concrete-proof".to_string()),
            owner: Some(kind.to_string()),
            target_repository,
        };
    }
    let count = draft.get("count").and_then(Value::as_u64).unwrap_or(1);
    let distinct_issues = draft
        .get("issues")
        .and_then(Value::as_array)
        .map(|a| {
            a.iter()
                .filter_map(Value::as_u64)
                .collect::<BTreeSet<_>>()
                .len()
        })
        .unwrap_or(0);
    let distinct_heads = draft
        .get("heads")
        .and_then(Value::as_array)
        .map(|a| {
            a.iter()
                .filter_map(Value::as_str)
                .collect::<BTreeSet<_>>()
                .len()
        })
        .unwrap_or(0);
    let distinct_occ = draft
        .get("occurrences")
        .and_then(Value::as_array)
        .map(Vec::len)
        .unwrap_or(0);
    let reproduced = draft.get("reproduced").and_then(Value::as_bool) == Some(true);
    let repeated = count >= 2 || distinct_issues >= 2 || distinct_heads >= 2 || distinct_occ >= 2;

    if !reproduced && !repeated {
        return DraftValidation {
            ok: false,
            state: "draft".to_string(),
            reason: Some("unverified-single-occurrence".to_string()),
            owner: Some(kind.to_string()),
            target_repository,
        };
    }
    if daily_filed_count >= daily_limit {
        return DraftValidation {
            ok: false,
            state: "draft".to_string(),
            reason: Some("daily-cap".to_string()),
            owner: Some(kind.to_string()),
            target_repository,
        };
    }
    DraftValidation {
        ok: true,
        state: "ready".to_string(),
        reason: None,
        owner: Some(kind.to_string()),
        target_repository,
    }
}

pub fn render_public_report(draft: &Value) -> (String, String) {
    let kind = if draft.get("kind").and_then(Value::as_str) == Some("runtime") {
        "runtime"
    } else {
        "pdd"
    };
    let component = slug_max(
        draft
            .get("component")
            .and_then(Value::as_str)
            .unwrap_or("unknown"),
        40,
    );
    let code = slug_max(
        draft
            .get("code")
            .and_then(Value::as_str)
            .unwrap_or("unknown"),
        40,
    );
    let step = slug_max(
        draft
            .get("step")
            .and_then(Value::as_str)
            .unwrap_or("unknown"),
        40,
    );
    let versions = draft.get("versions");
    let pdd_ver = versions.and_then(|v| v.get("pdd")).and_then(Value::as_str);
    let fp = draft
        .get("fingerprint")
        .and_then(Value::as_str)
        .map(String::from)
        .unwrap_or_else(|| report_fingerprint(kind, &component, &code, pdd_ver));
    let name = if kind == "runtime" { "Runtime" } else { "PDD" };
    let title = format!(
        "Autopilot report: {name} {} {} (PDD {})",
        if component.is_empty() {
            "unknown"
        } else {
            &component
        },
        if code.is_empty() { "unknown" } else { &code },
        minor_version(pdd_ver),
    );
    let count = draft.get("count").and_then(Value::as_u64).unwrap_or(1);
    let lead = if code == "post-merge-revert"
        || code == "post-merge-reopen"
        || code == "post-merge-ci"
    {
        "Autopilot detected a post-merge regression on a previously merged change (reopened issue, reverted merge, or post-merge CI failure)."
    } else if code == "adopt-pdd" {
        "Autopilot changed existing code that no prompt owns (path e, a direct change with a regression test). Please adopt PDD for those modules (the local draft on the Autopilot machine lists them): give each one a prompt and a binding or header."
    } else if draft.get("stopped").and_then(Value::as_bool) == Some(true) {
        "Autopilot stopped one of its own steps for one job: it made no progress. The issue gets no strike, and Autopilot tries again later."
    } else {
        "Autopilot ended one job because of a harness problem. The job did not wait for a fix."
    };
    let mut lines = vec![
        lead.to_string(),
        String::new(),
        format!("- Kind: {kind}"),
        format!(
            "- Component: {}",
            if component.is_empty() {
                "unknown"
            } else {
                &component
            }
        ),
        format!(
            "- Error code: {}",
            if code.is_empty() { "unknown" } else { &code }
        ),
        format!(
            "- Step: {}",
            if step.is_empty() { "unknown" } else { &step }
        ),
        format!(
            "- Versions: PDD {}, platform {}, agent {}",
            known_version(pdd_ver),
            known_version(
                versions
                    .and_then(|v| v.get("platform"))
                    .and_then(Value::as_str)
            ),
            known_version(
                versions
                    .and_then(|v| v.get("agent"))
                    .and_then(Value::as_str)
            ),
        ),
        format!("- Seen on this machine: {count}"),
        String::new(),
        "The detail stays in the local draft on the Autopilot machine.".to_string(),
        String::new(),
        report_marker(&fp),
    ];
    if let Some(cmd) = draft.get("command").and_then(Value::as_str) {
        if !cmd.trim().is_empty() {
            lines.insert(6, format!("- Command: {}", scrub_inline(cmd, &[])));
        }
    }
    (title, lines.join("\n"))
}

/// List local saved report drafts under `<reports_root>/drafts/*.json` (symlink-safe).
pub fn list_report_drafts(reports_root: &Path) -> Vec<Value> {
    let dir = reports_root.join("drafts");
    let Ok(entries) = fs::read_dir(&dir) else {
        return Vec::new();
    };
    let mut drafts = Vec::new();
    for entry in entries.flatten() {
        let p = entry.path();
        if p.extension().and_then(|s| s.to_str()) != Some("json") {
            continue;
        }
        let Ok(meta) = fs::symlink_metadata(&p) else {
            continue;
        };
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            continue;
        }
        if let Ok(raw) = fs::read_to_string(&p) {
            if let Ok(v) = serde_json::from_str::<Value>(&raw) {
                if v.is_object() {
                    drafts.push(v);
                }
            }
        }
    }
    drafts.sort_by(|a, b| {
        let al = a.get("lastAt").and_then(Value::as_i64).unwrap_or(0);
        let bl = b.get("lastAt").and_then(Value::as_i64).unwrap_or(0);
        bl.cmp(&al)
    });
    drafts
}

/// Persist or increment a local Autopilot report draft under `<reports_root>/drafts/`.
pub fn save_report_draft(
    reports_root: &Path,
    cause: &Value,
    step: &str,
    pdd_version: Option<&str>,
    agent: Option<&str>,
    redact_words: &[String],
    now_ms: i64,
) -> Result<(PathBuf, Value), String> {
    let drafts_dir = reports_root.join("drafts");
    assert_safe_private_dir(&drafts_dir, false, None, "report drafts dir")?;
    let kind = if cause.get("kind").and_then(Value::as_str) == Some("runtime") {
        "runtime"
    } else {
        "pdd"
    };
    let component = slug_max(
        cause
            .get("component")
            .and_then(Value::as_str)
            .unwrap_or("unknown"),
        40,
    );
    let code = slug_max(
        cause
            .get("code")
            .and_then(Value::as_str)
            .unwrap_or("unknown"),
        40,
    );
    let fp = report_fingerprint(kind, &component, &code, pdd_version);
    let file_path = drafts_dir.join(format!("{fp}.json"));
    let existing = fs::read_to_string(&file_path)
        .ok()
        .and_then(|raw| serde_json::from_str::<Value>(&raw).ok());
    let old_count = existing
        .as_ref()
        .and_then(|v| v.get("count"))
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let first_at = existing
        .as_ref()
        .and_then(|v| v.get("firstAt"))
        .and_then(Value::as_i64)
        .unwrap_or(now_ms);
    let detail_raw = cause
        .get("detail")
        .or_else(|| cause.get("text"))
        .and_then(Value::as_str)
        .unwrap_or("");
    let mut issues: Vec<u64> = Vec::new();
    let mut seen_issues = BTreeSet::new();
    for src in [existing.as_ref(), Some(cause)].into_iter().flatten() {
        if let Some(arr) = src.get("issues").and_then(Value::as_array) {
            for v in arr {
                if let Some(n) = v.as_u64().filter(|&n| n > 0) {
                    if seen_issues.insert(n) {
                        issues.push(n);
                    }
                }
            }
        }
        if let Some(n) = src.get("issue").and_then(Value::as_u64).filter(|&n| n > 0) {
            if seen_issues.insert(n) {
                issues.push(n);
            }
        }
    }
    if issues.len() > 50 {
        issues = issues.split_off(issues.len() - 50);
    }
    let mut heads: Vec<String> = Vec::new();
    let mut seen_heads = BTreeSet::new();
    for src in [existing.as_ref(), Some(cause)].into_iter().flatten() {
        if let Some(arr) = src.get("heads").and_then(Value::as_array) {
            for v in arr {
                if let Some(h) = v.as_str().map(|s| s.trim().to_ascii_lowercase()) {
                    if (7..=64).contains(&h.len())
                        && h.bytes().all(|b| b.is_ascii_hexdigit())
                        && seen_heads.insert(h.clone())
                    {
                        heads.push(h);
                    }
                }
            }
        }
        if let Some(h) = src
            .get("head")
            .and_then(Value::as_str)
            .map(|s| s.trim().to_ascii_lowercase())
        {
            if (7..=64).contains(&h.len())
                && h.bytes().all(|b| b.is_ascii_hexdigit())
                && seen_heads.insert(h.clone())
            {
                heads.push(h);
            }
        }
    }
    if heads.len() > 50 {
        heads = heads.split_off(heads.len() - 50);
    }
    let mut occurrences: Vec<Value> = existing
        .as_ref()
        .and_then(|v| v.get("occurrences"))
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    if let Some(arr) = cause
        .get("occurrences")
        .and_then(Value::as_array)
        .filter(|a| !a.is_empty())
    {
        occurrences.extend(arr.iter().cloned());
    } else {
        let mut occ = json!({ "at": now_ms });
        if let Some(&i) = issues.last() {
            occ["issue"] = json!(i);
        }
        if let Some(h) = heads.last() {
            occ["head"] = json!(h);
        }
        let step_slug = slug_max(step, 40);
        if !step_slug.is_empty() {
            occ["step"] = json!(step_slug);
        }
        occurrences.push(occ);
    }
    if occurrences.len() > 20 {
        occurrences = occurrences.split_off(occurrences.len() - 20);
    }
    let mut draft = json!({
        "fingerprint": fp,
        "kind": kind,
        "component": if component.is_empty() { "unknown" } else { &component },
        "code": if code.is_empty() { "unknown" } else { &code },
        "step": slug_max(step, 40),
        "count": old_count + 1,
        "firstAt": first_at,
        "lastAt": now_ms,
        "lastAtIso": utc_ms_to_iso(now_ms),
        "reproduced": cause.get("reproduced").and_then(Value::as_bool).unwrap_or(false)
            || existing.as_ref().and_then(|v| v.get("reproduced")).and_then(Value::as_bool).unwrap_or(false),
        "versions": {
            "pdd": pdd_version,
            "platform": std::env::consts::OS,
            "agent": agent,
        },
        "repository": REPORT_REPOSITORY,
        "labels": [if kind == "runtime" { "pdd:runtime" } else { "pdd:autopilot-report" }],
        "detail": safe_tail(detail_raw, redact_words),
        "occurrences": occurrences,
    });
    if !issues.is_empty() {
        draft["issues"] = json!(issues);
    }
    if !heads.is_empty() {
        draft["heads"] = json!(heads);
    }
    if cause.get("operatorStop").and_then(Value::as_bool) == Some(true)
        || existing
            .as_ref()
            .and_then(|v| v.get("operatorStop"))
            .and_then(Value::as_bool)
            == Some(true)
    {
        draft["operatorStop"] = json!(true);
    }
    if let Some(rr) = cause
        .get("runtimeRepo")
        .or_else(|| existing.as_ref().and_then(|v| v.get("runtimeRepo")))
        .and_then(Value::as_str)
        .filter(|s| valid_repo_slug(s))
    {
        draft["runtimeRepo"] = json!(rr);
    }
    if let Some(cmd) = cause
        .get("command")
        .or_else(|| existing.as_ref().and_then(|v| v.get("command")))
        .and_then(Value::as_str)
    {
        if !cmd.trim().is_empty() {
            draft["command"] = json!(scrub_inline(cmd, redact_words));
        }
    }
    let (title, body) = render_public_report(&draft);
    draft["title"] = json!(title);
    draft["body"] = json!(body);
    let encoded =
        serde_json::to_string_pretty(&draft).map_err(|e| format!("serialize draft: {e}"))?;
    write_atomic_private(&file_path, format!("{encoded}\n").as_bytes(), 0o700, 0o600)?;
    Ok((file_path, draft))
}

fn gh_report_api(
    method: &str,
    endpoint: &str,
    body: Option<&Value>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(Option<Value>, Option<String>), String> {
    let mut args = vec![
        "api".to_string(),
        "--include".to_string(),
        "--method".to_string(),
        method.to_string(),
        endpoint.to_string(),
    ];
    let payload_bytes = if let Some(b) = body {
        args.push("--input".to_string());
        args.push("-".to_string());
        Some(serde_json::to_vec(b).map_err(|e| format!("serialize payload: {e}"))?)
    } else {
        None
    };
    let res = run_command_with_stdin("gh", &args, cwd, env, payload_bytes.as_deref(), 30_000);
    let Some((status, link, raw_body)) = parse_gh_include_reply(res.stdout()) else {
        return Err(format!("GitHub {method} returned no reply"));
    };
    if !(200..300).contains(&status) {
        return Err(format!("GitHub {method} returned {status}"));
    }
    let val = if raw_body.trim().is_empty() {
        None
    } else {
        Some(
            serde_json::from_str::<Value>(&raw_body)
                .map_err(|e| format!("Malformed GitHub JSON: {e}"))?,
        )
    };
    static NEXT_RE: OnceLock<Regex> = OnceLock::new();
    let next = link.as_deref().and_then(|hdr| {
        NEXT_RE
            .get_or_init(|| {
                Regex::new(r#"<https://api\.github\.com/([^>]+)>;\s*rel="next""#).expect("re")
            })
            .captures(hdr)
            .and_then(|c| c.get(1))
            .map(|m| m.as_str().to_string())
    });
    Ok((val, next))
}

fn is_rejected_report_issue(row: &Value) -> Option<&'static str> {
    static REJ_RE: OnceLock<Regex> = OnceLock::new();
    if row
        .get("state_reason")
        .and_then(Value::as_str)
        .is_some_and(|s| s.eq_ignore_ascii_case("not_planned"))
    {
        return Some("closed-not-planned");
    }
    let rej_re =
        REJ_RE.get_or_init(|| Regex::new(r"(?i)^(?:invalid|wontfix|won't fix)$").expect("re"));
    if let Some(labels) = row.get("labels").and_then(Value::as_array) {
        if labels.iter().any(|l| {
            let name = l
                .as_str()
                .or_else(|| l.get("name").and_then(Value::as_str))
                .unwrap_or("");
            rej_re.is_match(name.trim())
        }) {
            return Some("labeled-invalid");
        }
    }
    None
}

fn report_issue_matches_cause(row: &Value, draft: &Value) -> bool {
    if !row.is_object() || row.get("pull_request").is_some_and(|v| !v.is_null()) {
        return false;
    }
    let kind = if draft.get("kind").and_then(Value::as_str) == Some("runtime") {
        "runtime"
    } else {
        "pdd"
    };
    let component = slug_max(
        draft
            .get("component")
            .and_then(Value::as_str)
            .unwrap_or("unknown"),
        40,
    );
    let code = slug_max(
        draft
            .get("code")
            .and_then(Value::as_str)
            .unwrap_or("unknown"),
        40,
    );
    let name = if kind == "runtime" { "Runtime" } else { "PDD" };
    let body = row.get("body").and_then(Value::as_str).unwrap_or("");
    let title = row.get("title").and_then(Value::as_str).unwrap_or("");
    let fp = draft
        .get("fingerprint")
        .and_then(Value::as_str)
        .unwrap_or("");
    let exact_marker = report_marker(fp);
    let cross_marker = format!("<!-- pdd:autopilot-report:{kind}.{component}.{code}.");
    let title_prefix = format!("Autopilot report: {name} {component} {code} (");
    if (!fp.is_empty() && body.contains(&exact_marker))
        || body.contains(&cross_marker)
        || title.starts_with(&title_prefix)
    {
        return true;
    }
    body.contains(&format!("- Kind: {kind}"))
        && body.contains(&format!("- Component: {component}"))
        && body.contains(&format!("- Error code: {code}"))
}

/// Send one saved local report draft via `gh api` with cross-version deduplication,
/// rejection checks, closed-issue reopening, and local ledger tracking (`sendReportDraft`).
pub fn send_report_draft(
    reports_root: &Path,
    fingerprint: &str,
    runtime_repo: Option<&str>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    now_ms: i64,
) -> (i32, String) {
    let file_path = reports_root
        .join("drafts")
        .join(format!("{fingerprint}.json"));
    let Ok(raw) = fs::read_to_string(&file_path) else {
        return (
            1,
            format!(
                "No local report draft {fingerprint}. Run pdd autopilot report to list drafts."
            ),
        );
    };
    let Ok(draft) = serde_json::from_str::<Value>(&raw) else {
        return (
            1,
            format!(
                "No local report draft {fingerprint}. Run pdd autopilot report to list drafts."
            ),
        );
    };
    if draft.get("fingerprint").and_then(Value::as_str) != Some(fingerprint) {
        return (
            1,
            format!(
                "No local report draft {fingerprint}. Run pdd autopilot report to list drafts."
            ),
        );
    }

    let kind = if draft.get("kind").and_then(Value::as_str) == Some("runtime") {
        "runtime"
    } else {
        "pdd"
    };
    let label = if kind == "runtime" {
        "pdd:runtime"
    } else {
        "pdd:autopilot-report"
    };
    let dest_candidate = runtime_repo.or_else(|| draft.get("runtimeRepo").and_then(Value::as_str));
    let repository = if kind == "runtime"
        && dest_candidate.is_some_and(valid_repo_slug)
        && gh_report_api(
            "GET",
            &format!("repos/{}", dest_candidate.unwrap_or_default()),
            None,
            cwd,
            env,
        )
        .is_ok()
    {
        dest_candidate.unwrap_or(REPORT_REPOSITORY).to_string()
    } else {
        REPORT_REPOSITORY.to_string()
    };

    let enc_label = label.replace(':', "%3A");
    let mut endpoint = Some(format!(
        "repos/{repository}/issues?state=all&labels={enc_label}&per_page=100"
    ));
    let mut matches: Vec<Value> = Vec::new();
    for _ in 0..5 {
        let Some(ep) = endpoint.take() else {
            break;
        };
        let (val, next) = match gh_report_api("GET", &ep, None, cwd, env) {
            Ok(v) => v,
            Err(err) => return (1, format!("Report not sent: {err}. The draft stays.")),
        };
        if let Some(arr) = val.as_ref().and_then(Value::as_array) {
            for row in arr {
                if report_issue_matches_cause(row, &draft) {
                    matches.push(row.clone());
                }
            }
        }
        if matches
            .iter()
            .any(|r| r.get("state").and_then(Value::as_str) == Some("open"))
        {
            break;
        }
        endpoint = next;
    }

    let ledger_path = reports_root.join("ledger.json");
    let mut ledger = fs::read_to_string(&ledger_path)
        .ok()
        .and_then(|s| serde_json::from_str::<Value>(&s).ok())
        .filter(|v| v.is_object())
        .unwrap_or_else(|| json!({ "filed": [], "seen": {} }));
    if !ledger.get("filed").is_some_and(Value::is_array) {
        ledger["filed"] = json!([]);
    }
    if !ledger.get("seen").is_some_and(Value::is_object) {
        ledger["seen"] = json!({});
    }
    let save_ledger = |val: &Value| -> Result<(), String> {
        let encoded = serde_json::to_string_pretty(val).map_err(|e| e.to_string())?;
        write_atomic_private(
            &ledger_path,
            format!("{encoded}\n").as_bytes(),
            0o700,
            0o600,
        )
        .map_err(|e| e.to_string())
    };
    let remove_draft = |path: &Path| {
        if let Err(err) = fs::remove_file(path) {
            if err.kind() != std::io::ErrorKind::NotFound {
                // Draft already sent on GitHub; cleanup error does not undo the remote post.
            }
        }
    };

    let open_match = matches
        .iter()
        .find(|r| r.get("state").and_then(Value::as_str) == Some("open"));
    let rejected_closed = matches.iter().find(|r| {
        r.get("state").and_then(Value::as_str) == Some("closed")
            && is_rejected_report_issue(r).is_some()
    });
    let closed_match = matches
        .iter()
        .filter(|r| r.get("state").and_then(Value::as_str) == Some("closed"))
        .max_by_key(|r| r.get("number").and_then(Value::as_u64).unwrap_or(0));
    let matched = open_match.or(rejected_closed).or(closed_match);

    let (title, body) = render_public_report(&draft);

    if let Some(found) = matched {
        let num = found.get("number").and_then(Value::as_u64).unwrap_or(0);
        let issue_ref = format!("{repository}#{num}");
        if is_rejected_report_issue(found).is_some() {
            return (
                1,
                format!("Report {issue_ref} was closed as not planned or marked invalid; human review required. The draft stays."),
            );
        }
        if found.get("state").and_then(Value::as_str) == Some("closed") {
            if let Err(err) = gh_report_api(
                "PATCH",
                &format!("repos/{repository}/issues/{num}"),
                Some(&json!({ "state": "open" })),
                cwd,
                env,
            ) {
                return (1, format!("Report not sent: {err}. The draft stays."));
            }
            let comment = format!(
                "Reopened automatically because this cause occurred again at {}.\n\n{body}",
                utc_ms_to_iso(now_ms)
            );
            if let Err(err) = gh_report_api(
                "POST",
                &format!("repos/{repository}/issues/{num}/comments"),
                Some(&json!({ "body": comment })),
                cwd,
                env,
            ) {
                return (1, format!("Report not sent: {err}. The draft stays."));
            }
            ledger["seen"][fingerprint] = json!(now_ms);
            if let Err(err) = save_ledger(&ledger) {
                return (
                    1,
                    format!("Reopened {issue_ref}, but ledger save failed: {err}"),
                );
            }
            remove_draft(&file_path);
            return (0, format!("Reopened {issue_ref}."));
        }

        let last_seen = ledger["seen"]
            .get(fingerprint)
            .and_then(Value::as_i64)
            .unwrap_or(i64::MIN);
        if now_ms.saturating_sub(last_seen) >= DAY_MS {
            let comment = format!(
                "Seen again on one more Autopilot machine run at {}.\n\n{}",
                utc_ms_to_iso(now_ms),
                report_marker(fingerprint)
            );
            if let Err(err) = gh_report_api(
                "POST",
                &format!("repos/{repository}/issues/{num}/comments"),
                Some(&json!({ "body": comment })),
                cwd,
                env,
            ) {
                return (1, format!("Report not sent: {err}. The draft stays."));
            }
            ledger["seen"][fingerprint] = json!(now_ms);
            if let Err(err) = save_ledger(&ledger) {
                return (
                    1,
                    format!("Counted on {issue_ref}, but ledger save failed: {err}"),
                );
            }
        }
        remove_draft(&file_path);
        return (0, format!("Counted on {issue_ref}."));
    }

    let created = match gh_report_api(
        "POST",
        &format!("repos/{repository}/issues"),
        Some(&json!({
            "title": title,
            "body": body,
            "labels": [label],
        })),
        cwd,
        env,
    ) {
        Ok((Some(v), _)) => v,
        Ok((None, _)) => {
            return (
                1,
                "Report not sent: empty GitHub response. The draft stays.".to_string(),
            )
        }
        Err(err) => return (1, format!("Report not sent: {err}. The draft stays.")),
    };
    let num = created.get("number").and_then(Value::as_u64).unwrap_or(0);
    if let Some(arr) = ledger.get_mut("filed").and_then(Value::as_array_mut) {
        arr.retain(|row| {
            row.get("at")
                .and_then(Value::as_i64)
                .is_some_and(|t| now_ms - t < DAY_MS)
        });
        arr.push(json!({ "fingerprint": fingerprint, "number": num, "at": now_ms }));
    }
    if let Err(err) = save_ledger(&ledger) {
        return (
            1,
            format!("Filed {repository}#{num}, but ledger save failed: {err}"),
        );
    }
    remove_draft(&file_path);
    (0, format!("Filed {repository}#{num}."))
}

/// Summarize conversion drops by owner across a list of history/drop rows.
pub fn summarize_conversion_drops(rows: &[Value], now_ms: i64, window_days: i64) -> Value {
    let cutoff = now_ms - window_days.max(1) * DAY_MS;
    let mut by_owner: BTreeMap<String, usize> = [
        "pdd",
        "runtime",
        "content",
        "quota_or_service",
        "operator",
        "person_decision",
    ]
    .into_iter()
    .map(|k| (k.to_string(), 0))
    .collect();
    let mut total = 0usize;
    let mut merged = 0usize;
    for row in rows {
        let at = row.get("at").and_then(Value::as_i64).unwrap_or(now_ms);
        if at < cutoff {
            continue;
        }
        total += 1;
        let outcome = row.get("outcome").and_then(Value::as_str).unwrap_or("");
        if outcome == "merged" {
            merged += 1;
            continue;
        }
        let owner = if outcome == "needs-person" {
            "person_decision".to_string()
        } else if let Some(nd) = classify_non_defect(row) {
            nd.owner
        } else if row.get("owner").and_then(Value::as_str) == Some("runtime") {
            "runtime".to_string()
        } else {
            "pdd".to_string()
        };
        *by_owner.entry(owner).or_insert(0) += 1;
    }
    let zero_edit_rate = if total > 0 {
        ((merged as f64 / total as f64) * 1000.0).round() / 10.0
    } else {
        0.0
    };
    json!({
        "total": total,
        "merged": merged,
        "zeroEditRatePct": zero_edit_rate,
        "target": "90-95%",
        "dropsByOwner": by_owner,
    })
}
