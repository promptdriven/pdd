// Prompt: prompts/cli/secret-redaction.prompt.md

use percent_encoding::percent_decode_str;
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, OnceLock};
use url::Url;

fn remembered_store() -> &'static Mutex<BTreeSet<String>> {
    static STORE: OnceLock<Mutex<BTreeSet<String>>> = OnceLock::new();
    STORE.get_or_init(|| Mutex::new(BTreeSet::new()))
}

pub fn remember_secret(value: &str) {
    if !value.is_empty() {
        if let Ok(mut guard) = remembered_store().lock() {
            guard.insert(value.to_string());
        }
    }
}

pub fn remember_secrets(values: &[String]) {
    for value in values {
        remember_secret(value);
    }
}

fn secret_name_regex() -> &'static Regex {
    static SECRET_NAME_RE: OnceLock<Regex> = OnceLock::new();
    SECRET_NAME_RE.get_or_init(|| {
        Regex::new(
            r"(?i)token|secret|password|passwd|credential|authorization|cookie|api[_-]?key|_key$",
        )
        .expect("valid regex")
    })
}

fn is_non_secret_flag_value(v: &str) -> bool {
    let value = v.trim();
    ["true", "false", "0", "1", "yes", "no", "on", "off"]
        .iter()
        .any(|flag| value.eq_ignore_ascii_case(flag))
}

fn is_json_metadata_key(key: &str) -> bool {
    let lower = key.to_ascii_lowercase();
    lower.starts_with("is_")
        || lower.starts_with("has_")
        || lower.ends_with("_count")
        || lower.ends_with("_seconds")
        || lower.ends_with("_secs")
        || lower.ends_with("_ms")
        || lower.ends_with("_type")
        || lower.ends_with("_email")
}

fn is_json_secret_key(key: &str) -> bool {
    (key.eq_ignore_ascii_case("key") || secret_name_regex().is_match(key))
        && !is_json_metadata_key(key)
}

pub fn known_secret_values(
    env: &BTreeMap<String, String>,
    extra_secrets: &[String],
) -> Vec<String> {
    let name_re = secret_name_regex();
    let mut known = collect_known_secrets(extra_secrets);
    for (k, v) in env {
        if !v.is_empty() && !is_non_secret_flag_value(v) && name_re.is_match(k) {
            known.push(v.clone());
        }
    }
    known.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    known.dedup();
    known
}

const MAX_JSON_SECRET_DEPTH: usize = 16;

fn remember_secrets_from_json_inner(value: &Value, depth: usize) {
    if depth >= MAX_JSON_SECRET_DEPTH {
        return;
    }
    match value {
        Value::Object(obj) => {
            for (k, v) in obj {
                if is_json_secret_key(k) {
                    if let Some(s) = v.as_str() {
                        remember_secret(s);
                    }
                }
                remember_secrets_from_json_inner(v, depth + 1);
            }
        }
        Value::Array(items) => {
            for item in items {
                remember_secrets_from_json_inner(item, depth + 1);
            }
        }
        _ => {}
    }
}

pub fn remember_secrets_from_json(value: &Value) {
    remember_secrets_from_json_inner(value, 0);
}

pub fn strip_ansi(text: &str) -> String {
    static ANSI_RE: OnceLock<Regex> = OnceLock::new();
    let re = ANSI_RE.get_or_init(|| Regex::new(r"\x1b\[[0-9;?]*[ -/]*[@-~]").expect("valid regex"));
    re.replace_all(text, "").into_owned()
}

pub fn clean_text(value: &str, secrets: &[String], mask_paths: bool) -> String {
    let mut text: String = strip_ansi(value)
        .chars()
        .map(|ch| {
            let code = ch as u32;
            if code <= 0x1f || (0x7f..=0x9f).contains(&code) {
                ' '
            } else {
                ch
            }
        })
        .collect();
    for secret in secrets {
        if !secret.is_empty() {
            text = text.replace(secret, "[secret]");
        }
    }
    if mask_paths {
        text = mask_server_paths(&text);
    }
    text.trim().to_string()
}

fn mask_server_paths(text: &str) -> String {
    static PATH_RE: OnceLock<Regex> = OnceLock::new();
    let re = PATH_RE.get_or_init(|| {
        Regex::new(r#"/(?:home|Users|srv|var|tmp|private|opt|mnt|workspace|usr|etc)/[^\s"'<>)\]]*"#)
            .expect("valid regex")
    });
    let mut out = String::with_capacity(text.len());
    let mut last = 0;
    let bytes = text.as_bytes();
    for m in re.find_iter(text) {
        let prev_blocks = m.start() > 0 && {
            let prev = bytes[m.start() - 1];
            prev.is_ascii_alphanumeric() || matches!(prev, b'_' | b'.' | b':' | b'/' | b'-')
        };
        if prev_blocks {
            continue;
        }
        out.push_str(&text[last..m.start()]);
        out.push_str("<server path>");
        last = m.end();
    }
    out.push_str(&text[last..]);
    out
}

pub fn cause_text(value: &str, secrets: &[String]) -> String {
    static TOKENS_RE: OnceLock<Regex> = OnceLock::new();
    let re = TOKENS_RE.get_or_init(|| {
        Regex::new(r"\b(?:gh[pousr]_[A-Za-z0-9_]+|github_pat_[A-Za-z0-9_]+|sk-[A-Za-z0-9_-]{12,})\b|Bearer\s+\S+")
            .expect("valid regex")
    });
    let first = value
        .split('\n')
        .map(|part| clean_text(part.trim_end_matches('\r'), secrets, false))
        .find(|s| !s.is_empty())
        .unwrap_or_default();
    let masked = re.replace_all(&first, "[secret]");
    masked.chars().take(300).collect()
}

pub const CODEX_CHILD_ENV_KEYS: &[&str] = &[
    "OPENAI_API_KEY",
    "CODEX_API_KEY",
    "CODEX_ACCESS_TOKEN",
    "OPENAI_BASE_URL",
    "PDD_CODEX_GATEWAY_GRANT",
    "CODEX_CONNECTORS_TOKEN",
];

pub fn scrub_child_env(env: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    static SCRUB_RE: OnceLock<Regex> = OnceLock::new();
    let re = SCRUB_RE.get_or_init(|| {
        Regex::new(&format!(
            "(?i){}",
            include_str!("../../../runtime-jit/child-env-pattern.txt").trim()
        ))
        .expect("valid regex")
    });
    env.iter()
        .filter(|(k, _)| !re.is_match(k))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

fn collect_known_secrets(extra_secrets: &[String]) -> Vec<String> {
    let name_re = secret_name_regex();
    let mut known: Vec<String> = Vec::new();
    if let Ok(guard) = remembered_store().lock() {
        known.extend(guard.iter().cloned());
    }
    known.extend(extra_secrets.iter().filter(|s| !s.is_empty()).cloned());
    for (raw_k, raw_v) in std::env::vars_os() {
        let k = raw_k.to_string_lossy();
        let v = raw_v.to_string_lossy();
        if !v.is_empty() && !is_non_secret_flag_value(&v) && name_re.is_match(&k) {
            known.push(v.into_owned());
        }
    }
    known.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    known.dedup();
    known
}

fn redact_malformed_url(raw: &str, url_key_re: &Regex) -> String {
    static MALFORMED_USERINFO_RE: OnceLock<Regex> = OnceLock::new();
    let userinfo_re = MALFORMED_USERINFO_RE
        .get_or_init(|| Regex::new(r"(?i)(https?://)[^\s/?#]+@").expect("valid regex"));
    let stripped = userinfo_re.replace(raw, "${1}[redacted]@").into_owned();
    let Some(q_idx) = stripped.find('?') else {
        return stripped;
    };
    let (prefix, rest) = stripped.split_at(q_idx + 1);
    let (query, fragment) = match rest.find('#') {
        Some(hash_idx) => (&rest[..hash_idx], &rest[hash_idx..]),
        None => (rest, ""),
    };
    let mut changed = false;
    let redacted_query: Vec<String> = query
        .split('&')
        .map(|part| {
            if let Some((k, _)) = part.split_once('=') {
                let decoded_k = percent_decode_str(k).decode_utf8_lossy();
                if url_key_re.is_match(k) || url_key_re.is_match(&decoded_k) {
                    changed = true;
                    return format!("{k}=[redacted]");
                }
            }
            part.to_string()
        })
        .collect();
    if changed {
        format!("{prefix}{}{fragment}", redacted_query.join("&"))
    } else {
        stripped
    }
}

fn redact_url_secrets(input: &str) -> String {
    static URL_RE: OnceLock<Regex> = OnceLock::new();
    static URL_KEY_RE: OnceLock<Regex> = OnceLock::new();
    let url_re =
        URL_RE.get_or_init(|| Regex::new(r#"(?i)https?://[^\s"'<>]+"#).expect("valid regex"));
    let url_key_re = URL_KEY_RE.get_or_init(|| {
        Regex::new(r"(?i)token|password|secret|api[_-]?key|authorization|cookie|credential|^(?:key|auth|signature|sig)$")
            .expect("valid regex")
    });
    url_re
        .replace_all(input, |caps: &regex::Captures<'_>| {
            let raw = &caps[0];
            if let Ok(mut parsed) = Url::parse(raw) {
                let mut changed = false;
                if !parsed.username().is_empty() || parsed.password().is_some() {
                    let _ = parsed.set_username("");
                    let _ = parsed.set_password(None);
                    changed = true;
                }
                let pairs: Vec<(String, String)> = parsed
                    .query_pairs()
                    .map(|(k, v)| (k.into_owned(), v.into_owned()))
                    .collect();
                if pairs.iter().any(|(k, _)| url_key_re.is_match(k)) {
                    let mut qp = parsed.query_pairs_mut();
                    qp.clear();
                    for (k, v) in pairs {
                        if url_key_re.is_match(&k) {
                            qp.append_pair(&k, "[redacted]");
                        } else {
                            qp.append_pair(&k, &v);
                        }
                    }
                    changed = true;
                }
                if changed {
                    return parsed.to_string();
                }
                return raw.to_string();
            }
            redact_malformed_url(raw, url_key_re)
        })
        .into_owned()
}

fn is_auth_scheme_prose_word(candidate: &str) -> bool {
    let trimmed = candidate.trim_end_matches(|c: char| {
        matches!(
            c,
            '.' | ',' | ';' | ':' | '!' | '?' | ')' | ']' | '"' | '\''
        )
    });
    if trimmed.is_empty() || !trimmed.bytes().all(|b| b.is_ascii_alphabetic()) {
        return false;
    }
    matches!(
        trimmed.to_ascii_lowercase().as_str(),
        "token"
            | "tokens"
            | "auth"
            | "authentication"
            | "authorization"
            | "header"
            | "headers"
            | "credential"
            | "credentials"
            | "scheme"
            | "prefix"
            | "format"
            | "mode"
            | "access"
            | "flow"
    )
}

fn redact_token_patterns(input: &str) -> String {
    static PEM_RE: OnceLock<Regex> = OnceLock::new();
    static AUTH_LINE_RE: OnceLock<Regex> = OnceLock::new();
    static TOKEN_RE: OnceLock<Regex> = OnceLock::new();
    static BEARER_RE: OnceLock<Regex> = OnceLock::new();
    static KV_RE: OnceLock<Regex> = OnceLock::new();

    let pem_re = PEM_RE.get_or_init(|| {
        Regex::new(r"(?s)-----BEGIN [^-]*PRIVATE KEY-----.*?(?:-----END [^-]*PRIVATE KEY-----|$)")
            .expect("valid regex")
    });
    let out = pem_re.replace_all(input, "[redacted]").into_owned();

    let auth_re = AUTH_LINE_RE.get_or_init(|| {
        Regex::new(r#"(?i)\b(authorization)["']?\s*[:=]\s*[^\r\n]+"#).expect("valid regex")
    });
    let out = auth_re.replace_all(&out, "$1=[redacted]").into_owned();

    let tok_re = TOKEN_RE.get_or_init(|| {
        Regex::new(r"\b(?:gh[pousr]_[A-Za-z0-9_]+|github_pat_[A-Za-z0-9_]+|sk-[A-Za-z0-9_-]{12,}|pddg_[A-Za-z0-9_-]{12,}|rt_[A-Za-z0-9_.-]{12,}|eyJ[A-Za-z0-9_-]+\.eyJ[A-Za-z0-9_-]+\.[A-Za-z0-9_-]+|AIza[A-Za-z0-9_-]+|ya29\.[A-Za-z0-9_.-]+)\b")
            .expect("valid regex")
    });
    let out = tok_re.replace_all(&out, "[redacted]").into_owned();

    let bearer_re = BEARER_RE
        .get_or_init(|| Regex::new(r"(?i)\b(?:Bearer|Basic)\s+(\S+)").expect("valid regex"));
    let out = bearer_re
        .replace_all(&out, |caps: &regex::Captures<'_>| {
            if is_auth_scheme_prose_word(&caps[1]) {
                caps[0].to_string()
            } else {
                "[redacted]".to_string()
            }
        })
        .into_owned();

    let kv_re = KV_RE.get_or_init(|| {
        Regex::new(r#"(?i)\b(key|token|password|secret|api[_-]?key|authorization|cookie|credential)["']?\s*[:=]\s*(?:"(?:\\.|[^"\\])*(?:"|$)|'(?:\\.|[^'\\])*(?:'|$)|[^\s,;]+)"#)
            .expect("valid regex")
    });
    kv_re.replace_all(&out, "$1=[redacted]").into_owned()
}

fn strip_disallowed_control_chars(input: &str) -> String {
    input
        .chars()
        .filter(|&ch| {
            let c = ch as u32;
            !((c <= 0x08)
                || c == 0x0b
                || c == 0x0c
                || (0x0e..=0x1f).contains(&c)
                || (0x7f..=0x9f).contains(&c))
        })
        .collect()
}

pub fn redact_secrets(value: &str, extra_secrets: &[String]) -> String {
    let known = collect_known_secrets(extra_secrets);
    redact_with_known_secrets(value, &known)
}

fn replace_known_secrets_single_pass(value: &str, known: &[String]) -> String {
    const PLACEHOLDER: &str = "[redacted]";
    if known.is_empty()
        || !known
            .iter()
            .any(|s| !s.is_empty() && value.contains(s.as_str()))
    {
        return value.to_string();
    }
    let mut out = String::with_capacity(value.len());
    let mut i = 0;
    while i < value.len() {
        let rest = &value[i..];
        // Match any secret strictly longer than the placeholder first (e.g. a secret starting
        // with `[redacted]`), then preserve existing `[redacted]` spans verbatim so short
        // secrets such as `"ed"` never re-match inside already-redacted placeholders.
        if let Some(matched) = known
            .iter()
            .find(|s| s.len() > PLACEHOLDER.len() && rest.starts_with(s.as_str()))
        {
            out.push_str(PLACEHOLDER);
            i += matched.len();
            continue;
        }
        if rest.starts_with(PLACEHOLDER) {
            out.push_str(PLACEHOLDER);
            i += PLACEHOLDER.len();
            continue;
        }
        if let Some(matched) = known
            .iter()
            .find(|s| !s.is_empty() && rest.starts_with(s.as_str()))
        {
            out.push_str(PLACEHOLDER);
            i += matched.len();
            continue;
        }
        let ch = rest.chars().next().expect("non-empty slice");
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn redact_with_known_secrets(value: &str, known: &[String]) -> String {
    let out = replace_known_secrets_single_pass(value, known);
    let out = redact_url_secrets(&out);
    let out = redact_token_patterns(&out);
    strip_disallowed_control_chars(&out)
}

/// Redact string values before serialization while preserving the JSON structure.
pub fn redact_json_value(value: &Value, extra_secrets: &[String]) -> Value {
    let known = collect_known_secrets(extra_secrets);
    redact_json_with_known_secrets(value, &known)
}

fn redact_json_with_known_secrets(value: &Value, known: &[String]) -> Value {
    match value {
        Value::Object(obj) => Value::Object(
            obj.iter()
                .map(|(key, value)| {
                    let redacted_key = redact_with_known_secrets(key, known);
                    let redacted =
                        if (value.is_string() || value.is_number()) && is_json_secret_key(key) {
                            Value::String("[redacted]".to_string())
                        } else {
                            redact_json_with_known_secrets(value, known)
                        };
                    (redacted_key, redacted)
                })
                .collect(),
        ),
        Value::Array(items) => Value::Array(
            items
                .iter()
                .map(|item| redact_json_with_known_secrets(item, known))
                .collect(),
        ),
        Value::String(s) => Value::String(redact_with_known_secrets(s, known)),
        _ => value.clone(),
    }
}

pub fn build_line_starts(text: &str) -> Vec<usize> {
    let mut starts = vec![0usize];
    for (i, b) in text.bytes().enumerate() {
        if b == b'\n' {
            starts.push(i + 1);
        }
    }
    starts
}

pub fn line_number_at(line_starts: &[usize], index: usize) -> usize {
    let mut lo = 0usize;
    let mut hi = line_starts.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if line_starts[mid] <= index {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo.max(1)
}

pub fn format_teaching_detail(invariant: &str, fix: &str, rerun: &str) -> String {
    let inv = invariant.trim().trim_end_matches('.');
    let fx = fix.trim().trim_end_matches('.');
    let rr = if rerun.trim().is_empty() {
        "pdd lint"
    } else {
        rerun.trim()
    };
    let mut parts = Vec::new();
    if !inv.is_empty() {
        parts.push(format!("{inv}."));
    }
    if !fx.is_empty() {
        parts.push(format!("Fix: {fx}."));
    }
    if !rr.is_empty() {
        parts.push(format!("Rerun: `{rr}`."));
    }
    parts.join(" ")
}

pub struct DiagnosticSpec<'a> {
    pub category: &'a str,
    pub file_path: &'a str,
    pub line: usize,
    pub code: &'a str,
    pub detail: &'a str,
    pub fix: Option<&'a str>,
    pub rerun: Option<&'a str>,
}

pub fn format_diagnostic_line(spec: &DiagnosticSpec<'_>, severity: &str) -> String {
    static FIX_RE: OnceLock<Regex> = OnceLock::new();
    let fix_re = FIX_RE.get_or_init(|| Regex::new(r"(?i)\bFix:\s").expect("valid regex"));
    let prefix = if severity == "error" {
        "Error"
    } else {
        "Warning"
    };
    let rr = spec.rerun.unwrap_or("pdd lint");
    let rendered_detail = if let Some(fx) = spec.fix {
        if !fx.is_empty() && !fix_re.is_match(spec.detail) {
            format_teaching_detail(spec.detail, fx, rr)
        } else {
            spec.detail.to_string()
        }
    } else if severity == "error" && !fix_re.is_match(spec.detail) {
        let guide_hint = if spec.category == "Story hygiene" {
            "stories.md"
        } else if spec.category == "prompt" || spec.category == "native-only port parity" {
            "prompting.md"
        } else {
            "verification.md"
        };
        let fallback_fix = if spec.category == "custom rule" {
            format!(
                "Update {}:{} to satisfy custom rule \"{}\"",
                spec.file_path, spec.line, spec.code
            )
        } else {
            format!(
                "Update {}:{} to fix {} rule \"{}\" (see the pdd skill reference {guide_hint}, or run pdd help prompting)",
                spec.file_path, spec.line, spec.category, spec.code
            )
        };
        format_teaching_detail(spec.detail, &fallback_fix, rr)
    } else {
        spec.detail.to_string()
    };
    format!(
        "{prefix}: {}: {}:{} [{}] {rendered_detail}",
        spec.category, spec.file_path, spec.line, spec.code
    )
}
