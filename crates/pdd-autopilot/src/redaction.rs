//! Fail-closed outbound and JSONL secret redaction matching `src/autopilot/secret-redaction.mjs`.

use pdd_infra::fs_safe::resolve_pdd_state_base;
use pdd_infra::redact::{redact_secrets, remember_secrets};
use regex::{Captures, Regex};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::OnceLock;

pub const FAIL_CLOSED_REDACTED: &str = "[redaction-failed: output suppressed]";
const MAX_JSON_DEPTH: usize = 32;

pub fn autopilot_state_root(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_pdd_state_base(env).join("autopilot")
}

fn env_secret_key_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^pdd_codex_gateway_grant$|token|secret|password|passwd|credential|authorization|cookie|api[_-]?key|_key$|webhook|private[_-]?key|signing[_-]?key|access[_-]?key|dsn")
            .expect("valid re")
    })
}

fn token_count_key_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|[_-])(?:tokens|token[_-]?count)$").expect("valid re"))
}

fn is_registrable_secret(v: &str) -> bool {
    let t = v.trim();
    if t.len() < 4 {
        return false;
    }
    !matches!(
        t.to_ascii_lowercase().as_str(),
        "0" | "1" | "true" | "false" | "yes" | "no"
    )
}

fn collect_safe_secrets(env: &BTreeMap<String, String>, extra: &[String]) -> Vec<String> {
    let mut set = BTreeSet::new();
    for (k, v) in env {
        if env_secret_key_re().is_match(k)
            && is_registrable_secret(v)
            && !(token_count_key_re().is_match(k) && v.trim().bytes().all(|b| b.is_ascii_digit()))
        {
            set.insert(v.clone());
        }
    }
    for v in extra {
        if is_registrable_secret(v) {
            set.insert(v.clone());
        }
    }
    set.into_iter().collect()
}

fn strip_ansi_sequences(text: &str) -> String {
    static CSI_RE: OnceLock<Regex> = OnceLock::new();
    static OSC_RE: OnceLock<Regex> = OnceLock::new();
    let csi =
        CSI_RE.get_or_init(|| Regex::new(r"\x1b\[[0-9:;<=>?]*[ -/]*[@-~]").expect("valid csi re"));
    let osc = OSC_RE.get_or_init(|| {
        Regex::new(r"\x1b\][^\x07\x1b\r\n]*(?:\x07|\x1b\\)").expect("valid osc re")
    });
    let no_csi = csi.replace_all(text, "");
    osc.replace_all(&no_csi, "").into_owned()
}

pub(crate) fn strip_unsafe_control_chars(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for ch in text.chars() {
        let code = ch as u32;
        let is_bidi = (0x202a..=0x202e).contains(&code) || (0x2066..=0x2069).contains(&code);
        if is_bidi {
            continue;
        }
        if code == 0x09
            || code == 0x0a
            || (code >= 0x20 && code != 0x7f && !(0x80..=0x9f).contains(&code))
        {
            out.push(ch);
        }
    }
    out
}

fn scrub_credential_urls(text: &str) -> String {
    static CRED_URL_RE: OnceLock<Regex> = OnceLock::new();
    let re = CRED_URL_RE.get_or_init(|| {
        Regex::new(r#"(?i)(^|[^a-z0-9+.-])([a-z][a-z0-9+.-]{0,31}://)[^\s/@"'<>:]*:[^\s/@"'<>]*@"#)
            .expect("valid cred url re")
    });
    re.replace_all(text, "$1$2[redacted]@").into_owned()
}

fn scrub_url_fragments(text: &str) -> String {
    static URL_FRAG_RE: OnceLock<Regex> = OnceLock::new();
    static FRAG_SEC_RE: OnceLock<Regex> = OnceLock::new();
    let frag_re = URL_FRAG_RE.get_or_init(|| Regex::new(r#"#[^\s"'<>]+"#).expect("valid frag re"));
    let sec_re = FRAG_SEC_RE.get_or_init(|| {
        Regex::new(r#"(?i)([#&][A-Za-z0-9_-]{0,40}(?:access_token|refresh_token|id_token|token|api[_-]?key|secret|password|auth)=)[^&#\s"'<>]+"#)
            .expect("valid frag sec re")
    });
    frag_re
        .replace_all(text, |caps: &Captures<'_>| {
            sec_re.replace_all(&caps[0], "${1}[redacted]").into_owned()
        })
        .into_owned()
}

fn scrub_prefixed_kv(text: &str) -> String {
    static KV_RE: OnceLock<Regex> = OnceLock::new();
    let re = KV_RE.get_or_init(|| {
        Regex::new(
            r#"(?i)(^|[^A-Za-z0-9_])(pdd_codex_gateway_grant|(?:[A-Za-z0-9_][A-Za-z0-9_-]{0,63})?_(?:token|secret|password|passwd|credential|cookie|auth|(?:api|private|signing|access|secret|encryption|master|auth|session|webhook)[_-]key)|(?:api|private|signing|access|secret|encryption|master|auth|session|webhook)[_-]key)["']?\s*[:=]\s*(?:"(?:\\.|[^"\\])*(?:"|\\?$)|'(?:\\.|[^'\\])*(?:'|\\?$)|[^\s,;&"'<>]+)"#,
        )
        .expect("valid kv re")
    });
    re.replace_all(text, "$1$2=[redacted]").into_owned()
}

fn scrub_known_tokens(text: &str) -> String {
    static SLACK_WH_RE: OnceLock<Regex> = OnceLock::new();
    static DISCORD_WH_RE: OnceLock<Regex> = OnceLock::new();
    static GH_TOK_RE: OnceLock<Regex> = OnceLock::new();
    static SLACK_TOK_RE: OnceLock<Regex> = OnceLock::new();
    static AWS_KEY_RE: OnceLock<Regex> = OnceLock::new();

    let s1 = SLACK_WH_RE
        .get_or_init(|| {
            Regex::new(r#"(?i)https?://hooks\.slack(?:-gov)?\.com(?::\d+)?/(?:services|workflows|triggers)/[^\s"'<>)\]]+"#)
                .expect("valid re")
        })
        .replace_all(text, "[redacted]");
    let s2 = DISCORD_WH_RE
        .get_or_init(|| {
            Regex::new(r#"(?i)https?://(?:(?:canary|ptb)\.)?discord(?:app)?\.com(?::\d+)?/api/(?:v\d+/)?webhooks/[^\s"'<>)\]]+"#)
                .expect("valid re")
        })
        .replace_all(&s1, "[redacted]");
    let s3 = scrub_credential_urls(&s2);
    let s4 = scrub_url_fragments(&s3);
    let s5 = scrub_prefixed_kv(&s4);
    let s6 = GH_TOK_RE
        .get_or_init(|| {
            Regex::new(r"(^|[^A-Za-z0-9])(?:gh[pousr]_|github_pat_)[A-Za-z0-9_]+")
                .expect("valid re")
        })
        .replace_all(&s5, "$1[redacted]");
    let s7 = SLACK_TOK_RE
        .get_or_init(|| {
            Regex::new(r"(^|[^A-Za-z0-9])xox[baprs]-[A-Za-z0-9-]{10,}($|[^A-Za-z0-9])")
                .expect("valid re")
        })
        .replace_all(&s6, "$1[redacted]$2");
    AWS_KEY_RE
        .get_or_init(|| {
            Regex::new(r"(^|[^A-Za-z0-9])(?:AKIA|ASIA)[0-9A-Z]{16}($|[^A-Za-z0-9])")
                .expect("valid re")
        })
        .replace_all(&s7, "$1[redacted]$2")
        .into_owned()
}

pub fn register_env_secrets(env: &BTreeMap<String, String>, extra_secrets: &[String]) -> usize {
    let collected = collect_safe_secrets(env, extra_secrets);
    if !collected.is_empty() {
        remember_secrets(&collected);
    }
    collected.len()
}

pub fn redact_outbound(text: &str, extra_secrets: &[String]) -> String {
    let normalized = text.replace("\r\n", "\n");
    let stripped = strip_unsafe_control_chars(&strip_ansi_sequences(&normalized));
    let mut env_map = BTreeMap::new();
    for (k, v) in std::env::vars() {
        env_map.insert(k, v);
    }
    let extra = collect_safe_secrets(&env_map, extra_secrets);
    let base = redact_secrets(&stripped, &extra);
    strip_unsafe_control_chars(&scrub_known_tokens(&base))
}

fn sanitize_secret_array(
    arr: &[Value],
    depth: usize,
    allow_finite_num: bool,
    extra: &[String],
) -> Result<Value, &'static str> {
    if depth > MAX_JSON_DEPTH {
        return Err("max_depth");
    }
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        match item {
            Value::Null => out.push(Value::Null),
            Value::Number(n) if allow_finite_num => out.push(Value::Number(n.clone())),
            Value::Array(inner) => {
                out.push(sanitize_secret_array(
                    inner,
                    depth + 1,
                    allow_finite_num,
                    extra,
                )?);
            }
            Value::Object(_) => out.push(sanitize_json_value(item, depth + 1, extra)?),
            _ => out.push(Value::String("[redacted]".to_string())),
        }
    }
    Ok(Value::Array(out))
}

pub fn sanitize_json_value(
    val: &Value,
    depth: usize,
    extra: &[String],
) -> Result<Value, &'static str> {
    if depth > MAX_JSON_DEPTH {
        return Err("max_depth");
    }
    match val {
        Value::Null | Value::Bool(_) | Value::Number(_) => Ok(val.clone()),
        Value::String(s) => Ok(Value::String(redact_outbound(s, extra))),
        Value::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(sanitize_json_value(item, depth + 1, extra)?);
            }
            Ok(Value::Array(out))
        }
        Value::Object(map) => {
            let mut out = Map::new();
            for (k, v) in map {
                let safe_key = redact_outbound(k, extra);
                if env_secret_key_re().is_match(k) {
                    let is_count = token_count_key_re().is_match(k);
                    let safe_v = match v {
                        Value::Number(n) if is_count => Value::Number(n.clone()),
                        Value::Null => Value::Null,
                        Value::Array(arr) => {
                            sanitize_secret_array(arr, depth + 1, is_count, extra)?
                        }
                        Value::Object(_) => sanitize_json_value(v, depth + 1, extra)?,
                        _ => Value::String("[redacted]".to_string()),
                    };
                    out.insert(safe_key, safe_v);
                } else {
                    out.insert(safe_key, sanitize_json_value(v, depth + 1, extra)?);
                }
            }
            Ok(Value::Object(out))
        }
    }
}

pub fn redact_json_line(obj: &Value, extra_secrets: &[String]) -> String {
    match sanitize_json_value(obj, 0, extra_secrets)
        .ok()
        .and_then(|v| serde_json::to_string(&v).ok())
    {
        Some(s) => s
            .replace('\u{2028}', "\\u2028")
            .replace('\u{2029}', "\\u2029"),
        None => serde_json::json!({
            "redacted": true,
            "error": FAIL_CLOSED_REDACTED,
        })
        .to_string(),
    }
}
