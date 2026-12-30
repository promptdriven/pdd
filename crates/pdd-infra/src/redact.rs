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
        Regex::new(r"(?:sk-ant-oat[A-Za-z0-9_-]+|sk-ant-[A-Za-z0-9_-]+)|\b(?:gh[pousr]_[A-Za-z0-9_]+|github_pat_[A-Za-z0-9_]+|sk-[A-Za-z0-9_-]{12,})\b|Bearer\s+\S+")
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RedactReplacement {
    /// Replace span with `"[redacted]"` (highest merge priority).
    Placeholder,
    /// Replace separator+value span with `"=[redacted]"`.
    EqualsPlaceholder,
    /// Remove valid URL userinfo (`user:pass@`) cleanly.
    Strip,
}

impl RedactReplacement {
    fn priority(self) -> u8 {
        match self {
            Self::Placeholder => 0,
            Self::EqualsPlaceholder => 1,
            Self::Strip => 2,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Placeholder => "[redacted]",
            Self::EqualsPlaceholder => "=[redacted]",
            Self::Strip => "",
        }
    }
}

const PLACEHOLDER: &str = "[redacted]";

fn collect_known_secret_spans(
    value: &str,
    known: &[String],
    spans: &mut Vec<(usize, usize, RedactReplacement)>,
) {
    if known.is_empty()
        || !known
            .iter()
            .any(|s| !s.is_empty() && value.contains(s.as_str()))
    {
        return;
    }
    let placeholder_ranges: Vec<(usize, usize)> = value
        .match_indices(PLACEHOLDER)
        .map(|(start, _)| (start, start + PLACEHOLDER.len()))
        .collect();

    for (i, _) in value.char_indices() {
        let rest = &value[i..];
        let in_placeholder = placeholder_ranges
            .iter()
            .copied()
            .find(|&(ps, pe)| ps <= i && i < pe);
        let matched = match in_placeholder {
            Some((ps, _)) if i == ps => known
                .iter()
                .find(|s| s.len() > PLACEHOLDER.len() && rest.starts_with(s.as_str())),
            Some(_) => None,
            None => known
                .iter()
                .find(|s| !s.is_empty() && rest.starts_with(s.as_str())),
        };
        if let Some(secret) = matched {
            let mut end = i + secret.len();
            // Never end a match strictly inside an existing `[redacted]` literal (which would
            // split the placeholder in half); extend to cover the full placeholder span.
            if let Some(&(_, pe)) = placeholder_ranges
                .iter()
                .find(|&&(ps, pe)| ps < end && end < pe)
            {
                end = pe;
            }
            spans.push((i, end, RedactReplacement::Placeholder));
        }
    }
}

fn find_url_spans(value: &str) -> Vec<(usize, usize)> {
    static SCHEME_RE: OnceLock<Regex> = OnceLock::new();
    let scheme_re = SCHEME_RE.get_or_init(|| Regex::new(r"(?i)https?://").expect("valid regex"));
    let mut out = Vec::new();
    let mut search_from = 0usize;

    while let Some(m) = scheme_re.find_at(value, search_from) {
        let url_start = m.start();
        let scheme_end = m.end();
        let single_quoted = value[..url_start].ends_with('\'');
        let double_quoted = value[..url_start].ends_with('"');

        // Line/tag boundary used to check for closed interior quoted query values like
        // `?token="demo value"&%74oken=s1`; outside such quotes, any whitespace ends the URL.
        let line_end = value[scheme_end..]
            .find(['\r', '\n', '<', '>'])
            .map_or(value.len(), |r| scheme_end + r);
        let first_ws_end = value[scheme_end..line_end]
            .find(char::is_whitespace)
            .map_or(line_end, |r| scheme_end + r);

        // Compute where the authority section ends (after any redundant leading `/` or `\`).
        let extra_seps = value[scheme_end..first_ws_end]
            .bytes()
            .take_while(|&b| b == b'/' || b == b'\\')
            .count();
        let auth_start = scheme_end + extra_seps;
        let auth_end = value[auth_start..first_ws_end]
            .find(['/', '\\', '?', '#', '"'])
            .map_or(first_ws_end, |r| auth_start + r);
        let last_auth_at = value[auth_start..auth_end]
            .rfind('@')
            .map(|r| auth_start + r);

        let mut url_end = line_end;
        let mut in_interior_dquote = false;
        let mut in_interior_squote = false;
        let mut skip_next_squote = false;
        for (rel, ch) in value[scheme_end..line_end].char_indices() {
            let pos = scheme_end + rel;
            if skip_next_squote {
                skip_next_squote = false;
                continue;
            }
            if ch.is_whitespace() {
                if in_interior_dquote || in_interior_squote {
                    continue;
                }
                url_end = pos;
                break;
            }
            if ch == '"' && !in_interior_squote {
                // Handle JSON-escaped `\"` (odd number of preceding backslashes) for BOTH
                // directly quoted URLs (`"https://..."`) AND URLs embedded inside larger JSON
                // messages (`"GET https://ex.invalid/?note=\"two words\"&sig=demo2"`).
                let backslashes = value[scheme_end..pos]
                    .bytes()
                    .rev()
                    .take_while(|&b| b == b'\\')
                    .count();
                if backslashes % 2 == 1 {
                    if in_interior_dquote {
                        in_interior_dquote = false;
                    } else if pos >= scheme_end + 2
                        && value[scheme_end..pos - 1].ends_with('=')
                        && value[pos + 1..line_end].contains("\\\"")
                    {
                        in_interior_dquote = true;
                    }
                    continue;
                }
                if double_quoted {
                    // Shell-glued continuation right after `=` (`curl "https://.../?sig="abc123`):
                    // keep the glued value inside the URL span so `sig` / `%74oken` also redact.
                    let prev_ch = value[scheme_end..pos].chars().next_back();
                    let next_ch = value[pos + 1..line_end].chars().next();
                    let next_is_boundary = next_ch.is_none()
                        || next_ch.is_some_and(|n| {
                            n.is_whitespace()
                                || matches!(n, ',' | ';' | ')' | ']' | '}' | '>' | ':' | '.')
                        });
                    if prev_ch == Some('=') && !next_is_boundary {
                        continue;
                    }
                    url_end = pos;
                    break;
                }
                if in_interior_dquote {
                    // Closing quote of an interior quoted value like `?token="demo value"&ok=1`:
                    // keep it inside the URL span so subsequent query params remain covered.
                    in_interior_dquote = false;
                    continue;
                }
                let prev_ch = value[scheme_end..pos].chars().next_back();
                let has_closing_quote = value[pos + 1..line_end].contains('"');
                if prev_ch == Some('=') && has_closing_quote {
                    in_interior_dquote = true;
                    continue;
                }
                url_end = pos;
                break;
            }
            if in_interior_dquote || ch != '\'' {
                continue;
            }
            // RFC 3986 allows apostrophes in userinfo (e.g. `https://o'connor:pw@host`).
            // Never terminate before the `@` that closes authority userinfo.
            if last_auth_at.is_some_and(|at| pos < at) {
                continue;
            }
            if single_quoted {
                // Shell-glued continuation right after `=` (`curl 'https://.../?sig='abc123`):
                // keep the glued value inside the URL span so `sig` / `%74oken` also redact.
                let prev_ch = value[scheme_end..pos].chars().next_back();
                let next_ch = value[pos + 1..line_end].chars().next();
                let next_is_boundary = next_ch.is_none()
                    || next_ch.is_some_and(|n| {
                        n.is_whitespace()
                            || matches!(n, ',' | ';' | ')' | ']' | '}' | '>' | ':' | '.')
                    });
                if prev_ch == Some('=') && !next_is_boundary {
                    continue;
                }
                url_end = pos;
                break;
            }
            if in_interior_squote {
                // OData/SQL doubled apostrophe (`'O''Brien'`) is an escaped literal quote
                // inside the string rather than the closing quote.
                if value[pos + 1..line_end].starts_with('\'') {
                    skip_next_squote = true;
                    continue;
                }
                // Closing quote of an interior single-quoted query value/literal like
                // `?token='demo value'&sig=s2` or `?$filter=startswith(name,'Alice')&sig=s2`:
                // keep it inside the URL span so subsequent query params remain covered.
                in_interior_squote = false;
                continue;
            }
            let prev_ch = value[scheme_end..pos].chars().next_back();
            let has_closing_squote = value[pos + 1..line_end].contains('\'');
            if matches!(prev_ch, Some('=' | ',' | '(')) && has_closing_squote {
                in_interior_squote = true;
                continue;
            }
            let next_ch = value[pos + 1..line_end].chars().next();
            let looks_closing = next_ch.is_none()
                || next_ch.is_some_and(|n| {
                    n.is_whitespace() || matches!(n, ')' | ']' | '}' | ',' | ';' | '.' | ':')
                });
            if looks_closing {
                url_end = pos;
                break;
            }
        }

        if url_end > scheme_end {
            out.push((url_start, url_end));
        }
        // Advance past only `scheme://` so nested URLs embedded in paths or queries
        // (e.g. `https://proxy.invalid/https://user:pw@origin.invalid/v1`) are also scanned.
        search_from = scheme_end;
    }
    out
}

fn collect_url_secret_spans(
    value: &str,
    url_spans: &[(usize, usize)],
    spans: &mut Vec<(usize, usize, RedactReplacement)>,
) {
    static URL_KEY_RE: OnceLock<Regex> = OnceLock::new();
    let url_key_re = URL_KEY_RE.get_or_init(|| {
        Regex::new(
            r"(?i)token|password|secret|api[_-]?key|authorization|cookie|credential|^(?:key|auth|signature|sig)$",
        )
        .expect("valid regex")
    });

    for &(url_start, url_end) in url_spans {
        let raw = &value[url_start..url_end];
        let parsed = Url::parse(raw).ok();
        let valid_url = parsed.is_some();

        let mut covered_userinfo: Option<&str> = None;
        if let Some(scheme_rel) = raw.find("://") {
            let after_scheme = scheme_rel + 3;
            // Skip redundant leading `/` or `\` authority separators that WHATWG URL parsers
            // normalize for special http(s) schemes (e.g. `https:///alice:pw@host`).
            let extra_seps = raw[after_scheme..]
                .bytes()
                .take_while(|&b| b == b'/' || b == b'\\')
                .count();
            let auth_start = after_scheme + extra_seps;
            let auth_end = raw[auth_start..]
                .find(['/', '\\', '?', '#'])
                .map_or(raw.len(), |r| auth_start + r);
            if let Some(at_rel) = raw[auth_start..auth_end].rfind('@') {
                let u_start = url_start + auth_start;
                let u_end = url_start + auth_start + at_rel;
                let raw_userinfo = &value[u_start..u_end];
                covered_userinfo = Some(raw_userinfo);
                if raw_userinfo != "[redacted]" {
                    if valid_url {
                        spans.push((u_start, u_end + 1, RedactReplacement::Strip));
                    } else {
                        spans.push((u_start, u_end, RedactReplacement::Placeholder));
                    }
                }
            }
        }

        // Defense-in-depth: if `Url::parse` recognized credentials whose boundaries disagreed with
        // our raw authority scan, conservatively redact the entire URL span so parser-normalized
        // credentials can never survive.
        if let Some(ref p) = parsed {
            let has_parsed_creds = !p.username().is_empty() || p.password().is_some();
            if has_parsed_creds {
                let raw_covers_parsed = covered_userinfo.is_some_and(|u| {
                    if u == PLACEHOLDER {
                        return true;
                    }
                    let decoded_u = percent_decode_str(u).decode_utf8_lossy();
                    let decoded_user = percent_decode_str(p.username()).decode_utf8_lossy();
                    let user_covered = p.username().is_empty()
                        || u.contains(p.username())
                        || decoded_u.contains(p.username())
                        || decoded_u.contains(decoded_user.as_ref());
                    let pass_covered = p.password().is_none_or(|pw| {
                        let decoded_pw = percent_decode_str(pw).decode_utf8_lossy();
                        pw.is_empty()
                            || u.contains(pw)
                            || decoded_u.contains(pw)
                            || decoded_u.contains(decoded_pw.as_ref())
                    });
                    user_covered && pass_covered
                });
                if !raw_covers_parsed {
                    spans.push((url_start, url_end, RedactReplacement::Placeholder));
                    continue;
                }
            }
        }

        let mut covered_query_values: Vec<(usize, usize)> = Vec::new();
        let q_bounds = raw.find('?').map(|q_rel| {
            let q_start = url_start + q_rel + 1;
            let q_end = raw[q_rel + 1..].find('#').map_or(url_end, |h| q_start + h);
            (q_start, q_end)
        });
        let h_bounds = raw.find('#').map(|h_rel| (url_start + h_rel + 1, url_end));
        for (sec_start, sec_end, record_covered) in [
            q_bounds.map(|(s, e)| (s, e, true)),
            h_bounds.map(|(s, e)| (s, e, false)),
        ]
        .into_iter()
        .flatten()
        {
            let mut seg_start = sec_start;
            while seg_start <= sec_end {
                let seg_end = value[seg_start..sec_end]
                    .find('&')
                    .map_or(sec_end, |rel| seg_start + rel);
                let seg = &value[seg_start..seg_end];
                if let Some(eq_rel) = seg.find('=') {
                    let raw_k = &seg[..eq_rel];
                    let v_start = seg_start + eq_rel + 1;
                    let v_end = seg_end;
                    let decoded_k = percent_decode_str(raw_k).decode_utf8_lossy();
                    if v_end > v_start
                        && (url_key_re.is_match(raw_k) || url_key_re.is_match(&decoded_k))
                        && !is_placeholder_with_trailing_punct(&value[v_start..v_end])
                    {
                        spans.push((v_start, v_end, RedactReplacement::Placeholder));
                        if record_covered {
                            covered_query_values.push((v_start, v_end));
                        }
                    }
                }
                if seg_end == sec_end {
                    break;
                }
                seg_start = seg_end + 1;
            }
        }
        if let (Some((q_start, q_end)), Some(ref p)) = (q_bounds, parsed) {
            let any_uncovered_secret_q = p.query_pairs().any(|(k, v)| {
                !v.is_empty()
                    && !is_placeholder_with_trailing_punct(&v)
                    && url_key_re.is_match(&k)
                    && !covered_query_values.iter().any(|&(vs, ve)| {
                        let seg_v = &value[vs..ve];
                        seg_v == v.as_ref()
                            || percent_decode_str(seg_v).decode_utf8_lossy() == v.as_ref()
                            || percent_decode_str(&seg_v.replace('+', " ")).decode_utf8_lossy()
                                == v.as_ref()
                    })
            });
            if any_uncovered_secret_q {
                spans.push((q_start, q_end, RedactReplacement::Placeholder));
            }
        }
    }
}

fn is_placeholder_with_trailing_punct(s: &str) -> bool {
    s.strip_prefix(PLACEHOLDER).is_some_and(|rest| {
        rest.chars().all(|c| {
            matches!(
                c,
                '.' | ')' | ']' | '}' | '"' | '\'' | ',' | ';' | '!' | '?'
            )
        })
    })
}

/// Returns `true` only when `key_start` is immediately preceded by `?`, `&`, or `#` inside a
/// URL-like token containing `://` (including scheme-obscured tokens like `[redacted]tps://...`),
/// so commented `.env`/shell lines such as `#password = hunter2` are never mistaken for URL params.
fn prev_is_url_param_delim(value: &str, key_start: usize) -> bool {
    let prefix = &value[..key_start];
    if !matches!(prefix.chars().next_back(), Some('?' | '&' | '#')) {
        return false;
    }
    let token_start = prefix
        .char_indices()
        .rev()
        .find(|&(_, c)| c.is_whitespace() || matches!(c, '<' | '>'))
        .map_or(0, |(i, c)| i + c.len_utf8());
    let token = &prefix[token_start..];
    token.contains("://")
        || (token.contains(PLACEHOLDER)
            && (matches!(prefix.chars().next_back(), Some('?' | '&'))
                || token.contains('?')
                || token.contains(&format!("{PLACEHOLDER}/"))
                || token.ends_with(&format!("{PLACEHOLDER}#"))))
}

/// If `pos` sits inside the userinfo section (before `@`) of any detected URL authority,
/// returns the byte offset of that `@`.
fn url_userinfo_at_pos(value: &str, url_spans: &[(usize, usize)], pos: usize) -> Option<usize> {
    for &(us, ue) in url_spans {
        if pos < us || pos >= ue {
            continue;
        }
        let raw = &value[us..ue];
        if let Some(scheme_rel) = raw.find("://") {
            let after_scheme = scheme_rel + 3;
            let extra_seps = raw[after_scheme..]
                .bytes()
                .take_while(|&b| b == b'/' || b == b'\\')
                .count();
            let auth_start = us + after_scheme + extra_seps;
            let auth_end = value[auth_start..ue]
                .find(['/', '\\', '?', '#'])
                .map_or(ue, |r| auth_start + r);
            if pos >= auth_start && pos < auth_end {
                if let Some(at_rel) = value[auth_start..auth_end].rfind('@') {
                    let at_pos = auth_start + at_rel;
                    if pos < at_pos {
                        return Some(at_pos);
                    }
                }
            }
        }
    }
    None
}

/// Counts unescaped occurrences of `quote` within the single non-whitespace token immediately
/// preceding `val_start` (starting at the last whitespace or outer container delimiter before
/// `key_start`). Scoping to the current token ensures unrelated apostrophes earlier on the line
/// (such as `Can't authenticate:` or `reason="can't connect"`) never invert quote parity.
fn count_unescaped_quotes_in_token(
    value: &str,
    key_start: usize,
    val_start: usize,
    quote: char,
) -> usize {
    let token_start = value[..key_start]
        .char_indices()
        .rev()
        .find(|&(_, c)| c.is_whitespace() || matches!(c, '{' | '[' | '(' | ',' | ';' | '<' | '>'))
        .map_or(0, |(i, c)| i + c.len_utf8());
    let slice = &value[token_start..val_start];
    let chars: Vec<char> = slice.chars().collect();
    let mut count = 0usize;
    let mut escaped = false;
    let mut in_dquote = false;
    for (idx, &ch) in chars.iter().enumerate() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && (quote == '"' || in_dquote) {
            escaped = true;
            continue;
        }
        if quote == '\'' {
            if ch == '"' {
                in_dquote = !in_dquote;
                continue;
            }
            if in_dquote {
                continue;
            }
            if ch == '\'' {
                let prev_alnum = idx > 0 && chars[idx - 1].is_alphanumeric();
                let next_alnum = idx + 1 < chars.len() && chars[idx + 1].is_alphanumeric();
                if prev_alnum && next_alnum {
                    continue;
                }
            }
        }
        if ch == quote {
            count += 1;
        }
    }
    count
}

fn collect_token_pattern_spans(
    value: &str,
    url_spans: &[(usize, usize)],
    spans: &mut Vec<(usize, usize, RedactReplacement)>,
) {
    static PEM_RE: OnceLock<Regex> = OnceLock::new();
    static AUTH_LINE_RE: OnceLock<Regex> = OnceLock::new();
    static TOKEN_RE: OnceLock<Regex> = OnceLock::new();
    static BEARER_RE: OnceLock<Regex> = OnceLock::new();
    static KV_RE: OnceLock<Regex> = OnceLock::new();

    let pem_re = PEM_RE.get_or_init(|| {
        Regex::new(r"(?s)-----BEGIN [^-]*PRIVATE KEY-----.*?(?:-----END [^-]*PRIVATE KEY-----|$)")
            .expect("valid regex")
    });
    for m in pem_re.find_iter(value) {
        spans.push((m.start(), m.end(), RedactReplacement::Placeholder));
    }

    let auth_re = AUTH_LINE_RE.get_or_init(|| {
        Regex::new(
            r#"(?i)\b((?:proxy-)?authorization|(?:set-)?cookie)(?:\\"|["'])?\s*[:=]\s*[^\r\n]+"#,
        )
        .expect("valid regex")
    });
    let mut auth_pos = 0usize;
    while auth_pos < value.len() {
        let Some(caps) = auth_re.captures_at(value, auth_pos) else {
            break;
        };
        let (Some(full), Some(key)) = (caps.get(0), caps.get(1)) else {
            break;
        };
        let tail = &value[key.end()..full.end()];
        let trimmed_key_quote = tail
            .strip_prefix("\\\"")
            .unwrap_or_else(|| tail.trim_start_matches(['"', '\'']))
            .trim_start();
        let in_url = url_spans
            .iter()
            .any(|&(us, ue)| key.start() >= us && key.start() < ue);
        let prev_is_url_delim = prev_is_url_param_delim(value, key.start());
        // Skip URL query/fragment `authorization=...` params AND URL userinfo
        // (`https://authorization:demo@host/v1`), advancing only past `key.end()` so any
        // subsequent `Authorization: ...` header on the same line is still redacted in full.
        if (trimmed_key_quote.starts_with('=') && (in_url || prev_is_url_delim))
            || (trimmed_key_quote.starts_with(':')
                && url_userinfo_at_pos(value, url_spans, key.start()).is_some())
        {
            auth_pos = key.end();
            continue;
        }
        let after_sep = trimmed_key_quote
            .trim_start_matches([':', '='])
            .trim_start();
        // Keep already-redacted URL-like `authorization=[redacted]&ok=1` intact on Pass 2
        // even if a short known secret mangled the leading `https://` scheme.
        if trimmed_key_quote.starts_with('=')
            && after_sep.strip_prefix(PLACEHOLDER).is_some_and(|rest| {
                rest.is_empty()
                    || rest.starts_with([
                        '&', '#', '\'', '"', ')', ']', '}', '>', ',', ';', '.', '!', '?',
                    ])
            })
        {
            auth_pos = key.end();
            continue;
        }
        spans.push((key.end(), full.end(), RedactReplacement::EqualsPlaceholder));
        auth_pos = full.end();
    }

    let tok_re = TOKEN_RE.get_or_init(|| {
        Regex::new(r"(?:sk-ant-oat[A-Za-z0-9_-]+|sk-ant-[A-Za-z0-9_-]+)|\b(?:gh[pousr]_[A-Za-z0-9_]+|github_pat_[A-Za-z0-9_]+|sk-[A-Za-z0-9_-]{12,}|pddg_[A-Za-z0-9_-]{12,}|rt_[A-Za-z0-9_.-]{12,}|eyJ[A-Za-z0-9_-]+\.eyJ[A-Za-z0-9_-]+\.[A-Za-z0-9_-]+|AIza[A-Za-z0-9_-]+|ya29\.[A-Za-z0-9_.-]+)\b")
            .expect("valid regex")
    });
    for m in tok_re.find_iter(value) {
        spans.push((m.start(), m.end(), RedactReplacement::Placeholder));
    }

    let bearer_re = BEARER_RE.get_or_init(|| {
        Regex::new(r#"(?i)\b(?:Bearer|Basic)\s+(?:\\"((?:\\[^"\r\n]|[^"\\\r\n])+)(?:\\")?|"([^"\r\n]+)"?|'([^'\r\n]+)'?|([^\s"',;})<>]+))"#)
            .expect("valid regex")
    });
    for caps in bearer_re.captures_iter(value) {
        if let (Some(full), Some(arg)) = (
            caps.get(0),
            caps.get(1)
                .or_else(|| caps.get(2))
                .or_else(|| caps.get(3))
                .or_else(|| caps.get(4)),
        ) {
            if !is_auth_scheme_prose_word(arg.as_str()) && !arg.as_str().contains(PLACEHOLDER) {
                let mut end = full.end();
                if caps.get(4).is_some() {
                    while end > arg.start()
                        && value[..end].ends_with(']')
                        && !value[arg.start()..end].contains('[')
                    {
                        end -= 1;
                    }
                }
                if end > arg.start() {
                    spans.push((full.start(), end, RedactReplacement::Placeholder));
                }
            }
        }
    }

    let kv_re = KV_RE.get_or_init(|| {
        Regex::new(r#"(?i)\b((?:[A-Za-z0-9_-]*[_-])?(?:token|password|secret|authorization|cookie|credential)|(?:[A-Za-z0-9_-]*[_-])?(?:api|access|secret|private|auth|signing)[_-]?key|key|api[_-]?key)(?:\\"|["'])?\s*[:=]\s*(?:\\"(?:\\[^"\r\n]|[^"\\\r\n])*(?:\\")?|"(?:\\.|[^"\\])*(?:"|$)|'(?:\\.|[^'\\])*(?:'|$)|[^\s,;]+)"#)
            .expect("valid regex")
    });
    let mut search_pos = 0usize;
    while search_pos < value.len() {
        let Some(caps) = kv_re.captures_at(value, search_pos) else {
            break;
        };
        let (Some(full), Some(key)) = (caps.get(0), caps.get(1)) else {
            break;
        };
        let full_tail = &value[key.end()..full.end()];
        let after_key_quote = full_tail
            .strip_prefix("\\\"")
            .unwrap_or_else(|| full_tail.trim_start_matches(['"', '\'']));
        let after_sep_full = after_key_quote
            .trim_start()
            .trim_start_matches([':', '='])
            .trim_start();
        let val_start = full.end() - after_sep_full.len();
        let is_quoted_val = after_sep_full.starts_with("\\\"")
            || after_sep_full.starts_with('"')
            || after_sep_full.starts_with('\'');

        let mut end = full.end();
        let in_url_span = url_spans
            .iter()
            .copied()
            .filter(|&(us, ue)| key.start() >= us && key.start() < ue)
            .min_by_key(|&(_, ue)| ue);
        let in_url_end = in_url_span.map(|(_, ue)| ue);
        // If `after_sep_full` begins with a quote while an odd number of unescaped copies of that
        // quote already appeared earlier on the same line, this quote CLOSES an enclosing string
        // (e.g. `GET "/v1/accounts?token=" password="pw"` or `curl "https://...?token="abc123`).
        let mut is_quoted_val = is_quoted_val;
        if let Some(q) = after_sep_full
            .chars()
            .next()
            .filter(|&c| c == '"' || c == '\'')
        {
            if count_unescaped_quotes_in_token(value, key.start(), val_start, q) % 2 == 1 {
                let after_q = &value[val_start + q.len_utf8()..];
                let next_ch = after_q.chars().next();
                let ends_enclosing_token = next_ch.is_none()
                    || next_ch.is_some_and(|c| {
                        c.is_whitespace()
                            || matches!(c, ',' | ';' | ')' | ']' | '}' | '>' | ':' | '.')
                    });
                if ends_enclosing_token {
                    search_pos = key.end();
                    continue;
                }
                // Shell-glued continuation right after the closing quote (e.g. `"...?token="abc123`):
                // redact up to the next whitespace/delimiter rather than swallowing across words.
                is_quoted_val = false;
                let glued_len = after_q
                    .find(|c: char| c.is_whitespace() || matches!(c, ',' | ';' | '&' | '#'))
                    .unwrap_or(after_q.len());
                end = val_start + q.len_utf8() + glued_len;
            }
        }

        // Only clamp unquoted values to the enclosing URL boundary and `&`/`#` delimiters;
        // quoted values (e.g. `https://ex.invalid/v1?token="opaque-demo"&ok=1`) must retain
        // their full quoted span even when `find_url_spans` stopped at the opening `"`.
        let prev_is_url_delim =
            full_tail.trim_start().starts_with('=') && prev_is_url_param_delim(value, key.start());
        if !is_quoted_val {
            if (in_url_end.is_some_and(|ue| val_start >= ue) || prev_is_url_delim)
                && value[key.end()..val_start].chars().any(char::is_whitespace)
            {
                search_pos = key.end();
                continue;
            }
            if let Some(ue) = in_url_end {
                if val_start < ue {
                    end = end.min(ue);
                }
                // Inside URL userinfo (`https://token:demo@host/v1`), stop before `@` so the
                // destination hostname/path is not swallowed while the URL matcher strips userinfo.
                if full_tail.trim_start().starts_with(':') {
                    if let Some(at_pos) = url_userinfo_at_pos(value, url_spans, key.start()) {
                        if at_pos >= val_start && at_pos < end {
                            end = at_pos;
                        }
                    }
                }
            }
            if in_url_end.is_some() || prev_is_url_delim {
                if let Some(rel) = value[val_start..end].find(['&', '#']) {
                    end = val_start + rel;
                }
            }
            if let Some(rest) = value[val_start..end].strip_prefix(PLACEHOLDER) {
                // Keep `[redacted]&ok=1`, `[redacted]":ECONNREFUSED`, `[redacted]>:ECONNREFUSED`,
                // etc. idempotent across passes even if a short known secret obscured `https://`.
                if rest.starts_with(['&', '#', '"', '\'', ')', ']', '}', '>', ':']) {
                    end = val_start + PLACEHOLDER.len();
                }
            }
            // When an unquoted value sits inside a surrounding single-quoted string
            // (e.g. `'https://host/v1?token=s1','...'`), preserve the closing quote.
            if end > val_start
                && value[..end].ends_with('\'')
                && value[..key.start()].contains('\'')
            {
                end -= 1;
            }
        }

        // If this match's value contains the start of another `KV_RE` key=value assignment
        // (e.g. blank multiline/same-line fields like `access_token:\npassword: opaque_demo`
        // or nested JSON objects/arrays like `{"access_token": {"token": "opaque_demo"}}`),
        // hand off to the inner key instead of advancing past it and exposing its secret value.
        if end > val_start {
            let open_quote = if after_sep_full.starts_with("\\\"") {
                "\\\""
            } else if after_sep_full.starts_with('"') {
                "\""
            } else if after_sep_full.starts_with('\'') {
                "'"
            } else {
                ""
            };
            let is_closed_quoted_val = is_quoted_val
                && !open_quote.is_empty()
                && end - val_start >= 2 * open_quote.len()
                && value[val_start..end].ends_with(open_quote);
            let mut inner_pos = val_start;
            let mut handoff_start: Option<(usize, bool)> = None;
            while inner_pos < end {
                let Some(m) = kv_re.find_at(value, inner_pos) else {
                    break;
                };
                if m.start() >= end {
                    break;
                }
                let prefix = &value[val_start..m.start()];
                let structural_prefix = prefix
                    .chars()
                    .all(|c| c.is_whitespace() || matches!(c, '{' | '[' | '(' | '"' | '\'' | '\\'));
                if m.end() > end {
                    handoff_start = Some((m.start(), structural_prefix));
                    break;
                }
                if m.end() == end
                    && !is_closed_quoted_val
                    && structural_prefix
                    && (value[key.end()..val_start].chars().any(char::is_whitespace)
                        || prefix.contains(['{', '[']))
                {
                    handoff_start = Some((m.start(), true));
                    break;
                }
                inner_pos = m
                    .end()
                    .max(m.start() + value[m.start()..].chars().next().map_or(1, char::len_utf8));
            }
            if let Some((next_pos, skip_outer)) = handoff_start {
                if !skip_outer {
                    let final_after_sep = &value[val_start..end];
                    let val_part = final_after_sep
                        .strip_prefix("\\\"")
                        .unwrap_or_else(|| final_after_sep.trim_start_matches(['"', '\'']));
                    if !val_part.is_empty() && !is_placeholder_with_trailing_punct(val_part) {
                        spans.push((key.end(), end, RedactReplacement::EqualsPlaceholder));
                    }
                }
                search_pos = next_pos;
                continue;
            }
        }

        let final_after_sep = &value[val_start..end];
        let val_part = final_after_sep
            .strip_prefix("\\\"")
            .unwrap_or_else(|| final_after_sep.trim_start_matches(['"', '\'']));
        if !val_part.is_empty() && !is_placeholder_with_trailing_punct(val_part) {
            spans.push((key.end(), end, RedactReplacement::EqualsPlaceholder));
        }

        search_pos = end.max(key.end());
        if search_pos <= full.start() {
            search_pos = full.start()
                + value[full.start()..]
                    .chars()
                    .next()
                    .map_or(1, char::len_utf8);
        }
    }
}

fn apply_merged_redaction_spans(
    value: &str,
    mut spans: Vec<(usize, usize, RedactReplacement)>,
) -> String {
    if spans.is_empty() {
        return value.to_string();
    }
    spans.sort_by(|a, b| {
        a.0.cmp(&b.0)
            .then_with(|| b.1.cmp(&a.1))
            .then_with(|| a.2.priority().cmp(&b.2.priority()))
    });

    let mut merged: Vec<(usize, usize, RedactReplacement)> = Vec::with_capacity(spans.len());
    for (start, end, repl) in spans {
        if let Some(last) = merged.last_mut() {
            if start < last.1 {
                if end > last.1 {
                    last.1 = end;
                    if last.2 == RedactReplacement::Strip {
                        last.2 = RedactReplacement::Placeholder;
                    }
                }
                continue;
            }
        }
        merged.push((start, end, repl));
    }

    let mut out = String::with_capacity(value.len());
    let mut cursor = 0usize;
    for (start, end, repl) in merged {
        if start > cursor {
            out.push_str(&value[cursor..start]);
        }
        out.push_str(repl.as_str());
        cursor = end;
    }
    if cursor < value.len() {
        out.push_str(&value[cursor..]);
    }
    out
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

fn redact_once_with_known_secrets(value: &str, known: &[String]) -> (String, bool) {
    // Identify all sensitive spans against the original untouched input BEFORE performing any
    // substitutions so short known credentials (e.g. `"er"` matching `"Bearer"` or `"ht"`
    // matching `"https://"`) cannot disrupt URL, Bearer, or Authorization pattern matching,
    // and existing `[redacted]` placeholders remain idempotent across repeated calls.
    let url_spans = find_url_spans(value);
    let mut spans = Vec::new();
    collect_known_secret_spans(value, known, &mut spans);
    collect_url_secret_spans(value, &url_spans, &mut spans);
    collect_token_pattern_spans(value, &url_spans, &mut spans);
    let had_strip = spans
        .iter()
        .any(|&(_, _, repl)| repl == RedactReplacement::Strip);
    let merged = apply_merged_redaction_spans(value, spans);
    let cleaned = strip_disallowed_control_chars(&merged);
    let had_deletion = had_strip || cleaned.len() != merged.len();
    (cleaned, had_deletion)
}

fn redact_with_known_secrets(value: &str, known: &[String]) -> String {
    let (mut current, mut had_deletion) = redact_once_with_known_secrets(value, known);
    // Stripping disallowed control chars and/or URL userinfo can join previously separated
    // substrings (including across multiple stages such as control removal exposing a URL whose
    // userinfo removal then reveals a known secret). Re-run up to 3 bounded iterations until
    // no further deletion occurs.
    for _ in 0..3 {
        if !had_deletion {
            break;
        }
        let (next, next_deletion) = redact_once_with_known_secrets(&current, known);
        if next == current {
            break;
        }
        current = next;
        had_deletion = next_deletion;
    }
    current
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
    let prefix = match severity {
        "error" => "Error",
        "info" => "Info",
        _ => "Warning",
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
