//! Same-origin browser link validation for server-returned Try (`/s/<token>/`) and
//! Report (`/r/<token>`) URLs (`runtime-output.mjs::validLink` parity).

use pdd_infra::redact::cause_text;
use regex::Regex;
use std::sync::OnceLock;
use url::Url;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BrowserLinkKind {
    Try,
    Report,
}

fn try_path_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^/s/[A-Za-z0-9_-]+/$").expect("re"))
}

fn report_path_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^/r/[A-Za-z0-9_.-]+$").expect("re"))
}

fn agent_fragment_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^agent=[A-Za-z0-9_.-]+$").expect("re"))
}

fn has_disallowed_raw_chars(raw: &str) -> bool {
    raw.is_empty()
        || raw != raw.trim()
        || raw.contains('\\')
        || raw.chars().any(|c| {
            let code = c as u32;
            code <= 0x1f || (0x7f..=0x9f).contains(&code)
        })
}

fn raw_path_has_dot_segments(raw_url: &str) -> bool {
    let Some(after_scheme) = raw_url.split_once("://").map(|(_, rest)| rest) else {
        return true;
    };
    let path_start = match after_scheme.find('/') {
        Some(idx) => &after_scheme[idx..],
        None => return true,
    };
    let path_only = path_start.split(['?', '#']).next().unwrap_or(path_start);
    path_only.split('/').any(|seg| seg == "." || seg == "..")
}

/// Defense-in-depth check ensuring a URL passed to an OS browser opener is strictly an
/// `http://` or `https://` URL with a valid host, no embedded credentials, no leading dash,
/// and no control characters.
pub fn is_safe_http_browser_url(raw_url: &str) -> bool {
    if has_disallowed_raw_chars(raw_url) || raw_url.starts_with('-') {
        return false;
    }
    let Ok(parsed) = Url::parse(raw_url) else {
        return false;
    };
    matches!(parsed.scheme(), "http" | "https")
        && parsed.host_str().is_some()
        && parsed.username().is_empty()
        && parsed.password().is_none()
}

/// Validate a server-returned Try or Report browser link against the active runtime `origin`.
///
/// Matches `@promptdriven/runtime-client` `validLink`:
/// - Strictly `http` or `https`, matching `origin`'s exact scheme, host, and port.
/// - No embedded username or password, no control characters, no backslashes, no dot segments.
/// - `BrowserLinkKind::Try`: path matches `^/s/[A-Za-z0-9_-]+/$`, optional `?tab=call|screen|terminal|world`,
///   optional `#agent=<token>`.
/// - `BrowserLinkKind::Report`: path matches `^/r/[A-Za-z0-9_.-]+$` with no query or fragment.
pub fn valid_browser_link(raw_url: &str, origin: &str, kind: BrowserLinkKind) -> Option<String> {
    if has_disallowed_raw_chars(raw_url) || has_disallowed_raw_chars(origin.trim()) {
        return None;
    }
    if raw_path_has_dot_segments(raw_url) {
        return None;
    }
    let parsed = Url::parse(raw_url).ok()?;
    let base = Url::parse(origin.trim()).ok()?;
    if !matches!(base.scheme(), "http" | "https")
        || base.host_str().is_none()
        || !base.username().is_empty()
        || base.password().is_some()
    {
        return None;
    }
    if parsed.scheme() != base.scheme()
        || parsed.host_str() != base.host_str()
        || parsed.port_or_known_default() != base.port_or_known_default()
        || !parsed.username().is_empty()
        || parsed.password().is_some()
    {
        return None;
    }

    match kind {
        BrowserLinkKind::Try => {
            if !try_path_re().is_match(parsed.path()) {
                return None;
            }
            match parsed.query() {
                None => {
                    if raw_url.contains('?') {
                        return None;
                    }
                }
                Some(q) => {
                    if !matches!(q, "tab=call" | "tab=screen" | "tab=terminal" | "tab=world") {
                        return None;
                    }
                }
            }
            match parsed.fragment() {
                None => {
                    if raw_url.contains('#') {
                        return None;
                    }
                }
                Some(f) => {
                    if !agent_fragment_re().is_match(f) {
                        return None;
                    }
                }
            }
        }
        BrowserLinkKind::Report => {
            if !report_path_re().is_match(parsed.path()) {
                return None;
            }
            let seg = parsed.path().strip_prefix("/r/").unwrap_or("");
            if seg.is_empty() || seg == "." || seg == ".." {
                return None;
            }
            if parsed.query().is_some()
                || parsed.fragment().is_some()
                || raw_url.contains('?')
                || raw_url.contains('#')
            {
                return None;
            }
        }
    }

    Some(parsed.as_str().to_string())
}

/// Sanitized one-line refusal message for an invalid Try link without echoing the secret link.
pub fn refused_browser_link_message(raw_url: &str, origin: &str) -> String {
    let base_origin = Url::parse(origin.trim())
        .ok()
        .map(|u| u.origin().ascii_serialization())
        .unwrap_or_else(|| origin.trim().to_string());
    if let Ok(parsed) = Url::parse(raw_url.trim()) {
        if matches!(parsed.scheme(), "http" | "https") {
            let at = parsed.origin().ascii_serialization();
            if at != "null" && at != base_origin {
                let clean_at = cause_text(&at, &[]);
                return format!(
                    "Try link refused: it points at {clean_at}, not {origin}. The server's address setting may be wrong; tell the PDD team."
                );
            }
        }
    }
    "Try link refused: it is not a valid Try link. Tell the PDD team.".to_string()
}
