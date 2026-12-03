//! `--serve` security & proxy controls (`--allow-origins`, `--trust-proxy`, `--serve-token`,
//! `--serve-header`).
//! Exact pure-Rust port of `@promptdriven/runtime-client@1.1.4/src/runtime/try-http.mjs` (`#3730`).

use pdd_infra::redact::{cause_text, remember_secret};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashMap};
use url::Url;

pub const EXPOSED_USAGE_HEADERS: &str =
    "x-pdd-ai-calls, x-pdd-try-used, x-pdd-try-remaining, x-pdd-try-cap, x-pdd-input-tokens, x-pdd-cached-input-tokens, x-pdd-usage-source";

const FORBIDDEN_GATE_HEADERS: &[&str] = &[
    "connection",
    "keep-alive",
    "proxy-authenticate",
    "proxy-authorization",
    "te",
    "trailer",
    "transfer-encoding",
    "upgrade",
    "content-length",
    "x-pdd-ai-calls",
    "x-pdd-try-used",
    "x-pdd-try-remaining",
    "x-pdd-try-cap",
    "x-pdd-input-tokens",
    "x-pdd-cached-input-tokens",
    "x-pdd-usage-source",
    "host",
    "origin",
    "content-type",
    "cookie",
    "sec-fetch-site",
    "sec-fetch-dest",
    "sec-fetch-mode",
    "x-forwarded-host",
    "x-forwarded-proto",
    "x-forwarded-for",
];

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ServeOptions {
    pub allow_origins: Option<String>,
    pub trust_proxy: bool,
    pub serve_token: Option<String>,
    pub serve_header: Option<String>,
}

#[derive(Debug, Clone, Default)]
pub struct ParsedServeConfig {
    pub allow_origins: BTreeSet<String>,
    pub trust_proxy: bool,
    pub serve_token: Option<String>,
    pub serve_header: Option<String>,
    pub serve_header_display: Option<String>,
}

fn is_valid_http_header_name(name: &str) -> bool {
    !name.is_empty()
        && name.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b'!' | b'#'
                        | b'$'
                        | b'%'
                        | b'&'
                        | b'\''
                        | b'*'
                        | b'+'
                        | b'-'
                        | b'.'
                        | b'^'
                        | b'_'
                        | b'`'
                        | b'|'
                        | b'~'
                )
        })
}

pub fn parse_allowed_origin(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.contains('*') || trimmed.chars().any(char::is_whitespace) {
        return None;
    }
    let parsed = Url::parse(trimmed).ok()?;
    let scheme = parsed.scheme();
    if scheme != "http" && scheme != "https" {
        return None;
    }
    if !parsed.username().is_empty()
        || parsed.password().is_some()
        || parsed.query().is_some()
        || parsed.fragment().is_some()
        || (parsed.path() != "/" && !parsed.path().is_empty())
    {
        return None;
    }
    let host = parsed.host_str()?;
    let bare = if trimmed.ends_with('/') && !trimmed.ends_with("//") {
        &trimmed[..trimmed.len() - 1]
    } else {
        trimmed
    };
    if bare.contains('?') || bare.contains('#') {
        return None;
    }
    let after_scheme = &bare[scheme.len() + 3..];
    if after_scheme.contains('/') {
        return None;
    }
    let default_port = if scheme == "https" { 443 } else { 80 };
    let origin = match parsed.port() {
        Some(p) if p != default_port => format!("{scheme}://{host}:{p}"),
        _ => format!("{scheme}://{host}"),
    };
    Some(origin)
}

pub fn parse_host_header(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed.chars().any(|c| {
            c.is_whitespace() || matches!(c, '/' | '@' | '\\' | '?' | '#' | '\r' | '\n' | '\0')
        })
    {
        return None;
    }
    let parsed = Url::parse(&format!("http://{trimmed}")).ok()?;
    if !parsed.username().is_empty()
        || parsed.password().is_some()
        || parsed.path() != "/"
        || parsed.query().is_some()
        || parsed.fragment().is_some()
        || parsed.host_str().is_none()
    {
        return None;
    }
    if trimmed.starts_with('[') {
        let close = trimmed.find(']')?;
        let rest = &trimmed[close + 1..];
        if !rest.is_empty() {
            let port_str = rest.strip_prefix(':')?;
            let port: u32 = port_str.parse().ok()?;
            if port == 0 || port > 65535 || port_str.starts_with('0') {
                return None;
            }
        }
    } else if let Some((_, port_str)) = trimmed.split_once(':') {
        let port: u32 = port_str.parse().ok()?;
        if port == 0 || port > 65535 || port_str.starts_with('0') {
            return None;
        }
    }
    Some(trimmed.to_ascii_lowercase())
}

fn origin_from_host(proto: &str, host: &str) -> Option<String> {
    let parsed = Url::parse(&format!("{proto}://{host}")).ok()?;
    let h = parsed.host_str()?;
    let default_port = if proto == "https" { 443 } else { 80 };
    Some(match parsed.port() {
        Some(p) if p != default_port => format!("{proto}://{h}:{p}"),
        _ => format!("{proto}://{h}"),
    })
}

pub fn constant_time_eq(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    if ab.len() != bb.len() {
        return false;
    }
    let mut diff = 0u8;
    for (x, y) in ab.iter().zip(bb.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

pub fn parse_serve_options(opts: &ServeOptions) -> Result<ParsedServeConfig, (i32, String)> {
    let mut allow_origins = BTreeSet::new();
    if let Some(ref raw) = opts.allow_origins {
        let items: Vec<&str> = raw.split(',').collect();
        if items.is_empty() {
            return Err((
                2,
                "--allow-origins requires a comma-separated list of http:// or https:// origins."
                    .to_string(),
            ));
        }
        for item in items {
            let Some(origin) = parse_allowed_origin(item) else {
                return Err((
                    2,
                    format!(
                        "Invalid origin in --allow-origins: {}. Use exact http:// or https:// origins without paths or wildcards.",
                        cause_text(item, &[])
                    ),
                ));
            };
            allow_origins.insert(origin);
        }
        if allow_origins.is_empty() {
            return Err((
                2,
                "--allow-origins requires at least one http:// or https:// origin.".to_string(),
            ));
        }
    }

    let serve_token = if let Some(ref raw) = opts.serve_token {
        if raw.is_empty()
            || raw.trim() != raw
            || raw.contains('\r')
            || raw.contains('\n')
            || raw.contains('\0')
        {
            return Err((
                2,
                "--serve-token must be a non-empty token with no leading/trailing spaces or line breaks."
                    .to_string(),
            ));
        }
        remember_secret(raw);
        Some(raw.clone())
    } else {
        None
    };

    let (serve_header, serve_header_display) = if let Some(ref raw) = opts.serve_header {
        if serve_token.is_none() {
            return Err((2, "--serve-header requires --serve-token.".to_string()));
        }
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err((
                2,
                "--serve-header requires an HTTP header name.".to_string(),
            ));
        }
        if !is_valid_http_header_name(trimmed) {
            return Err((
                2,
                format!(
                    "Invalid HTTP header name for --serve-header: {}.",
                    cause_text(trimmed, &[])
                ),
            ));
        }
        let lower = trimmed.to_ascii_lowercase();
        if FORBIDDEN_GATE_HEADERS.contains(&lower.as_str()) {
            return Err((
                2,
                format!(
                    "--serve-header cannot use reserved header {}.",
                    cause_text(trimmed, &[])
                ),
            ));
        }
        (Some(lower), Some(trimmed.to_string()))
    } else {
        (None, None)
    };

    Ok(ParsedServeConfig {
        allow_origins,
        trust_proxy: opts.trust_proxy,
        serve_token,
        serve_header,
        serve_header_display,
    })
}

pub fn matches_serve_token(headers: &HashMap<String, String>, config: &ParsedServeConfig) -> bool {
    let Some(ref expected) = config.serve_token else {
        return true;
    };
    if let Some(ref hdr) = config.serve_header {
        return headers
            .get(hdr)
            .is_some_and(|v| constant_time_eq(v.trim(), expected));
    }
    if let Some(auth) = headers.get("authorization") {
        let trimmed = auth.trim();
        if trimmed.len() > 7
            && trimmed[..7].eq_ignore_ascii_case("bearer ")
            && constant_time_eq(trimmed[7..].trim(), expected)
        {
            return true;
        }
    }
    headers
        .get("x-pdd-serve-token")
        .is_some_and(|v| constant_time_eq(v.trim(), expected))
}

/// Validate `Host`, `X-Forwarded-Host`, `X-Forwarded-Proto`, `Origin`, and `Sec-Fetch-Site`.
/// Returns `Ok(Some(origin))` when an explicit `--allow-origins` CORS header must be emitted.
pub fn validate_host_and_origin(
    headers: &HashMap<String, String>,
    port: u16,
    is_screen_path: bool,
    config: &ParsedServeConfig,
) -> Result<Option<String>, (u16, String)> {
    let mut accepted_hosts = BTreeSet::new();
    accepted_hosts.insert(format!("127.0.0.1:{port}"));
    accepted_hosts.insert(format!("localhost:{port}"));
    if port == 80 {
        accepted_hosts.insert("127.0.0.1".to_string());
        accepted_hosts.insert("localhost".to_string());
    }
    let mut same_origins: BTreeSet<String> = accepted_hosts
        .iter()
        .map(|h| format!("http://{h}"))
        .collect();

    let host_raw = headers.get("host").map(String::as_str).unwrap_or("");
    if config.trust_proxy {
        let Some(host) = parse_host_header(host_raw) else {
            return Err((403, "Invalid or missing Host header.".to_string()));
        };
        let mut forwarded_host: Option<String> = None;
        if let Some(xfh_raw) = headers.get("x-forwarded-host") {
            let first = xfh_raw.split(',').next().unwrap_or("");
            let Some(parsed_xfh) = parse_host_header(first) else {
                return Err((403, "Invalid X-Forwarded-Host header.".to_string()));
            };
            forwarded_host = Some(parsed_xfh);
        }
        let mut protos: Vec<&str> = vec!["https", "http"];
        if let Some(xfp_raw) = headers.get("x-forwarded-proto") {
            let first = xfp_raw.split(',').next().unwrap_or("").trim();
            if first.eq_ignore_ascii_case("http") {
                protos = vec!["http"];
            } else if first.eq_ignore_ascii_case("https") {
                protos = vec!["https"];
            } else {
                return Err((403, "Invalid X-Forwarded-Proto header.".to_string()));
            }
        }
        let mut candidates = vec![host];
        if let Some(fh) = forwarded_host {
            candidates.push(fh);
        }
        for cand in candidates {
            for proto in &protos {
                if let Some(o) = origin_from_host(proto, &cand) {
                    same_origins.insert(o);
                }
            }
        }
    } else if !accepted_hosts.contains(&host_raw.trim().to_ascii_lowercase()) {
        return Err((
            403,
            "This local Try accepts requests only from its own origin.".to_string(),
        ));
    }

    let req_origin = headers.get("origin").map(|s| s.trim()).unwrap_or("");
    let is_explicit_origin =
        !is_screen_path && !req_origin.is_empty() && config.allow_origins.contains(req_origin);
    let origin_accepted =
        req_origin.is_empty() || same_origins.contains(req_origin) || is_explicit_origin;
    let cross_site = headers
        .get("sec-fetch-site")
        .is_some_and(|v| v.trim().eq_ignore_ascii_case("cross-site"));
    if !origin_accepted || (cross_site && !is_explicit_origin) {
        return Err((
            403,
            "This local Try accepts requests only from its own origin.".to_string(),
        ));
    }
    Ok(is_explicit_origin.then(|| req_origin.to_string()))
}
