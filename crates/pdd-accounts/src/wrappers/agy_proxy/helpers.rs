// Prompt: prompts/cli/pdd-agy.prompt.md

use super::dedupe::{replay_headers_with_content_length, CachedResponse};
use super::{ProxyBody, BLOCKED_HOSTS, LOOPBACK_NO_PROXY_ENTRIES, PLACEHOLDER, TLS_HOSTS};
use bytes::Bytes;
use http_body_util::{BodyExt, Full};
use hyper::body::{Body, Incoming};
use hyper::header::{AUTHORIZATION, CONNECTION, CONTENT_LENGTH};
use hyper::http::uri::Authority;
use hyper::{HeaderMap, Response, StatusCode};
use url::Url;

pub(super) enum GatewayRequestBody {
    Incoming(Incoming),
    Buffered(Bytes),
    Spilled {
        prefix: Bytes,
        overflow_chunk: Bytes,
        rest: Incoming,
    },
}

pub(super) enum BoundedBody {
    Complete(Bytes),
    Exceeded {
        prefix: Bytes,
        overflow_chunk: Bytes,
        rest: Incoming,
    },
    Error,
}

pub(super) fn build_gateway_url(route: &Url, host: &str, suffix: &str) -> Option<Url> {
    let prefix = format!("{}/{host}", route.as_str().trim_end_matches('/'));
    let url = Url::parse(&format!("{prefix}{suffix}")).ok()?;
    if !url.as_str().starts_with(&format!("{prefix}/")) || url.fragment().is_some() {
        return None;
    }
    Some(url)
}

pub(super) fn parse_content_length(headers: &HeaderMap) -> Option<usize> {
    headers
        .get(CONTENT_LENGTH)
        .and_then(|v| v.to_str().ok())
        .and_then(|s| s.trim().parse::<usize>().ok())
}

pub(super) async fn read_bounded_request_body(mut body: Incoming, max_bytes: usize) -> BoundedBody {
    if body.is_end_stream() {
        return BoundedBody::Complete(Bytes::new());
    }
    let mut buf: Vec<u8> = Vec::new();
    while let Some(frame_res) = body.frame().await {
        let Ok(frame) = frame_res else {
            return BoundedBody::Error;
        };
        let Ok(data) = frame.into_data() else {
            continue;
        };
        if data.is_empty() {
            continue;
        }
        if buf.len().saturating_add(data.len()) > max_bytes {
            return BoundedBody::Exceeded {
                prefix: Bytes::from(buf),
                overflow_chunk: data,
                rest: body,
            };
        }
        buf.extend_from_slice(&data);
    }
    BoundedBody::Complete(Bytes::from(buf))
}

pub(super) fn cached_response_to_http(cached: CachedResponse) -> Response<ProxyBody> {
    let headers = replay_headers_with_content_length(&cached);
    let mut response = Response::new(
        Full::new(cached.body)
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *response.status_mut() =
        StatusCode::from_u16(cached.status).unwrap_or(StatusCode::INTERNAL_SERVER_ERROR);
    *response.headers_mut() = headers;
    response
}

pub(super) fn authority_matches_host(target: &Authority, host: &str) -> bool {
    target
        .host()
        .trim_end_matches('.')
        .eq_ignore_ascii_case(host)
        && target.port_u16().unwrap_or(443) == 443
}

pub(super) fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

pub(super) fn is_loopback_host(host: &str) -> bool {
    let trimmed = host.trim_matches(['[', ']']);
    if trimmed.eq_ignore_ascii_case("localhost") {
        return true;
    }
    trimmed
        .parse::<std::net::IpAddr>()
        .is_ok_and(|ip| ip.is_loopback())
}

pub(in crate::wrappers) fn is_loopback_url(url: &Url) -> bool {
    match url.host() {
        Some(url::Host::Domain(domain)) => domain.eq_ignore_ascii_case("localhost"),
        Some(url::Host::Ipv4(ip)) => ip.is_loopback(),
        Some(url::Host::Ipv6(ip)) => ip.is_loopback(),
        None => false,
    }
}

pub(super) fn has_placeholder_bearer_auth(headers: &HeaderMap) -> bool {
    let mut saw_any = false;
    let mut all_placeholder = true;
    for value in headers.get_all(AUTHORIZATION) {
        saw_any = true;
        let matches = value.to_str().ok().is_some_and(|raw| {
            let mut parts = raw.split_whitespace();
            matches!(
                (parts.next(), parts.next(), parts.next()),
                (Some(scheme), Some(token), None)
                    if scheme.eq_ignore_ascii_case("bearer") && token == PLACEHOLDER
            )
        });
        if !matches {
            all_placeholder = false;
        }
    }
    saw_any && all_placeholder
}

fn normalize_no_proxy_host(entry: &str) -> Option<String> {
    let trimmed = entry.trim();
    if trimmed.is_empty() {
        return None;
    }
    let host_part = if let Some((host, port)) = trimmed.rsplit_once(':') {
        if !host.contains(':')
            && !host.starts_with('[')
            && !port.is_empty()
            && port.chars().all(|ch| ch.is_ascii_digit())
        {
            host
        } else {
            trimmed
        }
    } else {
        trimmed
    };
    let lower = host_part.to_ascii_lowercase();
    let stripped = lower
        .trim_start_matches('*')
        .trim_start_matches('.')
        .trim_end_matches('.');
    Some(stripped.to_string())
}

fn host_matches_no_proxy_entry(host: &str, entry: &str) -> bool {
    let trimmed = entry.trim();
    if trimmed == "*" {
        return true;
    }
    let Some(stripped) = normalize_no_proxy_host(trimmed) else {
        return false;
    };
    if stripped.is_empty() {
        return false;
    }
    let target = host.trim_matches(['[', ']']).to_ascii_lowercase();
    let target = target.trim_end_matches('.');
    target == stripped
        || (target.len() > stripped.len()
            && target.ends_with(&stripped)
            && target.as_bytes()[target.len() - stripped.len() - 1] == b'.')
}

pub(super) fn host_matches_no_proxy(host: &str, no_proxy: &str) -> bool {
    no_proxy
        .split(',')
        .map(str::trim)
        .filter(|e| !e.is_empty())
        .any(|entry| host_matches_no_proxy_entry(host, entry))
}

pub(super) fn sanitize_and_ensure_loopback_no_proxy(raw: Option<&str>) -> String {
    let mut entries: Vec<String> = Vec::new();
    let mut has_localhost = false;
    let mut has_ipv4_loopback = false;
    let mut has_ipv6_loopback = false;

    if let Some(raw) = raw {
        for entry in raw.split(',').map(str::trim) {
            if entry.is_empty() || no_proxy_entry_matches_managed_host(entry) {
                continue;
            }
            let lower = entry.to_ascii_lowercase();
            if lower == "localhost" {
                has_localhost = true;
            } else if lower == "127.0.0.1" {
                has_ipv4_loopback = true;
            } else if lower == "::1" || lower == "[::1]" {
                has_ipv6_loopback = true;
            }
            if !entries
                .iter()
                .any(|existing| existing.eq_ignore_ascii_case(entry))
            {
                entries.push(entry.to_string());
            }
        }
    }

    let mut prefix: Vec<String> = Vec::new();
    for (present, required) in [
        (has_localhost, LOOPBACK_NO_PROXY_ENTRIES[0]),
        (has_ipv4_loopback, LOOPBACK_NO_PROXY_ENTRIES[1]),
        (has_ipv6_loopback, LOOPBACK_NO_PROXY_ENTRIES[2]),
    ] {
        if !present {
            prefix.push(required.to_string());
        }
    }
    prefix.extend(entries);
    prefix.join(",")
}

fn no_proxy_entry_matches_managed_host(entry: &str) -> bool {
    let trimmed = entry.trim();
    if trimmed.is_empty() || trimmed == "*" {
        return true;
    }
    let Some(stripped) = normalize_no_proxy_host(trimmed) else {
        return true;
    };
    if stripped.is_empty() {
        return true;
    }
    TLS_HOSTS.iter().chain(BLOCKED_HOSTS.iter()).any(|managed| {
        *managed == stripped
            || (managed.len() > stripped.len()
                && managed.ends_with(&stripped)
                && managed.as_bytes()[managed.len() - stripped.len() - 1] == b'.')
    })
}

pub(super) fn filtered_headers(source: &HeaderMap) -> HeaderMap {
    let mut headers = source.clone();
    for value in source.get_all(CONNECTION) {
        if let Ok(value) = value.to_str() {
            for name in value.split(',') {
                headers.remove(name.trim());
            }
        }
    }
    for name in [
        "connection",
        "keep-alive",
        "proxy-connection",
        "proxy-authenticate",
        "proxy-authorization",
        "te",
        "trailer",
        "transfer-encoding",
        "upgrade",
    ] {
        headers.remove(name);
    }
    headers
}
