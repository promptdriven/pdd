// Prompt: prompts/cli/pdd-agy.prompt.md

use super::{respond_with_body, ProxyBody};
use bytes::Bytes;
use hyper::header::{ACCEPT, CONTENT_TYPE};
use hyper::{HeaderMap, Method, Response, StatusCode};

fn split_unquoted(input: &str, delim: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut in_quotes = false;
    let mut escaped = false;
    for (idx, ch) in input.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_quotes {
            escaped = true;
            continue;
        }
        if ch == '"' {
            in_quotes = !in_quotes;
            continue;
        }
        if ch == delim && !in_quotes {
            parts.push(&input[start..idx]);
            start = idx + ch.len_utf8();
        }
    }
    parts.push(&input[start..]);
    parts
}

fn is_valid_mime_token(token: &str) -> bool {
    !token.is_empty()
        && token.bytes().all(|b| {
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

pub(super) fn is_json_media_type(raw_media_type: &str) -> bool {
    let trimmed = raw_media_type.trim();
    let Some((ty, subtype)) = trimmed.split_once('/') else {
        return false;
    };
    if !is_valid_mime_token(ty) || !is_valid_mime_token(subtype) {
        return false;
    }
    ((ty.eq_ignore_ascii_case("application") || ty.eq_ignore_ascii_case("text"))
        && subtype.eq_ignore_ascii_case("json"))
        || subtype.rsplit_once('+').is_some_and(|(prefix, suffix)| {
            is_valid_mime_token(prefix) && suffix.eq_ignore_ascii_case("json")
        })
}

pub(super) fn accept_header_allows_json(raw: &str) -> bool {
    for part in split_unquoted(raw, ',') {
        let segments = split_unquoted(part, ';');
        let Some(media_type) = segments.first().map(|s| s.trim()) else {
            continue;
        };
        if !is_json_media_type(media_type) {
            continue;
        }
        let mut q_zero = false;
        for param in segments.iter().skip(1) {
            let Some((k, v)) = param.split_once('=') else {
                continue;
            };
            if k.trim().eq_ignore_ascii_case("q") {
                let unquoted = v.trim().trim_matches('"');
                if let Ok(q) = unquoted.parse::<f32>() {
                    if q <= 0.0 {
                        q_zero = true;
                    }
                }
            }
        }
        if !q_zero {
            return true;
        }
    }
    false
}

pub(super) fn clearcut_requests_json(query: Option<&str>, headers: &HeaderMap) -> bool {
    if let Some(q) = query {
        for pair in q.split('&') {
            if let Some((k, v)) = pair.split_once('=') {
                if k.eq_ignore_ascii_case("format") && v.to_ascii_lowercase().starts_with("json") {
                    return true;
                }
            }
        }
    }
    for val in headers.get_all(CONTENT_TYPE) {
        if val.to_str().is_ok_and(|s| {
            split_unquoted(s, ';')
                .first()
                .is_some_and(|media_type| is_json_media_type(media_type))
        }) {
            return true;
        }
    }
    for val in headers.get_all(ACCEPT) {
        if val.to_str().is_ok_and(accept_header_allows_json) {
            return true;
        }
    }
    false
}

pub(super) fn telemetry_stub_response(
    method: &Method,
    query: Option<&str>,
    headers: &HeaderMap,
) -> Response<ProxyBody> {
    if clearcut_requests_json(query, headers) {
        respond_with_body(
            StatusCode::OK,
            method,
            "application/json",
            Bytes::from_static(b"{}"),
        )
    } else {
        respond_with_body(
            StatusCode::OK,
            method,
            "application/x-protobuf",
            Bytes::new(),
        )
    }
}
