// Prompt: prompts/cli/pdd-agy.prompt.md

use bytes::Bytes;
use http_body_util::{combinators::UnsyncBoxBody, BodyExt, Full};
use hyper::header::{HeaderValue, ACCEPT, CONTENT_LENGTH, CONTENT_TYPE};
use hyper::{HeaderMap, Method, Response, StatusCode};

type ClearcutBody = UnsyncBoxBody<Bytes, reqwest::Error>;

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

fn is_json_media_type(raw_media_type: &str) -> bool {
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

fn accept_header_allows_json(raw: &str) -> bool {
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
                    if !q.is_finite() || q <= 0.0 {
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

fn clearcut_requests_json(query: Option<&str>, headers: &HeaderMap) -> bool {
    if let Some(q) = query {
        for pair in q.split('&') {
            if let Some((k, v)) = pair.split_once('=') {
                if k.eq_ignore_ascii_case("format")
                    && v.as_bytes()
                        .get(..4)
                        .is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"json"))
                {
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

fn respond_with_body(
    status: StatusCode,
    method: &Method,
    content_type: &'static str,
    body: Bytes,
) -> Response<ClearcutBody> {
    let len = body.len();
    let wire_body = if *method == Method::HEAD {
        Bytes::new()
    } else {
        body
    };
    let mut response = Response::new(
        Full::new(wire_body)
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *response.status_mut() = status;
    response
        .headers_mut()
        .insert(CONTENT_TYPE, HeaderValue::from_static(content_type));
    if let Ok(cl) = HeaderValue::from_str(&len.to_string()) {
        response.headers_mut().insert(CONTENT_LENGTH, cl);
    }
    response
}

pub(super) fn telemetry_stub_response(
    method: &Method,
    query: Option<&str>,
    headers: &HeaderMap,
) -> Response<ClearcutBody> {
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

#[cfg(test)]
mod tests {
    use super::*;

    fn collect_body(response: Response<ClearcutBody>) -> Bytes {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        rt.block_on(response.into_body().collect())
            .unwrap()
            .to_bytes()
    }

    #[test]
    fn clearcut_telemetry_stub_returns_200_for_protobuf_and_json() {
        let empty_headers = HeaderMap::new();
        let proto = telemetry_stub_response(&Method::POST, None, &empty_headers);
        assert_eq!(proto.status(), StatusCode::OK);
        assert_eq!(
            proto.headers().get(CONTENT_TYPE).unwrap(),
            "application/x-protobuf"
        );
        assert_eq!(proto.headers().get(CONTENT_LENGTH).unwrap(), "0");
        assert!(collect_body(proto).is_empty());

        let json_q = telemetry_stub_response(
            &Method::POST,
            Some("format=json&hasfast=true"),
            &empty_headers,
        );
        assert_eq!(json_q.status(), StatusCode::OK);
        assert_eq!(
            json_q.headers().get(CONTENT_TYPE).unwrap(),
            "application/json"
        );
        assert_eq!(json_q.headers().get(CONTENT_LENGTH).unwrap(), "2");
        assert_eq!(collect_body(json_q), Bytes::from_static(b"{}"));

        let json_proto3_q =
            telemetry_stub_response(&Method::POST, Some("format=JSON_PROTO3"), &empty_headers);
        assert_eq!(json_proto3_q.status(), StatusCode::OK);
        assert_eq!(
            json_proto3_q.headers().get(CONTENT_TYPE).unwrap(),
            "application/json"
        );
        assert_eq!(collect_body(json_proto3_q), Bytes::from_static(b"{}"));

        let mut json_hdrs = HeaderMap::new();
        json_hdrs.insert(
            CONTENT_TYPE,
            HeaderValue::from_static("application/json; charset=utf-8"),
        );
        let json_h = telemetry_stub_response(&Method::POST, None, &json_hdrs);
        assert_eq!(json_h.status(), StatusCode::OK);
        assert_eq!(
            json_h.headers().get(CONTENT_TYPE).unwrap(),
            "application/json"
        );
        assert_eq!(json_h.headers().get(CONTENT_LENGTH).unwrap(), "2");
        assert_eq!(collect_body(json_h), Bytes::from_static(b"{}"));

        let mut accept_q0 = HeaderMap::new();
        accept_q0.insert(
            ACCEPT,
            HeaderValue::from_static("application/json;q=0, application/x-protobuf"),
        );
        let proto_q0 = telemetry_stub_response(&Method::POST, None, &accept_q0);
        assert_eq!(proto_q0.status(), StatusCode::OK);
        assert_eq!(
            proto_q0.headers().get(CONTENT_TYPE).unwrap(),
            "application/x-protobuf"
        );
        assert_eq!(proto_q0.headers().get(CONTENT_LENGTH).unwrap(), "0");
        assert!(collect_body(proto_q0).is_empty());

        let mut accept_json = HeaderMap::new();
        accept_json.insert(ACCEPT, HeaderValue::from_static("application/json;q=0.9"));
        let json_acc = telemetry_stub_response(&Method::POST, None, &accept_json);
        assert_eq!(json_acc.status(), StatusCode::OK);
        assert_eq!(
            json_acc.headers().get(CONTENT_TYPE).unwrap(),
            "application/json"
        );
        assert_eq!(json_acc.headers().get(CONTENT_LENGTH).unwrap(), "2");
        assert_eq!(collect_body(json_acc), Bytes::from_static(b"{}"));

        let head_json = telemetry_stub_response(&Method::HEAD, Some("format=json"), &empty_headers);
        assert_eq!(head_json.status(), StatusCode::OK);
        assert_eq!(
            head_json.headers().get(CONTENT_TYPE).unwrap(),
            "application/json"
        );
        assert_eq!(head_json.headers().get(CONTENT_LENGTH).unwrap(), "2");
        assert!(
            collect_body(head_json).is_empty(),
            "HEAD JSON response must carry an empty wire body"
        );

        let head_proto = telemetry_stub_response(&Method::HEAD, None, &empty_headers);
        assert_eq!(head_proto.status(), StatusCode::OK);
        assert_eq!(
            head_proto.headers().get(CONTENT_TYPE).unwrap(),
            "application/x-protobuf"
        );
        assert_eq!(head_proto.headers().get(CONTENT_LENGTH).unwrap(), "0");
        assert!(collect_body(head_proto).is_empty());
    }

    #[test]
    fn clearcut_media_type_parsing_rejects_json_in_parameters_and_respects_q_zero() {
        let mut hdrs_param = HeaderMap::new();
        hdrs_param.insert(
            CONTENT_TYPE,
            HeaderValue::from_static("application/x-protobuf; profile=\"json\""),
        );
        hdrs_param.insert(
            ACCEPT,
            HeaderValue::from_static("application/json;q=0, application/x-protobuf"),
        );
        assert!(
            !clearcut_requests_json(None, &hdrs_param),
            "protobuf with profile=\"json\" and Accept application/json;q=0 must stay protobuf"
        );

        let mut hdrs_quoted_q0 = HeaderMap::new();
        hdrs_quoted_q0.insert(
            ACCEPT,
            HeaderValue::from_static("application/json; foo=\"a,b\"; q=0, application/x-protobuf"),
        );
        assert!(!clearcut_requests_json(None, &hdrs_quoted_q0));

        let mut hdrs_escaped_quote_q0 = HeaderMap::new();
        hdrs_escaped_quote_q0.insert(
            ACCEPT,
            HeaderValue::from_static(
                "application/json; foo=\"a\\\"b,c\"; q=\"0.000\", application/x-protobuf",
            ),
        );
        assert!(!clearcut_requests_json(None, &hdrs_escaped_quote_q0));

        let mut hdrs_nan_q = HeaderMap::new();
        hdrs_nan_q.insert(ACCEPT, HeaderValue::from_static("application/json; q=NaN"));
        assert!(!clearcut_requests_json(None, &hdrs_nan_q));

        let mut hdrs_wildcard = HeaderMap::new();
        hdrs_wildcard.insert(ACCEPT, HeaderValue::from_static("*/*"));
        assert!(!clearcut_requests_json(None, &hdrs_wildcard));

        let mut hdrs_plus_json = HeaderMap::new();
        hdrs_plus_json.insert(
            ACCEPT,
            HeaderValue::from_static("application/vnd.clearcut+json;q=0.9"),
        );
        assert!(clearcut_requests_json(None, &hdrs_plus_json));

        let mut hdrs_text_json = HeaderMap::new();
        hdrs_text_json.insert(ACCEPT, HeaderValue::from_static("text/json"));
        assert!(clearcut_requests_json(None, &hdrs_text_json));

        let mut hdrs_ct_json = HeaderMap::new();
        hdrs_ct_json.insert(
            CONTENT_TYPE,
            HeaderValue::from_static("application/json; charset=utf-8"),
        );
        assert!(clearcut_requests_json(None, &hdrs_ct_json));

        let mut hdrs_malformed = HeaderMap::new();
        hdrs_malformed.insert(
            ACCEPT,
            HeaderValue::from_static("application/x-protobuf, application/not a type+json"),
        );
        assert!(
            !clearcut_requests_json(None, &hdrs_malformed),
            "malformed MIME token containing spaces must be rejected"
        );

        let mut hdrs_empty_plus_prefix = HeaderMap::new();
        hdrs_empty_plus_prefix.insert(ACCEPT, HeaderValue::from_static("application/+json"));
        assert!(!clearcut_requests_json(None, &hdrs_empty_plus_prefix));

        assert!(!clearcut_requests_json(Some("format=é"), &HeaderMap::new()));
    }
}
