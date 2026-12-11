// Prompt: prompts/cli/pdd-agy.prompt.md

use base64::{engine::general_purpose::STANDARD, Engine};
use bytes::Bytes;
use futures_util::StreamExt;
use http_body_util::{
    combinators::UnsyncBoxBody, BodyDataStream, BodyExt, Full, LengthLimitError, Limited,
    StreamBody,
};
use hyper::body::{Body, Frame, Incoming};
use hyper::header::{
    AUTHORIZATION, CONNECTION, CONTENT_LENGTH, CONTENT_TYPE, HOST, PROXY_AUTHORIZATION,
};
use hyper::http::request::Parts as RequestParts;
use hyper::http::uri::Authority;
use hyper::server::conn::http1;
use hyper::service::service_fn;
use hyper::{HeaderMap, Method, Request, Response, StatusCode};
use hyper_util::rt::{TokioIo, TokioTimer};
use rcgen::{
    BasicConstraints, CertificateParams, DnType, ExtendedKeyUsagePurpose, IsCa, Issuer, KeyPair,
    KeyUsagePurpose,
};
use rustls::pki_types::{PrivateKeyDer, PrivatePkcs8KeyDer};
use std::collections::BTreeMap;
use std::convert::Infallible;
use std::io::{self, Write};
use std::net::Ipv4Addr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::oneshot;
use tokio_rustls::TlsAcceptor;
use url::Url;

const GOOGLE_HOSTS: [&str; 4] = [
    "daily-cloudcode-pa.googleapis.com",
    "cloudcode-pa.googleapis.com",
    "www.googleapis.com",
    "oauth2.googleapis.com",
];
const UPDATER: &str = "antigravity-cli-auto-updater-974169037036.us-central1.run.app";
const BLOCKED_HOSTS: [&str; 2] = ["play.googleapis.com", UPDATER];
pub(super) const PLACEHOLDER: &str = "pdd-agy-placeholder";
const MAX_OAUTH_TOKEN_BODY_BYTES: usize = 64 * 1024;
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(15);
const ACCEPT_WARNING_INTERVAL: Duration = Duration::from_secs(5);

type ProxyBody = UnsyncBoxBody<Bytes, reqwest::Error>;
pub(super) type LeaseInvalidator = Arc<dyn Fn() + Send + Sync>;

fn respond(status: StatusCode) -> Response<ProxyBody> {
    let mut response = Response::new(
        Full::new(Bytes::new())
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *response.status_mut() = status;
    response
}

fn session_tls(dir: &Path) -> io::Result<(TlsAcceptor, PathBuf)> {
    let mut ca_params = CertificateParams::default();
    ca_params.is_ca = IsCa::Ca(BasicConstraints::Constrained(0));
    ca_params
        .distinguished_name
        .push(DnType::CommonName, "pdd-agy session CA");
    ca_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    let ca_key = KeyPair::generate().map_err(io::Error::other)?;
    let ca = ca_params.self_signed(&ca_key).map_err(io::Error::other)?;
    let cert_path = dir.join("ca.pem");
    pdd_infra::fs_safe::write_atomic_private(&cert_path, ca.pem().as_bytes(), 0o700, 0o600)
        .map_err(io::Error::other)?;

    let issuer = Issuer::from_params(&ca_params, ca_key);
    let leaf_key = KeyPair::generate().map_err(io::Error::other)?;
    let mut leaf_params = CertificateParams::new(GOOGLE_HOSTS.map(String::from).to_vec())
        .map_err(io::Error::other)?;
    leaf_params
        .distinguished_name
        .push(DnType::CommonName, "pdd-agy session proxy");
    leaf_params.key_usages = vec![KeyUsagePurpose::DigitalSignature];
    leaf_params.extended_key_usages = vec![ExtendedKeyUsagePurpose::ServerAuth];
    let leaf = leaf_params
        .signed_by(&leaf_key, &issuer)
        .map_err(io::Error::other)?;
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(leaf_key.serialize_der()));
    let config = rustls::ServerConfig::builder_with_provider(Arc::new(
        rustls::crypto::ring::default_provider(),
    ))
    .with_safe_default_protocol_versions()
    .and_then(|builder| {
        builder
            .with_no_client_auth()
            .with_single_cert(vec![leaf.der().clone()], key)
    })
    .map_err(io::Error::other)?;
    Ok((TlsAcceptor::from(Arc::new(config)), cert_path))
}

struct Router {
    upstream: reqwest::Client,
    route: Url,
    grant: String,
    proxy_auth: String,
    tls: TlsAcceptor,
    invalidate_lease: Option<LeaseInvalidator>,
    direct_upstream: Option<Url>,
}

enum ForwardBody {
    Buffered(Bytes),
    Stream(Incoming),
}

pub(super) struct SessionProxy {
    url: String,
    ca_cert: PathBuf,
    shutdown: Option<oneshot::Sender<()>>,
    thread: Option<thread::JoinHandle<()>>,
}

impl SessionProxy {
    pub(super) fn configure_child(&self, env: &mut BTreeMap<String, String>) {
        for name in ["HTTPS_PROXY", "https_proxy"] {
            env.insert(name.into(), self.url.clone());
        }
        let no_proxy_keys: Vec<String> = env
            .keys()
            .filter(|key| key.eq_ignore_ascii_case("no_proxy"))
            .cloned()
            .collect();
        for name in no_proxy_keys {
            if let Some(existing) = env.get(&name).cloned() {
                let sanitized = sanitize_no_proxy(&existing);
                if sanitized.is_empty() {
                    env.remove(&name);
                } else {
                    env.insert(name, sanitized);
                }
            }
        }
        env.insert(
            "AGY_CA_CERT".into(),
            self.ca_cert.to_string_lossy().into_owned(),
        );
    }

    pub(super) fn start(
        dir: &Path,
        route: Url,
        grant: String,
        invalidate_lease: Option<LeaseInvalidator>,
        direct_upstream: Option<Url>,
    ) -> io::Result<Self> {
        if let Some(ref direct) = direct_upstream {
            if !is_loopback_url(&route) || !is_loopback_url(direct) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "direct upstream override requires loopback gateway and upstream URLs",
                ));
            }
        }
        let (tls, ca_cert) = session_tls(dir)?;
        let upstream = reqwest::Client::builder()
            .no_proxy()
            .redirect(reqwest::redirect::Policy::none())
            .connect_timeout(HANDSHAKE_TIMEOUT)
            .build()
            .map_err(io::Error::other)?;
        let listener = std::net::TcpListener::bind((Ipv4Addr::LOCALHOST, 0))?;
        listener.set_nonblocking(true)?;
        let addr = listener.local_addr()?;
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()?;
        let listener = {
            let _entered = runtime.enter();
            TcpListener::from_std(listener)?
        };
        let password = uuid::Uuid::new_v4().simple().to_string();
        let proxy_auth = format!("Basic {}", STANDARD.encode(format!("pdd-agy:{password}")));
        let url = format!("http://pdd-agy:{password}@{addr}");
        let (shutdown, mut stop) = oneshot::channel();
        let router = Arc::new(Router {
            upstream,
            route,
            grant,
            proxy_auth,
            tls,
            invalidate_lease,
            direct_upstream,
        });
        let thread = thread::Builder::new()
            .name("pdd-agy-proxy".into())
            .spawn(move || {
                runtime.block_on(async {
                    let mut next_accept_warning = Instant::now();
                    loop {
                        let result = tokio::select! {
                            _ = &mut stop => break,
                            result = listener.accept() => result,
                        };
                        let socket = match result {
                            Ok((socket, _)) => socket,
                            Err(error) => {
                                if Instant::now() >= next_accept_warning {
                                    let _ = writeln!(
                                        io::stderr().lock(),
                                        "pdd-agy: proxy accept failed: {error}"
                                    );
                                    next_accept_warning = Instant::now() + ACCEPT_WARNING_INTERVAL;
                                }
                                tokio::time::sleep(Duration::from_millis(100)).await;
                                continue;
                            }
                        };
                        let router = router.clone();
                        tokio::spawn(async move {
                            let _ = http1::Builder::new()
                                .timer(TokioTimer::new())
                                .serve_connection(
                                    TokioIo::new(socket),
                                    service_fn(move |req| router.clone().connect(req)),
                                )
                                .with_upgrades()
                                .await;
                        });
                    }
                });
            })?;
        Ok(Self {
            url,
            ca_cert,
            shutdown: Some(shutdown),
            thread: Some(thread),
        })
    }
}

impl Drop for SessionProxy {
    fn drop(&mut self) {
        if let Some(stop) = self.shutdown.take() {
            let _ = stop.send(());
        }
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

impl Router {
    async fn connect(
        self: Arc<Self>,
        mut req: Request<Incoming>,
    ) -> Result<Response<ProxyBody>, Infallible> {
        let response = self.handle_connect(&mut req).await;
        Ok(response)
    }

    async fn handle_connect(self: Arc<Self>, req: &mut Request<Incoming>) -> Response<ProxyBody> {
        if req.method() != Method::CONNECT {
            return respond(StatusCode::METHOD_NOT_ALLOWED);
        }
        if !req
            .headers()
            .get(PROXY_AUTHORIZATION)
            .is_some_and(|auth| auth.as_bytes() == self.proxy_auth.as_bytes())
        {
            let mut response = respond(StatusCode::PROXY_AUTHENTICATION_REQUIRED);
            response.headers_mut().insert(
                "proxy-authenticate",
                hyper::header::HeaderValue::from_static("Basic realm=\"pdd-agy\""),
            );
            return response;
        }
        let Some(target) = req.uri().authority().cloned() else {
            return respond(StatusCode::BAD_REQUEST);
        };
        let host = target.host().trim_end_matches('.').to_ascii_lowercase();
        let Some(port) = target.port_u16().filter(|p| *p != 0) else {
            return respond(StatusCode::BAD_REQUEST);
        };
        if target.as_str().contains('@') {
            return respond(StatusCode::BAD_REQUEST);
        }
        if BLOCKED_HOSTS.contains(&host.as_str()) {
            return respond(StatusCode::FORBIDDEN);
        }
        let upgrade = hyper::upgrade::on(req);
        if GOOGLE_HOSTS.contains(&host.as_str()) {
            if port != 443 {
                return respond(StatusCode::FORBIDDEN);
            }
            tokio::spawn(async move {
                let Ok(transport) = upgrade.await else { return };
                let Ok(Ok(tls)) = tokio::time::timeout(
                    HANDSHAKE_TIMEOUT,
                    self.tls.accept(TokioIo::new(transport)),
                )
                .await
                else {
                    return;
                };
                let _ = http1::Builder::new()
                    .timer(TokioTimer::new())
                    .serve_connection(
                        TokioIo::new(tls),
                        service_fn(move |req| {
                            let host = host.clone();
                            let router = self.clone();
                            async move { Ok::<_, Infallible>(router.forward(&host, req).await) }
                        }),
                    )
                    .await;
            });
        } else {
            let Ok(Ok(mut upstream)) = tokio::time::timeout(
                HANDSHAKE_TIMEOUT,
                TcpStream::connect((target.host().trim_matches(['[', ']']), port)),
            )
            .await
            else {
                return respond(StatusCode::BAD_GATEWAY);
            };
            tokio::spawn(async move {
                if let Ok(transport) = upgrade.await {
                    let _ =
                        tokio::io::copy_bidirectional(&mut TokioIo::new(transport), &mut upstream)
                            .await;
                }
            });
        }
        respond(StatusCode::OK)
    }

    async fn forward(&self, host: &str, req: Request<Incoming>) -> Response<ProxyBody> {
        let host_matches = req
            .headers()
            .get(HOST)
            .and_then(|value| value.to_str().ok())
            .and_then(|value| value.parse::<Authority>().ok())
            .is_some_and(|target| {
                target
                    .host()
                    .trim_end_matches('.')
                    .eq_ignore_ascii_case(host)
                    && target.port_u16().unwrap_or(443) == 443
            });
        if !host_matches || req.uri().authority().is_some() || !req.uri().path().starts_with('/') {
            return respond(StatusCode::BAD_REQUEST);
        }
        if host == "oauth2.googleapis.com" {
            let is_token_post = req.method() == Method::POST && req.uri().path() == "/token";
            let (parts, body) = req.into_parts();
            if is_token_post {
                let collected = match Limited::new(body, MAX_OAUTH_TOKEN_BODY_BYTES)
                    .collect()
                    .await
                {
                    Ok(collected) => collected.to_bytes(),
                    Err(error) => {
                        if error.downcast_ref::<LengthLimitError>().is_some() {
                            return respond(StatusCode::PAYLOAD_TOO_LARGE);
                        }
                        return respond(StatusCode::BAD_REQUEST);
                    }
                };
                if is_placeholder_oauth_token_request(&parts.headers, &collected) {
                    return placeholder_oauth_token_response();
                }
                return self
                    .forward_direct_upstream(host, parts, ForwardBody::Buffered(collected))
                    .await;
            }
            return self
                .forward_direct_upstream(host, parts, ForwardBody::Stream(body))
                .await;
        }
        if host == "www.googleapis.com" && !has_placeholder_bearer_auth(req.headers()) {
            let (parts, body) = req.into_parts();
            return self
                .forward_direct_upstream(host, parts, ForwardBody::Stream(body))
                .await;
        }

        let (parts, body) = req.into_parts();
        let suffix = parts.uri.path_and_query().map_or("/", |p| p.as_str());
        let prefix = format!("{}/{host}", self.route.as_str().trim_end_matches('/'));
        let Ok(url) = Url::parse(&format!("{prefix}{suffix}")) else {
            return respond(StatusCode::BAD_REQUEST);
        };
        if !url.as_str().starts_with(&format!("{prefix}/")) || url.fragment().is_some() {
            return respond(StatusCode::BAD_REQUEST);
        }
        let mut headers = filtered_headers(&parts.headers);
        headers.remove(HOST);
        headers.remove(AUTHORIZATION);
        headers.remove("cookie");
        let request = self
            .upstream
            .request(parts.method, url)
            .headers(headers)
            .bearer_auth(&self.grant);
        // A bodyless GET stays bodyless. Send other bodies as they arrive.
        let request = if body.is_end_stream() {
            request
        } else {
            request.body(reqwest::Body::wrap_stream(BodyDataStream::new(body)))
        };
        let Ok(upstream) = request.send().await else {
            return respond(StatusCode::BAD_GATEWAY);
        };
        let status = upstream.status();
        let already_invalidated = Arc::new(AtomicBool::new(false));
        if matches!(
            status,
            StatusCode::TOO_MANY_REQUESTS | StatusCode::UNAUTHORIZED | StatusCode::FORBIDDEN
        ) {
            if let Some(invalidate) = self.invalidate_lease.clone() {
                already_invalidated.store(true, Ordering::SeqCst);
                // Commit the local invalidation before the child can act on the response.
                let _ = tokio::task::spawn_blocking(move || invalidate()).await;
            }
        }
        let mut headers = filtered_headers(upstream.headers());
        for name in ["authorization", "set-cookie", "alt-svc", "www-authenticate"] {
            headers.remove(name);
        }
        let stream_invalidator = self.invalidate_lease.clone();
        let mut rolling = String::new();
        let body_stream = upstream.bytes_stream().map(move |chunk| {
            if let Ok(bytes) = &chunk {
                if let Some(invalidate) = stream_invalidator.as_ref() {
                    if !already_invalidated.load(Ordering::Relaxed)
                        && stream_chunk_reports_low_credit(&mut rolling, bytes)
                        && !already_invalidated.swap(true, Ordering::SeqCst)
                    {
                        let invalidate = Arc::clone(invalidate);
                        tokio::task::spawn_blocking(move || invalidate());
                    }
                }
            }
            chunk.map(Frame::data)
        });
        let mut response = Response::new(StreamBody::new(body_stream).boxed_unsync());
        *response.status_mut() = status;
        *response.headers_mut() = headers;
        response
    }

    async fn forward_direct_upstream(
        &self,
        host: &str,
        parts: RequestParts,
        body: ForwardBody,
    ) -> Response<ProxyBody> {
        if !matches!(host, "oauth2.googleapis.com" | "www.googleapis.com") {
            return respond(StatusCode::BAD_REQUEST);
        }
        let suffix = parts.uri.path_and_query().map_or("/", |p| p.as_str());
        if !suffix.starts_with('/') || suffix.starts_with("//") {
            return respond(StatusCode::BAD_REQUEST);
        }
        let url = if let Some(base) = &self.direct_upstream {
            let prefix = format!("{}/{host}", base.as_str().trim_end_matches('/'));
            let Ok(url) = Url::parse(&format!("{prefix}{suffix}")) else {
                return respond(StatusCode::BAD_REQUEST);
            };
            if !url.as_str().starts_with(&format!("{prefix}/")) || url.fragment().is_some() {
                return respond(StatusCode::BAD_REQUEST);
            }
            url
        } else {
            let Ok(url) = Url::parse(&format!("https://{host}{suffix}")) else {
                return respond(StatusCode::BAD_REQUEST);
            };
            if url.scheme() != "https"
                || url.host_str() != Some(host)
                || url.port().is_some()
                || !url.username().is_empty()
                || url.password().is_some()
                || url.fragment().is_some()
            {
                return respond(StatusCode::BAD_REQUEST);
            }
            url
        };
        let mut headers = filtered_headers(&parts.headers);
        headers.remove(HOST);
        let request = self.upstream.request(parts.method, url);
        let request = match body {
            ForwardBody::Buffered(bytes) => {
                headers.remove(CONTENT_LENGTH);
                request.headers(headers).body(bytes)
            }
            ForwardBody::Stream(incoming) => {
                let request = request.headers(headers);
                if incoming.is_end_stream() {
                    request
                } else {
                    request.body(reqwest::Body::wrap_stream(BodyDataStream::new(incoming)))
                }
            }
        };
        let Ok(upstream) = request.send().await else {
            return respond(StatusCode::BAD_GATEWAY);
        };
        let status = upstream.status();
        let mut headers = filtered_headers(upstream.headers());
        headers.remove("alt-svc");
        let body_stream = upstream.bytes_stream().map(|chunk| chunk.map(Frame::data));
        let mut response = Response::new(StreamBody::new(body_stream).boxed_unsync());
        *response.status_mut() = status;
        *response.headers_mut() = headers;
        response
    }
}

fn placeholder_oauth_token_response() -> Response<ProxyBody> {
    let body = serde_json::json!({
        "access_token": PLACEHOLDER,
        "token_type": "Bearer",
        "expires_in": 3600,
    })
    .to_string();
    let mut response = Response::new(
        Full::new(Bytes::from(body))
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    response
        .headers_mut()
        .insert(CONTENT_TYPE, "application/json".parse().unwrap());
    response
}

fn is_placeholder_oauth_token_request(headers: &HeaderMap, body: &[u8]) -> bool {
    if body.is_empty() {
        return false;
    }
    let content_type = headers
        .get(CONTENT_TYPE)
        .and_then(|value| value.to_str().ok())
        .map(|value| {
            value
                .split(';')
                .next()
                .unwrap_or("")
                .trim()
                .to_ascii_lowercase()
        });
    if content_type.as_deref() == Some("application/json") {
        return json_refresh_token_is_placeholder(body);
    }
    if form_refresh_token_is_placeholder(body) {
        return true;
    }
    if content_type.is_none() {
        return json_refresh_token_is_placeholder(body);
    }
    false
}

fn is_loopback_url(url: &Url) -> bool {
    url.host_str().is_some_and(|h| {
        matches!(
            h.to_ascii_lowercase().as_str(),
            "localhost" | "127.0.0.1" | "[::1]"
        )
    })
}

fn form_refresh_token_is_placeholder(body: &[u8]) -> bool {
    let mut refresh_token_count = 0usize;
    let mut all_placeholder = true;
    for (key, value) in url::form_urlencoded::parse(body) {
        if key == "refresh_token" {
            refresh_token_count += 1;
            if value != PLACEHOLDER {
                all_placeholder = false;
            }
        }
    }
    refresh_token_count == 1 && all_placeholder
}

fn json_refresh_token_is_placeholder(body: &[u8]) -> bool {
    struct PlaceholderRefreshVisitor;

    impl<'de> serde::de::Visitor<'de> for PlaceholderRefreshVisitor {
        type Value = bool;

        fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str("a JSON object")
        }

        fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
        where
            A: serde::de::MapAccess<'de>,
        {
            let mut refresh_token_count = 0usize;
            let mut all_placeholder = true;
            while let Some(key) = map.next_key::<std::borrow::Cow<'de, str>>()? {
                if key == "refresh_token" {
                    refresh_token_count += 1;
                    let value = map.next_value::<serde_json::Value>()?;
                    if value.as_str() != Some(PLACEHOLDER) {
                        all_placeholder = false;
                    }
                } else {
                    let _ = map.next_value::<serde::de::IgnoredAny>()?;
                }
            }
            Ok(refresh_token_count == 1 && all_placeholder)
        }
    }

    struct PlaceholderRefreshPayload(bool);

    impl<'de> serde::Deserialize<'de> for PlaceholderRefreshPayload {
        fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
        where
            D: serde::Deserializer<'de>,
        {
            deserializer
                .deserialize_map(PlaceholderRefreshVisitor)
                .map(Self)
        }
    }

    matches!(
        serde_json::from_slice::<PlaceholderRefreshPayload>(body),
        Ok(PlaceholderRefreshPayload(true))
    )
}

fn has_placeholder_bearer_auth(headers: &HeaderMap) -> bool {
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

fn sanitize_no_proxy(raw: &str) -> String {
    raw.split(',')
        .map(str::trim)
        .filter(|entry| !entry.is_empty() && !no_proxy_entry_matches_managed_host(entry))
        .collect::<Vec<_>>()
        .join(",")
}

fn no_proxy_entry_matches_managed_host(entry: &str) -> bool {
    let trimmed = entry.trim();
    if trimmed.is_empty() || trimmed == "*" {
        return true;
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
    if stripped.is_empty() {
        return true;
    }
    GOOGLE_HOSTS
        .iter()
        .chain(BLOCKED_HOSTS.iter())
        .any(|managed| {
            *managed == stripped
                || (managed.len() > stripped.len()
                    && managed.ends_with(stripped)
                    && managed.as_bytes()[managed.len() - stripped.len() - 1] == b'.')
        })
}

const STREAM_LOW_CREDIT_MARKERS: [&str; 4] = [
    "your ai credits balance is too low to continue",
    "resource_exhausted",
    "insufficient_quota",
    "quota_exhausted",
];

fn stream_chunk_reports_low_credit(rolling: &mut String, chunk: &[u8]) -> bool {
    let text = String::from_utf8_lossy(chunk).to_ascii_lowercase();
    rolling.push_str(&text);
    let matched = STREAM_LOW_CREDIT_MARKERS
        .iter()
        .any(|marker| rolling.contains(marker));
    const KEEP_TAIL_BYTES: usize = 96;
    if rolling.len() > KEEP_TAIL_BYTES {
        let mut cut = rolling.len() - KEEP_TAIL_BYTES;
        while cut < rolling.len() && !rolling.is_char_boundary(cut) {
            cut += 1;
        }
        rolling.drain(..cut);
    }
    matched
}

fn filtered_headers(source: &HeaderMap) -> HeaderMap {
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
