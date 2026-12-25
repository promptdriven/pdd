// Prompt: prompts/cli/pdd-agy.prompt.md

mod clearcut;
mod dedupe;
mod diagnostics;
mod helpers;
mod stream;

#[cfg(test)]
use self::clearcut::clearcut_requests_json;
use self::clearcut::telemetry_stub_response;
use self::diagnostics::{
    bad_gateway_diagnostic_response, emit_proxy_stderr, format_upstream_stream_error_log_line,
    safe_host_for_diagnostic, safe_path_for_diagnostic,
};
#[cfg(test)]
use self::diagnostics::{TEST_CAPTURED_STDERR, TEST_STDERR_CAPTURE_LOCK};
pub(super) use self::helpers::is_loopback_url;
use self::helpers::{
    authority_matches_host, build_gateway_url, cached_response_to_http, constant_time_eq,
    filtered_headers, has_placeholder_bearer_auth, host_matches_no_proxy, is_loopback_host,
    parse_content_length, read_bounded_request_body, sanitize_and_ensure_loopback_no_proxy,
    BoundedBody, GatewayRequestBody,
};
#[cfg(test)]
use crate::proxy_http::strip_urls_from_text;
use crate::proxy_http::{
    buffer_unknown_len_body, buffer_unknown_len_body_with_prefix, classify_upstream_error,
    format_redacted_reqwest_error, is_idempotent_method, sanitize_single_line_detail,
    should_retry_upstream_send, StderrRateLimiter, TrackLocalIo, UpstreamErrorKind,
    MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES,
};

use self::dedupe::{
    classify_dedupe_request, classify_pre_body, has_unsafe_request_headers,
    has_unsafe_response_headers, sanitize_response_headers, serialized_header_bytes, sha256_hex,
    ClassifyInput, LiveLookup, PreBodyClassification, EMPTY_BODY_SHA256, MAX_CACHE_BYTES,
    MAX_POST_REQUEST_BODY_BYTES, SINGLEFLIGHT_WAIT_TIMEOUT,
};
pub(super) use self::dedupe::{DedupeCache, PurgeReason};
use self::stream::{
    apply_gateway_gzip_request_headers, classify_gateway_response, join_header_values,
    response_has_flag_header, LowCreditStreamScanner, LEASE_INVALID_HEADER,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use bytes::Bytes;
use futures_util::StreamExt;
use http_body_util::{combinators::UnsyncBoxBody, BodyDataStream, BodyExt, Full, StreamBody};
use hyper::body::{Body, Frame, Incoming};
use hyper::header::{
    ACCEPT_ENCODING, AUTHORIZATION, CONTENT_LENGTH, CONTENT_TYPE, HOST, PROXY_AUTHORIZATION,
};
use hyper::http::request::Parts as RequestParts;
use hyper::http::uri::Authority;
use hyper::server::conn::http1;
use hyper::service::service_fn;
use hyper::{HeaderMap, Method, Request, Response, StatusCode, Version};
use hyper_util::rt::{TokioExecutor, TokioIo, TokioTimer};
use hyper_util::server::conn::auto as hyper_auto;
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
use std::sync::{Arc, RwLock};
use std::thread;
use std::time::{Duration, Instant};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{oneshot, Mutex as TokioMutex};
use tokio_rustls::TlsAcceptor;
use url::Url;

const GATEWAY_HOSTS: [&str; 3] = [
    "daily-cloudcode-pa.googleapis.com",
    "cloudcode-pa.googleapis.com",
    "aicode.googleapis.com",
];
const TELEMETRY_HOST: &str = "play.googleapis.com";
const UPDATER: &str = "antigravity-cli-auto-updater-974169037036.us-central1.run.app";
const TLS_HOSTS: [&str; 4] = [
    "daily-cloudcode-pa.googleapis.com",
    "cloudcode-pa.googleapis.com",
    "aicode.googleapis.com",
    TELEMETRY_HOST,
];
const USERINFO_OVERRIDE_PATH: &str = "/__pdd_agy_userinfo";
const USERINFO_OVERRIDE_PREFIX: &str = "/__pdd_agy_userinfo/";
const USERINFO_UPSTREAM_HOST: &str = "www.googleapis.com";
const USERINFO_UPSTREAM_PATH: &str = "/oauth2/v2/userinfo";
const BLOCKED_HOSTS: [&str; 1] = [UPDATER];
const LOOPBACK_NO_PROXY_ENTRIES: [&str; 3] = ["localhost", "127.0.0.1", "::1"];
pub(super) const PLACEHOLDER: &str = "pdd-agy-placeholder";
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(15);
const ACCEPT_WARNING_INTERVAL: Duration = Duration::from_secs(5);
const UPSTREAM_POOL_IDLE_TIMEOUT: Duration = Duration::from_secs(30);
const UPSTREAM_TCP_KEEPALIVE: Duration = Duration::from_secs(30);
const UPSTREAM_HTTP2_KEEP_ALIVE_INTERVAL: Duration = Duration::from_secs(30);
const UPSTREAM_HTTP2_KEEP_ALIVE_TIMEOUT: Duration = Duration::from_secs(10);

type ProxyBody = UnsyncBoxBody<Bytes, reqwest::Error>;
pub(super) type LeaseInvalidator = Arc<dyn Fn(&str) + Send + Sync>;

#[derive(Clone, Debug)]
pub(super) struct LeaseRoute {
    pub lease_id: String,
    pub route: Url,
    pub grant: String,
}

#[cfg(test)]
fn lease_id_from_route(route: &Url) -> String {
    route
        .path()
        .trim_end_matches('/')
        .rsplit('/')
        .next()
        .unwrap_or("")
        .to_string()
}

pub(super) type LeaseReacquirer = Arc<dyn Fn(&str) -> Option<LeaseRoute> + Send + Sync>;

#[derive(Clone, Debug, Default)]
pub(super) struct UpstreamProxyConfig {
    https_proxy: Option<Url>,
    no_proxy: String,
}

impl UpstreamProxyConfig {
    pub(super) fn from_env(env: &BTreeMap<String, String>) -> Self {
        let raw_proxy = ["HTTPS_PROXY", "https_proxy", "HTTP_PROXY", "http_proxy"]
            .iter()
            .find_map(|key| env.get(*key).map(|v| v.trim()).filter(|v| !v.is_empty()));
        let https_proxy = raw_proxy
            .and_then(|raw| Url::parse(raw).ok())
            .filter(|url| matches!(url.scheme(), "http" | "https") && url.host_str().is_some());
        let mut no_proxy_parts = Vec::new();
        for (key, value) in env {
            if key.eq_ignore_ascii_case("no_proxy") {
                for entry in value.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    no_proxy_parts.push(entry.to_string());
                }
            }
        }
        Self {
            https_proxy,
            no_proxy: no_proxy_parts.join(","),
        }
    }

    fn proxy_for_host(&self, host: &str) -> Option<&Url> {
        let proxy = self.https_proxy.as_ref()?;
        if is_loopback_host(host) || host_matches_no_proxy(host, &self.no_proxy) {
            return None;
        }
        Some(proxy)
    }

    fn proxy_for_url(&self, url: &Url) -> Option<Url> {
        let host = url.host_str()?;
        self.proxy_for_host(host).cloned()
    }

    fn apply_to_client(&self, builder: reqwest::ClientBuilder) -> reqwest::ClientBuilder {
        if self.https_proxy.is_none() {
            return builder;
        }
        let proxy_cfg = self.clone();
        builder.proxy(reqwest::Proxy::custom(move |url| {
            proxy_cfg.proxy_for_url(url)
        }))
    }
}

fn respond(status: StatusCode) -> Response<ProxyBody> {
    let mut response = Response::new(
        Full::new(Bytes::new())
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *response.status_mut() = status;
    response
}

fn respond_with_body(
    status: StatusCode,
    method: &Method,
    content_type: &'static str,
    body: Bytes,
) -> Response<ProxyBody> {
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
    response.headers_mut().insert(
        CONTENT_TYPE,
        hyper::header::HeaderValue::from_static(content_type),
    );
    if let Ok(cl) = hyper::header::HeaderValue::from_str(&len.to_string()) {
        response.headers_mut().insert(CONTENT_LENGTH, cl);
    }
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
    let mut leaf_params =
        CertificateParams::new(TLS_HOSTS.map(String::from).to_vec()).map_err(io::Error::other)?;
    leaf_params
        .distinguished_name
        .push(DnType::CommonName, "pdd-agy session proxy");
    leaf_params.key_usages = vec![KeyUsagePurpose::DigitalSignature];
    leaf_params.extended_key_usages = vec![ExtendedKeyUsagePurpose::ServerAuth];
    let leaf = leaf_params
        .signed_by(&leaf_key, &issuer)
        .map_err(io::Error::other)?;
    let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(leaf_key.serialize_der()));
    let mut config = rustls::ServerConfig::builder_with_provider(Arc::new(
        rustls::crypto::ring::default_provider(),
    ))
    .with_safe_default_protocol_versions()
    .and_then(|builder| {
        builder
            .with_no_client_auth()
            .with_single_cert(vec![leaf.der().clone()], key)
    })
    .map_err(io::Error::other)?;
    config.alpn_protocols = vec![b"h2".to_vec(), b"http/1.1".to_vec()];
    Ok((TlsAcceptor::from(Arc::new(config)), cert_path))
}

const FAILED_ROTATION_COOLDOWN: Duration = Duration::from_secs(5);

#[derive(Default)]
struct RotationState {
    in_flight: Option<String>,
    last_failed: Option<(String, Instant)>,
}

struct RotationGuard {
    state: Arc<std::sync::Mutex<RotationState>>,
    done: Arc<tokio::sync::Notify>,
    failed_lease_id: String,
    rotated: bool,
}

impl Drop for RotationGuard {
    fn drop(&mut self) {
        {
            let mut guard = self.state.lock().unwrap_or_else(|err| err.into_inner());
            guard.in_flight = None;
            if self.rotated {
                guard.last_failed = None;
            } else {
                guard.last_failed = Some((self.failed_lease_id.clone(), Instant::now()));
            }
        }
        self.done.notify_waiters();
    }
}

struct Router {
    upstream: reqwest::Client,
    lease_route: Arc<RwLock<LeaseRoute>>,
    proxy_auth: String,
    proxy_pass: String,
    userinfo_path: String,
    userinfo_token: String,
    tls: TlsAcceptor,
    invalidate_lease: Option<LeaseInvalidator>,
    reacquire_lease: Option<LeaseReacquirer>,
    reacquire_lock: Arc<TokioMutex<()>>,
    rotation_state: Arc<std::sync::Mutex<RotationState>>,
    rotation_done: Arc<tokio::sync::Notify>,
    direct_upstream: Option<Url>,
    upstream_proxy: UpstreamProxyConfig,
    dedupe: Arc<DedupeCache>,
    error_log_limiter: Arc<StderrRateLimiter>,
}

pub(super) struct SessionProxy {
    url: String,
    userinfo_url: String,
    ca_cert: PathBuf,
    dedupe: Arc<DedupeCache>,
    shutdown: Option<oneshot::Sender<()>>,
    thread: Option<thread::JoinHandle<()>>,
}

impl SessionProxy {
    pub(super) fn configure_child(&self, env: &mut BTreeMap<String, String>) {
        for name in ["HTTPS_PROXY", "https_proxy"] {
            env.insert(name.into(), self.url.clone());
        }
        let upper_existing = env.get("NO_PROXY").cloned();
        let lower_existing = env.get("no_proxy").cloned();
        let other_no_proxy_keys: Vec<String> = env
            .keys()
            .filter(|key| {
                key.eq_ignore_ascii_case("no_proxy")
                    && key.as_str() != "NO_PROXY"
                    && key.as_str() != "no_proxy"
            })
            .cloned()
            .collect();
        for key in other_no_proxy_keys {
            env.remove(&key);
        }
        let upper = sanitize_and_ensure_loopback_no_proxy(upper_existing.as_deref());
        let lower = sanitize_and_ensure_loopback_no_proxy(lower_existing.as_deref());
        env.insert("NO_PROXY".into(), upper);
        env.insert("no_proxy".into(), lower);
        env.insert(
            "AGY_CA_CERT".into(),
            self.ca_cert.to_string_lossy().into_owned(),
        );
        env.insert("USER_INFO_OVERRIDE_URL".into(), self.userinfo_url.clone());
    }

    #[cfg(test)]
    pub(super) fn start(
        dir: &Path,
        route: Url,
        grant: String,
        invalidate_lease: Option<LeaseInvalidator>,
        reacquire_lease: Option<LeaseReacquirer>,
        direct_upstream: Option<Url>,
        upstream_proxy: UpstreamProxyConfig,
    ) -> io::Result<Self> {
        let lease_id = lease_id_from_route(&route);
        Self::start_with_dedupe(
            dir,
            LeaseRoute {
                lease_id,
                route,
                grant,
            },
            invalidate_lease,
            reacquire_lease,
            direct_upstream,
            upstream_proxy,
            Arc::new(DedupeCache::new()),
        )
    }

    pub(super) fn start_with_dedupe(
        dir: &Path,
        initial_lease: LeaseRoute,
        invalidate_lease: Option<LeaseInvalidator>,
        reacquire_lease: Option<LeaseReacquirer>,
        direct_upstream: Option<Url>,
        upstream_proxy: UpstreamProxyConfig,
        dedupe: Arc<DedupeCache>,
    ) -> io::Result<Self> {
        if let Some(ref direct) = direct_upstream {
            if !is_loopback_url(&initial_lease.route) || !is_loopback_url(direct) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "direct upstream override requires loopback gateway and upstream URLs",
                ));
            }
        }
        let (tls, ca_cert) = session_tls(dir)?;
        let upstream_builder = upstream_proxy.apply_to_client(
            reqwest::Client::builder()
                .no_proxy()
                .no_gzip()
                .redirect(reqwest::redirect::Policy::none())
                .connect_timeout(HANDSHAKE_TIMEOUT)
                .pool_idle_timeout(Some(UPSTREAM_POOL_IDLE_TIMEOUT))
                .tcp_keepalive(Some(UPSTREAM_TCP_KEEPALIVE))
                .http2_keep_alive_interval(Some(UPSTREAM_HTTP2_KEEP_ALIVE_INTERVAL))
                .http2_keep_alive_timeout(UPSTREAM_HTTP2_KEEP_ALIVE_TIMEOUT)
                .http2_keep_alive_while_idle(false)
                .retry(reqwest::retry::never()),
        );
        let upstream = upstream_builder.build().map_err(io::Error::other)?;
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
        let userinfo_token = uuid::Uuid::new_v4().simple().to_string();
        let userinfo_path = format!("{USERINFO_OVERRIDE_PREFIX}{userinfo_token}");
        let userinfo_url = format!("http://127.0.0.1:{}{userinfo_path}", addr.port());
        let (shutdown, mut stop) = oneshot::channel();
        let router = Arc::new(Router {
            upstream,
            lease_route: Arc::new(RwLock::new(initial_lease)),
            proxy_auth,
            proxy_pass: password,
            userinfo_path,
            userinfo_token,
            tls,
            invalidate_lease,
            reacquire_lease,
            reacquire_lock: Arc::new(TokioMutex::new(())),
            rotation_state: Arc::new(std::sync::Mutex::new(RotationState::default())),
            rotation_done: Arc::new(tokio::sync::Notify::new()),
            direct_upstream,
            upstream_proxy,
            dedupe: Arc::clone(&dedupe),
            error_log_limiter: Arc::new(StderrRateLimiter::new()),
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
            userinfo_url,
            ca_cert,
            dedupe,
            shutdown: Some(shutdown),
            thread: Some(thread),
        })
    }
}

impl Drop for SessionProxy {
    fn drop(&mut self) {
        self.dedupe.purge(PurgeReason::ProxyShutdown);
        if let Some(stop) = self.shutdown.take() {
            let _ = stop.send(());
        }
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}

async fn connect_via_http_proxy(
    proxy_url: &Url,
    target_host: &str,
    target_port: u16,
) -> io::Result<TcpStream> {
    if proxy_url.scheme() != "http" {
        return Err(io::Error::new(
            io::ErrorKind::Unsupported,
            format!(
                "unsupported upstream proxy scheme `{}` for plaintext HTTP CONNECT",
                proxy_url.scheme()
            ),
        ));
    }
    let proxy_host = proxy_url
        .host_str()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "missing proxy host"))?;
    let proxy_port = proxy_url
        .port_or_known_default()
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "missing proxy port"))?;
    let mut stream = TcpStream::connect((proxy_host.trim_matches(['[', ']']), proxy_port)).await?;
    let authority = if target_host.contains(':') && !target_host.starts_with('[') {
        format!("[{target_host}]:{target_port}")
    } else {
        format!("{target_host}:{target_port}")
    };
    let mut req = format!("CONNECT {authority} HTTP/1.1\r\nHost: {authority}\r\n");
    if !proxy_url.username().is_empty() || proxy_url.password().is_some() {
        let user = percent_encoding::percent_decode_str(proxy_url.username()).decode_utf8_lossy();
        let pass = proxy_url
            .password()
            .map(|p| percent_encoding::percent_decode_str(p).decode_utf8_lossy())
            .unwrap_or_default();
        let creds = STANDARD.encode(format!("{user}:{pass}"));
        req.push_str(&format!("Proxy-Authorization: Basic {creds}\r\n"));
    }
    req.push_str("\r\n");
    stream.write_all(req.as_bytes()).await?;
    stream.flush().await?;

    // Read response headers without over-reading any post-header tunnel bytes.
    let mut header_bytes: Vec<u8> = Vec::with_capacity(256);
    let mut byte = [0u8; 1];
    loop {
        if header_bytes.len() >= 8192 {
            return Err(io::Error::other("upstream proxy CONNECT header too large"));
        }
        if stream.read(&mut byte).await? == 0 {
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "upstream proxy closed connection",
            ));
        }
        header_bytes.push(byte[0]);
        if header_bytes.ends_with(b"\r\n\r\n") {
            break;
        }
    }
    let header_text = String::from_utf8_lossy(&header_bytes);
    let status_line = header_text.lines().next().unwrap_or("");
    let status_code = status_line
        .split_whitespace()
        .nth(1)
        .and_then(|s| s.parse::<u16>().ok())
        .unwrap_or(0);
    if status_code != 200 {
        return Err(io::Error::other(format!(
            "upstream proxy CONNECT failed with HTTP {status_code}"
        )));
    }
    Ok(stream)
}

impl Router {
    async fn connect(
        self: Arc<Self>,
        mut req: Request<Incoming>,
    ) -> Result<Response<ProxyBody>, Infallible> {
        if req.method() != Method::CONNECT {
            let response = self.handle_plain_http(req).await;
            return Ok(response);
        }
        let response = self.handle_connect(&mut req).await;
        Ok(response)
    }

    async fn handle_plain_http(self: Arc<Self>, req: Request<Incoming>) -> Response<ProxyBody> {
        let req_path = req.uri().path();
        if !constant_time_eq(req_path.as_bytes(), self.userinfo_path.as_bytes()) {
            if req_path == USERINFO_OVERRIDE_PATH || req_path.starts_with(USERINFO_OVERRIDE_PREFIX)
            {
                return respond(StatusCode::FORBIDDEN);
            }
            return respond(StatusCode::METHOD_NOT_ALLOWED);
        }
        if req.method() != Method::GET {
            return respond(StatusCode::METHOD_NOT_ALLOWED);
        }
        let uri_host_ok = req
            .uri()
            .authority()
            .is_none_or(|auth| is_loopback_host(auth.host()));
        let hdr_host_ok = req.headers().get(HOST).is_none_or(|value| {
            value
                .to_str()
                .ok()
                .and_then(|v| v.parse::<Authority>().ok())
                .is_some_and(|auth| is_loopback_host(auth.host()))
        });
        if !uri_host_ok || !hdr_host_ok {
            return respond(StatusCode::BAD_REQUEST);
        }
        if !has_placeholder_bearer_auth(req.headers()) {
            return respond(StatusCode::FORBIDDEN);
        }
        let suffix = match req.uri().query() {
            Some(q) if !q.is_empty() => format!("{USERINFO_UPSTREAM_PATH}?{q}"),
            _ => USERINFO_UPSTREAM_PATH.to_string(),
        };
        let (parts, body) = req.into_parts();
        self.forward_to_gateway(USERINFO_UPSTREAM_HOST, &suffix, parts, body)
            .await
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
        if TLS_HOSTS.contains(&host.as_str()) {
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
                let mut builder = hyper_auto::Builder::new(TokioExecutor::new());
                builder.http1().timer(TokioTimer::new());
                builder.http2().timer(TokioTimer::new());
                let _ = builder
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
            let connect_host = target.host().trim_matches(['[', ']']);
            let upstream_res = if let Some(corp_proxy) = self.upstream_proxy.proxy_for_host(&host) {
                tokio::time::timeout(
                    HANDSHAKE_TIMEOUT,
                    connect_via_http_proxy(corp_proxy, connect_host, port),
                )
                .await
            } else {
                tokio::time::timeout(HANDSHAKE_TIMEOUT, TcpStream::connect((connect_host, port)))
                    .await
            };
            let mut upstream = match upstream_res {
                Ok(Ok(stream)) => stream,
                Ok(Err(err)) => {
                    let secrets = [self.proxy_pass.as_str(), self.userinfo_token.as_str()];
                    let detail = sanitize_single_line_detail(&err.to_string(), &secrets, 240);
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "tunnel",
                        &Method::CONNECT,
                        &host,
                        "/",
                        UpstreamErrorKind::Connect,
                        &detail,
                        &secrets,
                    );
                }
                Err(_) => {
                    let secrets = [self.proxy_pass.as_str(), self.userinfo_token.as_str()];
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "tunnel",
                        &Method::CONNECT,
                        &host,
                        "/",
                        UpstreamErrorKind::Timeout,
                        "upstream CONNECT handshake timed out",
                        &secrets,
                    );
                }
            };
            let tunnel_host = host.clone();
            let proxy_pass = self.proxy_pass.clone();
            let userinfo_token = self.userinfo_token.clone();
            let limiter = Arc::clone(&self.error_log_limiter);
            tokio::spawn(async move {
                if let Ok(transport) = upgrade.await {
                    let (mut local_io, local_state) = TrackLocalIo::new(TokioIo::new(transport));
                    if let Err(err) =
                        tokio::io::copy_bidirectional(&mut local_io, &mut upstream).await
                    {
                        if local_state.should_suppress_tunnel_error(&err) {
                            return;
                        }
                        let secrets = [proxy_pass.as_str(), userinfo_token.as_str()];
                        let safe_host = safe_host_for_diagnostic(&tunnel_host, &secrets);
                        let detail = sanitize_single_line_detail(&err.to_string(), &secrets, 240);
                        emit_proxy_stderr(
                            &limiter,
                            &format!(
                                "pdd-agy: proxy upstream tunnel stream error for CONNECT {safe_host}: {detail}"
                            ),
                        );
                    }
                }
            });
        }
        respond(StatusCode::OK)
    }

    async fn forward(&self, host: &str, req: Request<Incoming>) -> Response<ProxyBody> {
        let host_matches = if req.version() == Version::HTTP_2 {
            let auth_ok = req
                .uri()
                .authority()
                .is_some_and(|target| authority_matches_host(target, host));
            let hdr_ok = req.headers().get(HOST).is_none_or(|value| {
                value
                    .to_str()
                    .ok()
                    .and_then(|v| v.parse::<Authority>().ok())
                    .is_some_and(|target| authority_matches_host(&target, host))
            });
            auth_ok && hdr_ok
        } else {
            req.uri().authority().is_none()
                && req
                    .headers()
                    .get(HOST)
                    .and_then(|value| value.to_str().ok())
                    .and_then(|value| value.parse::<Authority>().ok())
                    .is_some_and(|target| authority_matches_host(&target, host))
        };
        if !host_matches || !req.uri().path().starts_with('/') {
            return respond(StatusCode::BAD_REQUEST);
        }
        let guard_suffix = req.uri().path_and_query().map_or("/", |p| p.as_str());
        let guard_prefix = format!("https://{host}/__guard");
        let Ok(guard_url) = Url::parse(&format!("{guard_prefix}{guard_suffix}")) else {
            return respond(StatusCode::BAD_REQUEST);
        };
        if !guard_url.as_str().starts_with(&format!("{guard_prefix}/"))
            || guard_url.fragment().is_some()
        {
            return respond(StatusCode::BAD_REQUEST);
        }
        if host == TELEMETRY_HOST {
            return telemetry_stub_response(req.method(), req.uri().query(), req.headers());
        }
        if !has_placeholder_bearer_auth(req.headers()) {
            let (parts, body) = req.into_parts();
            return self.forward_direct_upstream(host, parts, body).await;
        }

        let (parts, body) = req.into_parts();
        let suffix = parts
            .uri
            .path_and_query()
            .map_or("/".to_string(), |p| p.as_str().to_string());
        self.forward_to_gateway(host, &suffix, parts, body).await
    }

    async fn wait_for_pending_rotation(&self) {
        loop {
            if self
                .rotation_state
                .lock()
                .unwrap_or_else(|err| err.into_inner())
                .in_flight
                .is_none()
            {
                return;
            }
            let notified = self.rotation_done.notified();
            tokio::pin!(notified);
            notified.as_mut().enable();
            if self
                .rotation_state
                .lock()
                .unwrap_or_else(|err| err.into_inner())
                .in_flight
                .is_none()
            {
                return;
            }
            notified.await;
        }
    }

    async fn forward_to_gateway(
        &self,
        host: &str,
        suffix: &str,
        parts: RequestParts,
        body: Incoming,
    ) -> Response<ProxyBody> {
        self.wait_for_pending_rotation().await;
        let current = self
            .lease_route
            .read()
            .unwrap_or_else(|err| err.into_inner())
            .clone();
        let start_generation = self.dedupe.generation();
        let Some(url) = build_gateway_url(&current.route, host, suffix) else {
            return respond(StatusCode::BAD_REQUEST);
        };
        let unsafe_req_headers = has_unsafe_request_headers(&parts.headers);
        let mut headers = filtered_headers(&parts.headers);
        headers.remove(HOST);
        headers.remove(AUTHORIZATION);
        headers.remove("cookie");
        apply_gateway_gzip_request_headers(&mut headers);
        let effective_ae = join_header_values(&headers, &ACCEPT_ENCODING);

        let (path, query) = match suffix.split_once('?') {
            Some((p, q)) => (p, Some(q)),
            None => (suffix, None),
        };
        let pre = classify_pre_body(
            true,
            Some(&current.lease_id),
            parts.method.as_str(),
            host,
            path,
            query,
            unsafe_req_headers,
        );

        let max_req_body = match pre {
            PreBodyClassification::Bypass { purge_cache, .. } => {
                if purge_cache {
                    self.dedupe.purge(PurgeReason::MutationRpc);
                }
                let resp = self
                    .forward_gateway_streaming(
                        &current,
                        start_generation,
                        host,
                        suffix,
                        url,
                        parts.method,
                        headers,
                        GatewayRequestBody::Incoming(body),
                        false,
                    )
                    .await;
                if purge_cache {
                    self.dedupe.purge(PurgeReason::MutationRpc);
                }
                return resp;
            }
            PreBodyClassification::CandidateGet { .. } => 0usize,
            PreBodyClassification::CandidatePost { .. } => MAX_POST_REQUEST_BODY_BYTES,
        };

        // Fast bypass via Content-Length hint before reading a single byte.
        if let Some(cl) = parse_content_length(&parts.headers) {
            if cl > max_req_body {
                return self
                    .forward_gateway_streaming(
                        &current,
                        start_generation,
                        host,
                        suffix,
                        url,
                        parts.method,
                        headers,
                        GatewayRequestBody::Incoming(body),
                        false,
                    )
                    .await;
            }
        }

        let req_body = match read_bounded_request_body(body, max_req_body).await {
            BoundedBody::Complete(bytes) => bytes,
            BoundedBody::Exceeded {
                prefix,
                overflow_chunk,
                rest,
            } => {
                // Re-sync route and dedupe generation after async buffering overflow so a
                // rotation during buffering does not dispatch with a superseded lease grant.
                self.wait_for_pending_rotation().await;
                let latest = self
                    .lease_route
                    .read()
                    .unwrap_or_else(|err| err.into_inner())
                    .clone();
                let latest_gen = self.dedupe.generation();
                let Some(latest_url) = build_gateway_url(&latest.route, host, suffix) else {
                    return respond(StatusCode::BAD_REQUEST);
                };
                return self
                    .forward_gateway_streaming(
                        &latest,
                        latest_gen,
                        host,
                        suffix,
                        latest_url,
                        parts.method,
                        headers,
                        GatewayRequestBody::Spilled {
                            prefix,
                            overflow_chunk,
                            rest,
                        },
                        false,
                    )
                    .await;
            }
            BoundedBody::Error => return respond(StatusCode::BAD_REQUEST),
        };

        // Re-sync route and dedupe generation after async body buffering so a rotation that
        // landed while buffering cannot pair an old lease with the new lease's dedupe generation.
        self.wait_for_pending_rotation().await;
        let current = self
            .lease_route
            .read()
            .unwrap_or_else(|err| err.into_inner())
            .clone();
        let start_generation = self.dedupe.generation();
        let Some(url) = build_gateway_url(&current.route, host, suffix) else {
            return respond(StatusCode::BAD_REQUEST);
        };

        let body_sha = if req_body.is_empty() {
            EMPTY_BODY_SHA256.to_string()
        } else {
            sha256_hex(&req_body)
        };
        let decision = classify_dedupe_request(&ClassifyInput {
            is_gateway_route: true,
            lease_id: Some(&current.lease_id),
            method: parts.method.as_str(),
            host,
            path,
            query,
            req_body_sha256: Some(&body_sha),
            req_body_bytes: Some(req_body.len() as i64),
            accept_encoding: effective_ae.as_deref(),
            has_unsafe_request_headers: unsafe_req_headers,
        });
        let (Some(cache_key), Some(ttl_seconds)) = (decision.cache_key, decision.ttl_seconds)
        else {
            return self
                .forward_gateway_streaming(
                    &current,
                    start_generation,
                    host,
                    suffix,
                    url,
                    parts.method,
                    headers,
                    GatewayRequestBody::Buffered(req_body),
                    false,
                )
                .await;
        };

        match self.dedupe.lookup_or_begin(cache_key, ttl_seconds) {
            LiveLookup::CacheHit(cached) => cached_response_to_http(cached),
            LiveLookup::JoinSingleflight(waiter) => {
                if let Some(cached) = waiter.wait(SINGLEFLIGHT_WAIT_TIMEOUT).await {
                    return cached_response_to_http(cached);
                }
                // Waiter released (non-stored completion, purge, leader disconnect, or timeout):
                // if the leader triggered a detached lease rotation, wait for it so this fallback
                // request dials the fresh rotated lease instead of reusing the failed grant.
                self.wait_for_pending_rotation().await;
                let latest = self
                    .lease_route
                    .read()
                    .unwrap_or_else(|err| err.into_inner())
                    .clone();
                let latest_gen = self.dedupe.generation();
                let Some(latest_url) = build_gateway_url(&latest.route, host, suffix) else {
                    return respond(StatusCode::BAD_REQUEST);
                };
                self.forward_gateway_streaming(
                    &latest,
                    latest_gen,
                    host,
                    suffix,
                    latest_url,
                    parts.method,
                    headers,
                    GatewayRequestBody::Buffered(req_body),
                    true,
                )
                .await
            }
            LiveLookup::BypassInFlightFull => {
                self.forward_gateway_streaming(
                    &current,
                    start_generation,
                    host,
                    suffix,
                    url,
                    parts.method,
                    headers,
                    GatewayRequestBody::Buffered(req_body),
                    true,
                )
                .await
            }
            LiveLookup::FetchLeader(leader_guard) => {
                self.forward_gateway_as_leader(
                    &current,
                    host,
                    suffix,
                    url,
                    parts.method,
                    headers,
                    req_body,
                    leader_guard,
                )
                .await
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    async fn forward_gateway_as_leader(
        &self,
        current: &LeaseRoute,
        host: &str,
        suffix: &str,
        url: Url,
        method: Method,
        headers: HeaderMap,
        req_body: Bytes,
        leader_guard: self::dedupe::LeaderGuard<'_>,
    ) -> Response<ProxyBody> {
        let start_gen = leader_guard.generation();
        let secrets = [
            current.grant.as_str(),
            self.proxy_pass.as_str(),
            self.userinfo_token.as_str(),
        ];
        // Allowlisted dedupe leader RPCs are strictly read-only metadata calls with already-buffered
        // bodies, so retrying once on a pre-send stale pooled connection is safe.
        let mut attempt = 0u8;
        let upstream = loop {
            let mut request = self
                .upstream
                .request(method.clone(), url.clone())
                .headers(headers.clone())
                .bearer_auth(&current.grant);
            if !(method == Method::GET && req_body.is_empty()) {
                request = request.body(req_body.clone());
            }
            match request.send().await {
                Ok(resp) => break resp,
                Err(err) => {
                    if attempt == 0 && should_retry_upstream_send(&err, true, true) {
                        attempt += 1;
                        continue;
                    }
                    drop(leader_guard);
                    let (kind, _, _) = classify_upstream_error(&err);
                    let detail = format_redacted_reqwest_error(&err, &secrets);
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "gateway",
                        &method,
                        host,
                        suffix,
                        kind,
                        &detail,
                        &secrets,
                    );
                }
            }
        };
        let status = upstream.status();
        let response_decision = classify_gateway_response(status, upstream.headers());
        let lease_invalid_header =
            response_has_flag_header(upstream.headers(), LEASE_INVALID_HEADER);

        if response_decision.invalidate_lease {
            // Schedule detached invalidation/rotation BEFORE releasing singleflight waiters so
            // `in_flight_rotation` is already registered when waiters wake and check it.
            self.commit_lease_invalidation(current, response_decision);
            leader_guard.finish_without_storing(
                status.as_u16(),
                lease_invalid_header,
                false,
                false,
            );
            return self.stream_gateway_response(
                upstream,
                status,
                response_decision.stream_scan_mode,
                true,
                start_gen,
                current.lease_id.clone(),
                current.grant.clone(),
                &method,
                host,
                suffix,
            );
        }

        if status != StatusCode::OK {
            leader_guard.finish_without_storing(status.as_u16(), false, false, false);
            return self.stream_gateway_response(
                upstream,
                status,
                response_decision.stream_scan_mode,
                false,
                start_gen,
                current.lease_id.clone(),
                current.grant.clone(),
                &method,
                host,
                suffix,
            );
        }

        let upstream_headers = upstream.headers().clone();
        if has_unsafe_response_headers(&upstream_headers) {
            leader_guard.finish(200, false, false, false, upstream_headers, Bytes::new(), 0);
            return self.stream_gateway_response(
                upstream,
                status,
                response_decision.stream_scan_mode,
                false,
                start_gen,
                current.lease_id.clone(),
                current.grant.clone(),
                &method,
                host,
                suffix,
            );
        }

        let sanitized = sanitize_response_headers(&upstream_headers);
        let hdr_bytes = serialized_header_bytes(&sanitized);
        if hdr_bytes > MAX_CACHE_BYTES
            || parse_content_length(&upstream_headers)
                .is_some_and(|cl| cl.saturating_add(hdr_bytes) > MAX_CACHE_BYTES)
        {
            leader_guard.finish_oversized();
            return self.stream_gateway_response(
                upstream,
                status,
                response_decision.stream_scan_mode,
                false,
                start_gen,
                current.lease_id.clone(),
                current.grant.clone(),
                &method,
                host,
                suffix,
            );
        }

        let max_body_bytes = MAX_CACHE_BYTES - hdr_bytes;
        let mut scanner = LowCreditStreamScanner::for_mode(response_decision.stream_scan_mode);
        let mut upstream_stream = upstream.bytes_stream();
        let mut buf: Vec<u8> = Vec::new();

        while let Some(next_chunk) = upstream_stream.next().await {
            let chunk = match next_chunk {
                Ok(bytes) => bytes,
                Err(err) => {
                    drop(leader_guard);
                    let (kind, _, _) = classify_upstream_error(&err);
                    let detail = format_redacted_reqwest_error(&err, &secrets);
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "gateway",
                        &method,
                        host,
                        suffix,
                        kind,
                        &detail,
                        &secrets,
                    );
                }
            };
            if scanner.push_chunk(&chunk) {
                leader_guard.finish_without_storing(200, false, true, false);
                if let Some(invalidate) = self.invalidate_lease.clone() {
                    let failed_lease_id = current.lease_id.clone();
                    drop(tokio::task::spawn_blocking(move || {
                        invalidate(&failed_lease_id)
                    }));
                }
                return self.spill_buffered_and_stream(
                    status,
                    sanitized,
                    Bytes::from(buf),
                    chunk,
                    upstream_stream,
                    scanner,
                    true,
                    start_gen,
                    current.lease_id.clone(),
                    current.grant.clone(),
                    &method,
                    host,
                    suffix,
                );
            }
            if scanner.is_scan_unsafe() {
                leader_guard.finish_without_storing(200, false, false, true);
                return self.spill_buffered_and_stream(
                    status,
                    sanitized,
                    Bytes::from(buf),
                    chunk,
                    upstream_stream,
                    scanner,
                    false,
                    start_gen,
                    current.lease_id.clone(),
                    current.grant.clone(),
                    &method,
                    host,
                    suffix,
                );
            }
            if buf.len().saturating_add(chunk.len()) > max_body_bytes {
                leader_guard.finish_oversized();
                return self.spill_buffered_and_stream(
                    status,
                    sanitized,
                    Bytes::from(buf),
                    chunk,
                    upstream_stream,
                    scanner,
                    false,
                    start_gen,
                    current.lease_id.clone(),
                    current.grant.clone(),
                    &method,
                    host,
                    suffix,
                );
            }
            buf.extend_from_slice(&chunk);
        }

        // Complete buffered response within <= 2 MiB budget.
        let eof_low_credit = scanner.finish();
        let body_bytes = Bytes::from(buf);
        let mut replay_headers = sanitized;
        replay_headers.remove(CONTENT_LENGTH);
        if let Ok(cl) = hyper::header::HeaderValue::from_str(&body_bytes.len().to_string()) {
            replay_headers.insert(CONTENT_LENGTH, cl);
        }

        if eof_low_credit {
            leader_guard.finish_without_storing(200, false, true, false);
            if let Some(invalidate) = self.invalidate_lease.clone() {
                let failed_lease_id = current.lease_id.clone();
                drop(tokio::task::spawn_blocking(move || {
                    invalidate(&failed_lease_id)
                }));
            }
        } else if scanner.is_scan_unsafe() {
            leader_guard.finish_without_storing(200, false, false, true);
        } else {
            let total_response_bytes = body_bytes.len().saturating_add(hdr_bytes);
            leader_guard.finish(
                200,
                false,
                false,
                false,
                upstream_headers,
                body_bytes.clone(),
                total_response_bytes,
            );
        }

        let mut response = Response::new(
            Full::new(body_bytes)
                .map_err(|never| match never {})
                .boxed_unsync(),
        );
        *response.status_mut() = status;
        *response.headers_mut() = replay_headers;
        response
    }

    #[allow(clippy::too_many_arguments)]
    async fn forward_gateway_streaming(
        &self,
        current: &LeaseRoute,
        start_generation: u64,
        host: &str,
        suffix: &str,
        url: Url,
        method: Method,
        headers: HeaderMap,
        body: GatewayRequestBody,
        allow_read_only_retry: bool,
    ) -> Response<ProxyBody> {
        let secrets = [
            current.grant.as_str(),
            self.proxy_pass.as_str(),
            self.userinfo_token.as_str(),
        ];
        let replayable_body: Option<Option<Bytes>> = match body {
            GatewayRequestBody::Incoming(incoming) if incoming.is_end_stream() => Some(None),
            GatewayRequestBody::Buffered(bytes) => Some(Some(bytes)),
            streaming_body => {
                // Streaming request body: single attempt only (never double-send after body starts streaming).
                let needs_known_len = matches!(method, Method::GET | Method::HEAD)
                    && !headers.contains_key(CONTENT_LENGTH);
                let (req_body, buffered_unknown_len) = match streaming_body {
                    GatewayRequestBody::Incoming(incoming) if needs_known_len => {
                        match buffer_unknown_len_body(incoming, MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES)
                            .await
                        {
                            Ok(bytes) => (reqwest::Body::from(bytes), true),
                            Err(status) => return respond(status),
                        }
                    }
                    GatewayRequestBody::Incoming(incoming) => (
                        reqwest::Body::wrap_stream(BodyDataStream::new(incoming)),
                        false,
                    ),
                    GatewayRequestBody::Spilled {
                        prefix,
                        overflow_chunk,
                        rest,
                    } if needs_known_len => {
                        if prefix.len().saturating_add(overflow_chunk.len())
                            > MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES
                        {
                            return respond(StatusCode::PAYLOAD_TOO_LARGE);
                        }
                        let mut initial =
                            Vec::with_capacity(prefix.len().saturating_add(overflow_chunk.len()));
                        initial.extend_from_slice(&prefix);
                        initial.extend_from_slice(&overflow_chunk);
                        match buffer_unknown_len_body_with_prefix(
                            initial,
                            rest,
                            MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES,
                        )
                        .await
                        {
                            Ok(bytes) => (reqwest::Body::from(bytes), true),
                            Err(status) => return respond(status),
                        }
                    }
                    GatewayRequestBody::Spilled {
                        prefix,
                        overflow_chunk,
                        rest,
                    } => {
                        let head = futures_util::stream::iter([
                            Ok::<Bytes, hyper::Error>(prefix),
                            Ok::<Bytes, hyper::Error>(overflow_chunk),
                        ]);
                        let combined = head.chain(BodyDataStream::new(rest));
                        (reqwest::Body::wrap_stream(combined), false)
                    }
                    GatewayRequestBody::Buffered(_) => unreachable!(),
                };
                let (active_route, active_gen, active_url) = if buffered_unknown_len {
                    // Re-sync route and generation after async unknown-length GET/HEAD buffering
                    // so a rotation during buffering does not dispatch with a superseded grant.
                    self.wait_for_pending_rotation().await;
                    let latest = self
                        .lease_route
                        .read()
                        .unwrap_or_else(|err| err.into_inner())
                        .clone();
                    let latest_gen = self.dedupe.generation();
                    let Some(latest_url) = build_gateway_url(&latest.route, host, suffix) else {
                        return respond(StatusCode::BAD_REQUEST);
                    };
                    (latest, latest_gen, latest_url)
                } else {
                    (current.clone(), start_generation, url)
                };
                let active_secrets = [
                    active_route.grant.as_str(),
                    self.proxy_pass.as_str(),
                    self.userinfo_token.as_str(),
                ];
                let request = self
                    .upstream
                    .request(method.clone(), active_url)
                    .headers(headers)
                    .bearer_auth(&active_route.grant)
                    .body(req_body);
                let upstream = match request.send().await {
                    Ok(resp) => resp,
                    Err(err) => {
                        let (kind, _, _) = classify_upstream_error(&err);
                        let detail = format_redacted_reqwest_error(&err, &active_secrets);
                        return bad_gateway_diagnostic_response(
                            &self.error_log_limiter,
                            "gateway",
                            &method,
                            host,
                            suffix,
                            kind,
                            &detail,
                            &active_secrets,
                        );
                    }
                };
                return self.finish_gateway_streaming_response(
                    &active_route,
                    active_gen,
                    &method,
                    host,
                    suffix,
                    upstream,
                );
            }
        };

        let buffered_bytes = replayable_body.flatten();
        let idempotent = allow_read_only_retry || is_idempotent_method(&method);
        let mut attempt = 0u8;
        let upstream = loop {
            let mut request = self
                .upstream
                .request(method.clone(), url.clone())
                .headers(headers.clone())
                .bearer_auth(&current.grant);
            if let Some(ref bytes) = buffered_bytes {
                if !(method == Method::GET && bytes.is_empty()) {
                    request = request.body(bytes.clone());
                }
            }
            match request.send().await {
                Ok(resp) => break resp,
                Err(err) => {
                    if attempt == 0 && should_retry_upstream_send(&err, true, idempotent) {
                        attempt += 1;
                        continue;
                    }
                    let (kind, _, _) = classify_upstream_error(&err);
                    let detail = format_redacted_reqwest_error(&err, &secrets);
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "gateway",
                        &method,
                        host,
                        suffix,
                        kind,
                        &detail,
                        &secrets,
                    );
                }
            }
        };
        self.finish_gateway_streaming_response(
            current,
            start_generation,
            &method,
            host,
            suffix,
            upstream,
        )
    }

    fn finish_gateway_streaming_response(
        &self,
        current: &LeaseRoute,
        start_generation: u64,
        method: &Method,
        host: &str,
        suffix: &str,
        upstream: reqwest::Response,
    ) -> Response<ProxyBody> {
        let status = upstream.status();
        let response_decision = classify_gateway_response(status, upstream.headers());
        let lease_invalid_header =
            response_has_flag_header(upstream.headers(), LEASE_INVALID_HEADER);
        let already_invalidated = if response_decision.invalidate_lease {
            self.dedupe.purge_if_generation(
                start_generation,
                if lease_invalid_header {
                    PurgeReason::LeaseInvalidHeader
                } else {
                    PurgeReason::LeaseInvalidated
                },
            );
            self.commit_lease_invalidation(current, response_decision);
            true
        } else {
            false
        };
        self.stream_gateway_response(
            upstream,
            status,
            response_decision.stream_scan_mode,
            already_invalidated,
            start_generation,
            current.lease_id.clone(),
            current.grant.clone(),
            method,
            host,
            suffix,
        )
    }

    fn commit_lease_invalidation(
        &self,
        current: &LeaseRoute,
        response_decision: self::stream::GatewayResponseDecision,
    ) {
        // Truly detach invalidation + reacquisition off the response path so the
        // already-received 401/429/403 response is delivered immediately, while
        // `in_flight_rotation` coalesces concurrent rotations and coordinates
        // subsequent gateway requests and released singleflight waiters cleanly.
        let invalidate = self.invalidate_lease.clone();
        let reacquire = response_decision
            .reacquire_lease
            .then(|| self.reacquire_lease.clone())
            .flatten();
        if invalidate.is_none() && reacquire.is_none() {
            return;
        }
        {
            let cur = self
                .lease_route
                .read()
                .unwrap_or_else(|err| err.into_inner());
            if cur.lease_id != current.lease_id
                || cur.grant != current.grant
                || cur.route != current.route
            {
                return;
            }
        }
        let mut reacquire = reacquire;
        let rotation_guard = if reacquire.is_some() {
            let mut guard = self
                .rotation_state
                .lock()
                .unwrap_or_else(|err| err.into_inner());
            if guard.in_flight.is_some() {
                // Coalesce concurrent rotation triggers into the already-running rotation
                // so failed reacquisitions never queue N sequential Cloud timeouts.
                return;
            }
            let recently_failed = guard.last_failed.as_ref().is_some_and(|(id, at)| {
                id == &current.lease_id
                    && Instant::now().saturating_duration_since(*at) < FAILED_ROTATION_COOLDOWN
            });
            if recently_failed {
                // Suppress immediate redundant reacquisition storms for the same unchanged
                // failed lease (e.g., released singleflight waiters from the same burst).
                reacquire = None;
                if invalidate.is_none() {
                    return;
                }
                None
            } else {
                guard.in_flight = Some(current.lease_id.clone());
                Some(RotationGuard {
                    state: Arc::clone(&self.rotation_state),
                    done: Arc::clone(&self.rotation_done),
                    failed_lease_id: current.lease_id.clone(),
                    rotated: false,
                })
            }
        } else {
            None
        };
        let lock = Arc::clone(&self.reacquire_lock);
        let lease_route = Arc::clone(&self.lease_route);
        let dedupe = Arc::clone(&self.dedupe);
        let require_loopback_route = self.direct_upstream.is_some();
        let failed = current.clone();
        drop(tokio::spawn(async move {
            let mut rotation_guard = rotation_guard;
            if let Some(invalidate) = invalidate {
                let failed_lease_id = failed.lease_id.clone();
                let _ = tokio::task::spawn_blocking(move || invalidate(&failed_lease_id)).await;
            }
            if let Some(reacquire) = reacquire {
                let _guard = lock.lock().await;
                {
                    let cur = lease_route.read().unwrap_or_else(|err| err.into_inner());
                    if cur.lease_id != failed.lease_id
                        || cur.grant != failed.grant
                        || cur.route != failed.route
                    {
                        if let Some(g) = rotation_guard.as_mut() {
                            g.rotated = true;
                        }
                        return;
                    }
                }
                let failed_id = failed.lease_id.clone();
                if let Ok(Some(fresh)) =
                    tokio::task::spawn_blocking(move || reacquire(&failed_id)).await
                {
                    if require_loopback_route && !is_loopback_url(&fresh.route) {
                        return;
                    }
                    let mut write = lease_route.write().unwrap_or_else(|err| err.into_inner());
                    *write = fresh;
                    drop(write);
                    dedupe.purge(PurgeReason::LeaseRotated);
                    if let Some(g) = rotation_guard.as_mut() {
                        g.rotated = true;
                    }
                }
            }
        }));
    }

    #[allow(clippy::too_many_arguments)]
    fn stream_gateway_response(
        &self,
        upstream: reqwest::Response,
        status: StatusCode,
        scan_mode: self::stream::StreamScanMode,
        initial_invalidated: bool,
        start_generation: u64,
        lease_id: String,
        grant: String,
        method: &Method,
        host: &str,
        suffix: &str,
    ) -> Response<ProxyBody> {
        let mut headers = filtered_headers(upstream.headers());
        for name in ["authorization", "set-cookie", "alt-svc", "www-authenticate"] {
            headers.remove(name);
        }
        let already_invalidated = Arc::new(AtomicBool::new(initial_invalidated));
        let stream_invalidator = self.invalidate_lease.clone();
        let dedupe = Arc::clone(&self.dedupe);
        let mut scanner = LowCreditStreamScanner::for_mode(scan_mode);
        let proxy_pass = self.proxy_pass.clone();
        let userinfo_token = self.userinfo_token.clone();
        let initial_secrets = [grant.as_str(), proxy_pass.as_str(), userinfo_token.as_str()];
        let safe_host = safe_host_for_diagnostic(host, &initial_secrets);
        let safe_path = safe_path_for_diagnostic(suffix, &initial_secrets);
        let method = method.clone();
        let limiter = Arc::clone(&self.error_log_limiter);
        let body_stream = upstream.bytes_stream().map(move |chunk| {
            match &chunk {
                Ok(bytes) => {
                    if !already_invalidated.load(Ordering::Relaxed)
                        && scanner.push_chunk(bytes)
                        && !already_invalidated.swap(true, Ordering::SeqCst)
                    {
                        dedupe.purge_if_generation(start_generation, PurgeReason::LeaseInvalidated);
                        if let Some(invalidate) = stream_invalidator.as_ref() {
                            let invalidate = Arc::clone(invalidate);
                            let failed_lease_id = lease_id.clone();
                            drop(tokio::task::spawn_blocking(move || {
                                invalidate(&failed_lease_id)
                            }));
                        }
                    }
                }
                Err(err) => {
                    let (kind, _, _) = classify_upstream_error(err);
                    let secrets = [grant.as_str(), proxy_pass.as_str(), userinfo_token.as_str()];
                    let detail = format_redacted_reqwest_error(err, &secrets);
                    emit_proxy_stderr(
                        &limiter,
                        &format_upstream_stream_error_log_line(
                            "gateway", &method, &safe_host, &safe_path, kind, &detail, &secrets,
                        ),
                    );
                }
            }
            chunk.map(Frame::data)
        });
        let mut response = Response::new(StreamBody::new(body_stream).boxed_unsync());
        *response.status_mut() = status;
        *response.headers_mut() = headers;
        response
    }

    #[allow(clippy::too_many_arguments)]
    fn spill_buffered_and_stream<S>(
        &self,
        status: StatusCode,
        headers: HeaderMap,
        prefix: Bytes,
        current_chunk: Bytes,
        rest: S,
        mut scanner: LowCreditStreamScanner,
        initial_invalidated: bool,
        start_generation: u64,
        lease_id: String,
        grant: String,
        method: &Method,
        host: &str,
        suffix: &str,
    ) -> Response<ProxyBody>
    where
        S: futures_util::Stream<Item = Result<Bytes, reqwest::Error>> + Send + 'static,
    {
        let already_invalidated = Arc::new(AtomicBool::new(initial_invalidated));
        let stream_invalidator = self.invalidate_lease.clone();
        let dedupe = Arc::clone(&self.dedupe);
        let proxy_pass = self.proxy_pass.clone();
        let userinfo_token = self.userinfo_token.clone();
        let initial_secrets = [grant.as_str(), proxy_pass.as_str(), userinfo_token.as_str()];
        let safe_host = safe_host_for_diagnostic(host, &initial_secrets);
        let safe_path = safe_path_for_diagnostic(suffix, &initial_secrets);
        let method = method.clone();
        let limiter = Arc::clone(&self.error_log_limiter);
        let tail = rest.map(move |chunk| {
            match &chunk {
                Ok(bytes) => {
                    if !already_invalidated.load(Ordering::Relaxed)
                        && scanner.push_chunk(bytes)
                        && !already_invalidated.swap(true, Ordering::SeqCst)
                    {
                        dedupe.purge_if_generation(start_generation, PurgeReason::LeaseInvalidated);
                        if let Some(invalidate) = stream_invalidator.as_ref() {
                            let invalidate = Arc::clone(invalidate);
                            let failed_lease_id = lease_id.clone();
                            drop(tokio::task::spawn_blocking(move || {
                                invalidate(&failed_lease_id)
                            }));
                        }
                    }
                }
                Err(err) => {
                    let (kind, _, _) = classify_upstream_error(err);
                    let secrets = [grant.as_str(), proxy_pass.as_str(), userinfo_token.as_str()];
                    let detail = format_redacted_reqwest_error(err, &secrets);
                    emit_proxy_stderr(
                        &limiter,
                        &format_upstream_stream_error_log_line(
                            "gateway", &method, &safe_host, &safe_path, kind, &detail, &secrets,
                        ),
                    );
                }
            }
            chunk.map(Frame::data)
        });
        let mut initial_frames: Vec<Result<Frame<Bytes>, reqwest::Error>> = Vec::with_capacity(2);
        if !prefix.is_empty() {
            initial_frames.push(Ok(Frame::data(prefix)));
        }
        if !current_chunk.is_empty() {
            initial_frames.push(Ok(Frame::data(current_chunk)));
        }
        let combined = futures_util::stream::iter(initial_frames).chain(tail);
        let mut response = Response::new(StreamBody::new(combined).boxed_unsync());
        *response.status_mut() = status;
        *response.headers_mut() = headers;
        response
    }

    async fn forward_direct_upstream(
        &self,
        host: &str,
        parts: RequestParts,
        body: Incoming,
    ) -> Response<ProxyBody> {
        if !GATEWAY_HOSTS.contains(&host) {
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
        let secrets = [self.proxy_pass.as_str(), self.userinfo_token.as_str()];
        let method = parts.method;
        let upstream = if body.is_end_stream() {
            let idempotent = is_idempotent_method(&method);
            let mut attempt = 0u8;
            loop {
                let request = self
                    .upstream
                    .request(method.clone(), url.clone())
                    .headers(headers.clone());
                match request.send().await {
                    Ok(resp) => break resp,
                    Err(err) => {
                        if attempt == 0 && should_retry_upstream_send(&err, true, idempotent) {
                            attempt += 1;
                            continue;
                        }
                        let (kind, _, _) = classify_upstream_error(&err);
                        let detail = format_redacted_reqwest_error(&err, &secrets);
                        return bad_gateway_diagnostic_response(
                            &self.error_log_limiter,
                            "direct",
                            &method,
                            host,
                            suffix,
                            kind,
                            &detail,
                            &secrets,
                        );
                    }
                }
            }
        } else {
            let req_body = if matches!(method, Method::GET | Method::HEAD)
                && !headers.contains_key(CONTENT_LENGTH)
            {
                match buffer_unknown_len_body(body, MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES).await {
                    Ok(bytes) => reqwest::Body::from(bytes),
                    Err(status) => return respond(status),
                }
            } else {
                reqwest::Body::wrap_stream(BodyDataStream::new(body))
            };
            let request = self
                .upstream
                .request(method.clone(), url)
                .headers(headers)
                .body(req_body);
            match request.send().await {
                Ok(resp) => resp,
                Err(err) => {
                    let (kind, _, _) = classify_upstream_error(&err);
                    let detail = format_redacted_reqwest_error(&err, &secrets);
                    return bad_gateway_diagnostic_response(
                        &self.error_log_limiter,
                        "direct",
                        &method,
                        host,
                        suffix,
                        kind,
                        &detail,
                        &secrets,
                    );
                }
            }
        };
        let status = upstream.status();
        let mut headers = filtered_headers(upstream.headers());
        headers.remove("alt-svc");
        let proxy_pass = self.proxy_pass.clone();
        let userinfo_token = self.userinfo_token.clone();
        let safe_host = safe_host_for_diagnostic(host, &secrets);
        let safe_path = safe_path_for_diagnostic(suffix, &secrets);
        let limiter = Arc::clone(&self.error_log_limiter);
        let body_stream = upstream.bytes_stream().map(move |chunk| {
            if let Err(err) = &chunk {
                let (kind, _, _) = classify_upstream_error(err);
                let secrets = [proxy_pass.as_str(), userinfo_token.as_str()];
                let detail = format_redacted_reqwest_error(err, &secrets);
                emit_proxy_stderr(
                    &limiter,
                    &format_upstream_stream_error_log_line(
                        "direct", &method, &safe_host, &safe_path, kind, &detail, &secrets,
                    ),
                );
            }
            chunk.map(Frame::data)
        });
        let mut response = Response::new(StreamBody::new(body_stream).boxed_unsync());
        *response.status_mut() = status;
        *response.headers_mut() = headers;
        response
    }
}

#[cfg(test)]
mod tests;
