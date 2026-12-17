// Prompt: prompts/cli/pdd-agy.prompt.md

use base64::{engine::general_purpose::STANDARD, Engine};
use bytes::Bytes;
use futures_util::StreamExt;
use http_body_util::{combinators::UnsyncBoxBody, BodyDataStream, BodyExt, Full, StreamBody};
use hyper::body::{Body, Frame, Incoming};
use hyper::header::{AUTHORIZATION, CONNECTION, HOST, PROXY_AUTHORIZATION};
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
use serde_json::Value;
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
const MAX_SCAN_LINE_BYTES: usize = 64 * 1024;

type ProxyBody = UnsyncBoxBody<Bytes, reqwest::Error>;
pub(super) type LeaseInvalidator = Arc<dyn Fn() + Send + Sync>;

#[derive(Clone, Debug)]
pub(super) struct LeaseRoute {
    pub route: Url,
    pub grant: String,
}

pub(super) type LeaseReacquirer = Arc<dyn Fn() -> Option<LeaseRoute> + Send + Sync>;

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

struct Router {
    upstream: reqwest::Client,
    lease_route: Arc<RwLock<LeaseRoute>>,
    proxy_auth: String,
    userinfo_path: String,
    tls: TlsAcceptor,
    invalidate_lease: Option<LeaseInvalidator>,
    reacquire_lease: Option<LeaseReacquirer>,
    reacquire_lock: Arc<TokioMutex<()>>,
    direct_upstream: Option<Url>,
    upstream_proxy: UpstreamProxyConfig,
}

pub(super) struct SessionProxy {
    url: String,
    userinfo_url: String,
    ca_cert: PathBuf,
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

    pub(super) fn start(
        dir: &Path,
        route: Url,
        grant: String,
        invalidate_lease: Option<LeaseInvalidator>,
        reacquire_lease: Option<LeaseReacquirer>,
        direct_upstream: Option<Url>,
        upstream_proxy: UpstreamProxyConfig,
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
        let upstream_builder = upstream_proxy.apply_to_client(
            reqwest::Client::builder()
                .no_proxy()
                .redirect(reqwest::redirect::Policy::none())
                .connect_timeout(HANDSHAKE_TIMEOUT),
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
            lease_route: Arc::new(RwLock::new(LeaseRoute { route, grant })),
            proxy_auth,
            userinfo_path,
            tls,
            invalidate_lease,
            reacquire_lease,
            reacquire_lock: Arc::new(TokioMutex::new(())),
            direct_upstream,
            upstream_proxy,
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
            let Ok(Ok(mut upstream)) = upstream_res else {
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
            return respond(StatusCode::NO_CONTENT);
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

    async fn forward_to_gateway(
        &self,
        host: &str,
        suffix: &str,
        parts: RequestParts,
        body: Incoming,
    ) -> Response<ProxyBody> {
        let current = self
            .lease_route
            .read()
            .unwrap_or_else(|err| err.into_inner())
            .clone();
        let prefix = format!("{}/{host}", current.route.as_str().trim_end_matches('/'));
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
            .bearer_auth(&current.grant);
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
        let lease_invalid_header = response_has_lease_invalid_header(upstream.headers());
        let should_invalidate = should_invalidate_lease_for_response(status, lease_invalid_header);
        let already_invalidated = Arc::new(AtomicBool::new(false));
        if should_invalidate {
            if let Some(invalidate) = self.invalidate_lease.clone() {
                already_invalidated.store(true, Ordering::SeqCst);
                // Commit the local invalidation before the child can act on the response.
                let _ = tokio::task::spawn_blocking(move || invalidate()).await;
            }
            if lease_invalid_header {
                self.try_reacquire_lease(&current).await;
            }
        }
        let mut headers = filtered_headers(upstream.headers());
        for name in ["authorization", "set-cookie", "alt-svc", "www-authenticate"] {
            headers.remove(name);
        }
        let stream_invalidator = self.invalidate_lease.clone();
        let mut scanner = LowCreditStreamScanner::default();
        let body_stream = upstream.bytes_stream().map(move |chunk| {
            if let Ok(bytes) = &chunk {
                if let Some(invalidate) = stream_invalidator.as_ref() {
                    if !already_invalidated.load(Ordering::Relaxed)
                        && scanner.push_chunk(bytes)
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

    async fn try_reacquire_lease(&self, failed: &LeaseRoute) {
        let Some(reacquire) = self.reacquire_lease.clone() else {
            return;
        };
        let _guard = self.reacquire_lock.lock().await;
        {
            let cur = self
                .lease_route
                .read()
                .unwrap_or_else(|err| err.into_inner());
            if cur.grant != failed.grant || cur.route != failed.route {
                // Another concurrent request already swapped in a fresh lease.
                return;
            }
        }
        if let Ok(Some(fresh)) = tokio::task::spawn_blocking(move || reacquire()).await {
            let mut write = self
                .lease_route
                .write()
                .unwrap_or_else(|err| err.into_inner());
            *write = fresh;
        }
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
        let request = self.upstream.request(parts.method, url).headers(headers);
        let request = if body.is_end_stream() {
            request
        } else {
            request.body(reqwest::Body::wrap_stream(BodyDataStream::new(body)))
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

fn authority_matches_host(target: &Authority, host: &str) -> bool {
    target
        .host()
        .trim_end_matches('.')
        .eq_ignore_ascii_case(host)
        && target.port_u16().unwrap_or(443) == 443
}

fn response_has_lease_invalid_header(headers: &HeaderMap) -> bool {
    headers
        .get("x-pdd-lease-invalid")
        .and_then(|v| v.to_str().ok())
        .is_some_and(|v| v.trim() == "1")
}

fn should_invalidate_lease_for_response(status: StatusCode, lease_invalid_header: bool) -> bool {
    match status {
        StatusCode::TOO_MANY_REQUESTS | StatusCode::UNAUTHORIZED => true,
        StatusCode::FORBIDDEN => lease_invalid_header,
        _ => false,
    }
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn is_loopback_host(host: &str) -> bool {
    matches!(
        host.trim_matches(['[', ']']).to_ascii_lowercase().as_str(),
        "localhost" | "127.0.0.1" | "::1"
    )
}

fn is_loopback_url(url: &Url) -> bool {
    url.host_str().is_some_and(is_loopback_host)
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

fn host_matches_no_proxy(host: &str, no_proxy: &str) -> bool {
    no_proxy
        .split(',')
        .map(str::trim)
        .filter(|e| !e.is_empty())
        .any(|entry| host_matches_no_proxy_entry(host, entry))
}

fn sanitize_and_ensure_loopback_no_proxy(raw: Option<&str>) -> String {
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

const STRUCTURED_LOW_CREDIT_MARKERS: [&str; 5] = [
    "your ai credits balance is too low to continue",
    "ai credits balance is too low",
    "resource_exhausted",
    "insufficient_quota",
    "quota_exhausted",
];

fn text_matches_low_credit_marker(raw: &str) -> bool {
    let lower = raw.to_ascii_lowercase();
    STRUCTURED_LOW_CREDIT_MARKERS
        .iter()
        .any(|marker| lower.contains(marker))
}

fn error_field_reports_low_credit(err: &Value) -> bool {
    match err {
        Value::String(s) => text_matches_low_credit_marker(s),
        Value::Object(obj) => {
            for key in ["status", "code", "message", "reason", "error", "type"] {
                if let Some(val) = obj.get(key) {
                    match val {
                        Value::String(s) if text_matches_low_credit_marker(s) => return true,
                        Value::Object(_) if error_field_reports_low_credit(val) => return true,
                        _ => {}
                    }
                }
            }
            if let Some(details) = obj.get("details").and_then(Value::as_array) {
                for detail in details {
                    if error_field_reports_low_credit(detail) {
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

/// Returns true ONLY when `val` is a structured JSON error payload (never assistant
/// chat prose under `candidates`/`content`/`parts`/`text`) whose `error` member
/// signals low credits or quota exhaustion.
fn json_value_reports_low_credit_error(val: &Value) -> bool {
    match val {
        Value::Array(items) => items.iter().any(json_value_reports_low_credit_error),
        Value::Object(obj) => {
            if let Some(err) = obj.get("error") {
                if error_field_reports_low_credit(err) {
                    return true;
                }
            }
            if let Some(resp) = obj.get("response").and_then(Value::as_object) {
                if let Some(err) = resp.get("error") {
                    if error_field_reports_low_credit(err) {
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

fn json_line_reports_low_credit(line: &str) -> bool {
    let trimmed = line.trim();
    let payload = trimmed
        .strip_prefix("data:")
        .map(str::trim)
        .unwrap_or(trimmed);
    if !(payload.starts_with('{') || payload.starts_with('[')) {
        return false;
    }
    serde_json::from_str::<Value>(payload)
        .ok()
        .is_some_and(|val| json_value_reports_low_credit_error(&val))
}

#[derive(Default)]
struct LowCreditStreamScanner {
    line_buf: Vec<u8>,
    overflowed: bool,
}

impl LowCreditStreamScanner {
    fn push_chunk(&mut self, chunk: &[u8]) -> bool {
        for &byte in chunk {
            if byte == b'\n' {
                let matched = !self.overflowed
                    && std::str::from_utf8(&self.line_buf)
                        .ok()
                        .is_some_and(json_line_reports_low_credit);
                self.line_buf.clear();
                self.overflowed = false;
                if matched {
                    return true;
                }
            } else if !self.overflowed {
                if self.line_buf.len() < MAX_SCAN_LINE_BYTES {
                    self.line_buf.push(byte);
                } else {
                    self.overflowed = true;
                    self.line_buf.clear();
                }
            }
        }
        // Also inspect complete non-newline-terminated JSON error bodies (e.g. unary JSON errors).
        if !self.overflowed
            && !self.line_buf.is_empty()
            && std::str::from_utf8(&self.line_buf)
                .ok()
                .is_some_and(json_line_reports_low_credit)
        {
            self.line_buf.clear();
            return true;
        }
        false
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn structured_low_credit_scanner_ignores_http_200_assistant_prose_and_matches_json_errors() {
        // Assistant chat prose mentioning RESOURCE_EXHAUSTED / insufficient_quota must NEVER invalidate.
        let mut scanner = LowCreditStreamScanner::default();
        let prose = br#"data: {"candidates":[{"content":{"parts":[{"text":"If you see RESOURCE_EXHAUSTED or insufficient_quota or Your AI credits balance is too low to continue, check quota."}]}}]}

"#;
        assert!(!scanner.push_chunk(prose));

        // Plain non-JSON text must NEVER invalidate.
        let mut plain = LowCreditStreamScanner::default();
        assert!(!plain.push_chunk(b"RESOURCE_EXHAUSTED\n"));

        // Structured string error in SSE must invalidate.
        let mut sse_str = LowCreditStreamScanner::default();
        assert!(sse_str.push_chunk(
            b"data: {\"error\":\"Your AI credits balance is too low to continue\"}\n\n"
        ));

        // Structured object error split across chunks must invalidate.
        let mut split = LowCreditStreamScanner::default();
        assert!(!split.push_chunk(b"{\"error\":{\"code\":429,\"status\":\"RESOURCE_"));
        assert!(split.push_chunk(b"EXHAUSTED\",\"message\":\"quota\"}}"));
    }

    #[test]
    fn lease_invalidation_only_triggers_on_403_when_header_is_present() {
        assert!(should_invalidate_lease_for_response(
            StatusCode::TOO_MANY_REQUESTS,
            false
        ));
        assert!(should_invalidate_lease_for_response(
            StatusCode::UNAUTHORIZED,
            false
        ));
        assert!(!should_invalidate_lease_for_response(
            StatusCode::FORBIDDEN,
            false
        ));
        assert!(should_invalidate_lease_for_response(
            StatusCode::FORBIDDEN,
            true
        ));
    }

    #[test]
    fn no_proxy_always_includes_loopback_and_strips_managed_hosts() {
        assert_eq!(
            sanitize_and_ensure_loopback_no_proxy(None),
            "localhost,127.0.0.1,::1"
        );
        assert_eq!(
            sanitize_and_ensure_loopback_no_proxy(Some(
                "*, .googleapis.com, aicode.googleapis.com, storage.googleapis.com, .corp.internal"
            )),
            "localhost,127.0.0.1,::1,storage.googleapis.com,.corp.internal"
        );
        // oauth2.googleapis.com is no longer MITM-intercepted, so it is not stripped.
        assert_eq!(
            sanitize_and_ensure_loopback_no_proxy(Some("localhost,oauth2.googleapis.com")),
            "127.0.0.1,::1,localhost,oauth2.googleapis.com"
        );
        // www.googleapis.com is no longer MITM-intercepted (userinfo uses USER_INFO_OVERRIDE_URL).
        assert!(!TLS_HOSTS.contains(&"www.googleapis.com"));
        assert!(!GATEWAY_HOSTS.contains(&"www.googleapis.com"));
        assert_eq!(
            sanitize_and_ensure_loopback_no_proxy(Some("localhost,www.googleapis.com")),
            "127.0.0.1,::1,localhost,www.googleapis.com"
        );
    }

    #[test]
    fn connect_via_http_proxy_rejects_https_scheme_without_dialing() {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .unwrap();
        let proxy_url = Url::parse("https://corp-proxy.example.invalid:8443").unwrap();
        let err = rt
            .block_on(connect_via_http_proxy(
                &proxy_url,
                "external.example.invalid",
                443,
            ))
            .expect_err("https:// upstream proxy must fail closed for plaintext CONNECT");
        assert_eq!(err.kind(), io::ErrorKind::Unsupported);
    }

    #[test]
    fn userinfo_override_uses_unique_per_session_token_and_rejects_missing_or_wrong_token() {
        assert!(constant_time_eq(b"abc123", b"abc123"));
        assert!(!constant_time_eq(b"abc123", b"abc124"));
        assert!(!constant_time_eq(b"abc123", b"abc12"));

        let dir1 = tempfile::tempdir().unwrap();
        let dir2 = tempfile::tempdir().unwrap();
        let route = Url::parse("http://127.0.0.1:9/v1/agy-gateway/lse_test").unwrap();
        let proxy1 = SessionProxy::start(
            dir1.path(),
            route.clone(),
            "grant_test".into(),
            None,
            None,
            None,
            UpstreamProxyConfig::default(),
        )
        .unwrap();
        let proxy2 = SessionProxy::start(
            dir2.path(),
            route,
            "grant_test".into(),
            None,
            None,
            None,
            UpstreamProxyConfig::default(),
        )
        .unwrap();

        let parsed1 = Url::parse(&proxy1.userinfo_url).unwrap();
        let parsed2 = Url::parse(&proxy2.userinfo_url).unwrap();
        let token1 = parsed1
            .path()
            .strip_prefix(USERINFO_OVERRIDE_PREFIX)
            .expect("userinfo_url must include per-session random path token");
        let token2 = parsed2
            .path()
            .strip_prefix(USERINFO_OVERRIDE_PREFIX)
            .expect("userinfo_url must include per-session random path token");
        assert_eq!(token1.len(), 32);
        assert!(token1.bytes().all(|b| b.is_ascii_hexdigit()));
        assert_ne!(
            token1, token2,
            "each session must get a distinct path token"
        );

        let origin = format!("http://127.0.0.1:{}", parsed1.port().unwrap());
        let client = reqwest::blocking::Client::builder()
            .no_proxy()
            .build()
            .unwrap();
        let bare = client
            .get(format!("{origin}{USERINFO_OVERRIDE_PATH}"))
            .header("authorization", format!("Bearer {PLACEHOLDER}"))
            .send()
            .unwrap();
        assert_eq!(bare.status().as_u16(), 403);

        let wrong_token = client
            .get(format!(
                "{origin}{USERINFO_OVERRIDE_PREFIX}00000000000000000000000000000000"
            ))
            .header("authorization", format!("Bearer {PLACEHOLDER}"))
            .send()
            .unwrap();
        assert_eq!(wrong_token.status().as_u16(), 403);

        let other_path = client
            .get(format!("{origin}/unrelated"))
            .header("authorization", format!("Bearer {PLACEHOLDER}"))
            .send()
            .unwrap();
        assert_eq!(other_path.status().as_u16(), 405);
    }
}
