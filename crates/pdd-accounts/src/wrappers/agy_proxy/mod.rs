// Prompt: prompts/cli/pdd-agy.prompt.md

mod clearcut;
mod dedupe;
mod stream;

use self::clearcut::telemetry_stub_response;

use self::dedupe::{
    classify_dedupe_request, classify_pre_body, has_unsafe_request_headers,
    has_unsafe_response_headers, replay_headers_with_content_length, sanitize_response_headers,
    serialized_header_bytes, sha256_hex, CachedResponse, ClassifyInput, LiveLookup,
    PreBodyClassification, EMPTY_BODY_SHA256, MAX_CACHE_BYTES, MAX_POST_REQUEST_BODY_BYTES,
    SINGLEFLIGHT_WAIT_TIMEOUT,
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
    ACCEPT_ENCODING, AUTHORIZATION, CONNECTION, CONTENT_LENGTH, HOST, PROXY_AUTHORIZATION,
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

type ProxyBody = UnsyncBoxBody<Bytes, reqwest::Error>;
pub(super) type LeaseInvalidator = Arc<dyn Fn() + Send + Sync>;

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
    dedupe: Arc<DedupeCache>,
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
            lease_route: Arc::new(RwLock::new(initial_lease)),
            proxy_auth,
            userinfo_path,
            tls,
            invalidate_lease,
            reacquire_lease,
            reacquire_lock: Arc::new(TokioMutex::new(())),
            direct_upstream,
            upstream_proxy,
            dedupe: Arc::clone(&dedupe),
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
                        url,
                        parts.method,
                        headers,
                        GatewayRequestBody::Incoming(body),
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
                        url,
                        parts.method,
                        headers,
                        GatewayRequestBody::Incoming(body),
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
                return self
                    .forward_gateway_streaming(
                        &current,
                        start_generation,
                        url,
                        parts.method,
                        headers,
                        GatewayRequestBody::Spilled {
                            prefix,
                            overflow_chunk,
                            rest,
                        },
                    )
                    .await;
            }
            BoundedBody::Error => return respond(StatusCode::BAD_REQUEST),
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
                    url,
                    parts.method,
                    headers,
                    GatewayRequestBody::Buffered(req_body),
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
                // forward directly upstream under the active lease without re-entering singleflight.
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
                    latest_url,
                    parts.method,
                    headers,
                    GatewayRequestBody::Buffered(req_body),
                )
                .await
            }
            LiveLookup::BypassInFlightFull => {
                self.forward_gateway_streaming(
                    &current,
                    start_generation,
                    url,
                    parts.method,
                    headers,
                    GatewayRequestBody::Buffered(req_body),
                )
                .await
            }
            LiveLookup::FetchLeader(leader_guard) => {
                self.forward_gateway_as_leader(
                    &current,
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

    async fn forward_gateway_as_leader(
        &self,
        current: &LeaseRoute,
        url: Url,
        method: Method,
        headers: HeaderMap,
        req_body: Bytes,
        leader_guard: self::dedupe::LeaderGuard<'_>,
    ) -> Response<ProxyBody> {
        let start_gen = leader_guard.generation();
        let mut request = self
            .upstream
            .request(method.clone(), url)
            .headers(headers)
            .bearer_auth(&current.grant);
        if !(method == Method::GET && req_body.is_empty()) {
            request = request.body(req_body);
        }
        let Ok(upstream) = request.send().await else {
            drop(leader_guard);
            return respond(StatusCode::BAD_GATEWAY);
        };
        let status = upstream.status();
        let response_decision = classify_gateway_response(status, upstream.headers());
        let lease_invalid_header =
            response_has_flag_header(upstream.headers(), LEASE_INVALID_HEADER);

        if response_decision.invalidate_lease {
            leader_guard.finish_without_storing(
                status.as_u16(),
                lease_invalid_header,
                false,
                false,
            );
            self.commit_lease_invalidation(current, response_decision)
                .await;
            return self.stream_gateway_response(
                upstream,
                status,
                response_decision.stream_scan_mode,
                true,
                start_gen,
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
            );
        }

        let max_body_bytes = MAX_CACHE_BYTES - hdr_bytes;
        let mut scanner = LowCreditStreamScanner::for_mode(response_decision.stream_scan_mode);
        let mut upstream_stream = upstream.bytes_stream();
        let mut buf: Vec<u8> = Vec::new();

        while let Some(next_chunk) = upstream_stream.next().await {
            let chunk = match next_chunk {
                Ok(bytes) => bytes,
                Err(_) => {
                    drop(leader_guard);
                    return respond(StatusCode::BAD_GATEWAY);
                }
            };
            if scanner.push_chunk(&chunk) {
                leader_guard.finish_without_storing(200, false, true, false);
                if let Some(invalidate) = self.invalidate_lease.clone() {
                    let _ = tokio::task::spawn_blocking(move || invalidate()).await;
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
                let _ = tokio::task::spawn_blocking(move || invalidate()).await;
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

    async fn forward_gateway_streaming(
        &self,
        current: &LeaseRoute,
        start_generation: u64,
        url: Url,
        method: Method,
        headers: HeaderMap,
        body: GatewayRequestBody,
    ) -> Response<ProxyBody> {
        let request = self
            .upstream
            .request(method.clone(), url)
            .headers(headers)
            .bearer_auth(&current.grant);
        let request = match body {
            GatewayRequestBody::Incoming(incoming) => {
                if incoming.is_end_stream() {
                    request
                } else {
                    request.body(reqwest::Body::wrap_stream(BodyDataStream::new(incoming)))
                }
            }
            GatewayRequestBody::Buffered(bytes) => {
                if method == Method::GET && bytes.is_empty() {
                    request
                } else {
                    request.body(bytes)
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
                request.body(reqwest::Body::wrap_stream(combined))
            }
        };
        let Ok(upstream) = request.send().await else {
            return respond(StatusCode::BAD_GATEWAY);
        };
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
            self.commit_lease_invalidation(current, response_decision)
                .await;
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
        )
    }

    async fn commit_lease_invalidation(
        &self,
        current: &LeaseRoute,
        response_decision: self::stream::GatewayResponseDecision,
    ) {
        if let Some(invalidate) = self.invalidate_lease.clone() {
            // Commit the local invalidation before the child can act on the response.
            let _ = tokio::task::spawn_blocking(move || invalidate()).await;
        }
        if response_decision.reacquire_lease {
            self.try_reacquire_lease(current).await;
        }
    }

    fn stream_gateway_response(
        &self,
        upstream: reqwest::Response,
        status: StatusCode,
        scan_mode: self::stream::StreamScanMode,
        initial_invalidated: bool,
        start_generation: u64,
    ) -> Response<ProxyBody> {
        let mut headers = filtered_headers(upstream.headers());
        for name in ["authorization", "set-cookie", "alt-svc", "www-authenticate"] {
            headers.remove(name);
        }
        let already_invalidated = Arc::new(AtomicBool::new(initial_invalidated));
        let stream_invalidator = self.invalidate_lease.clone();
        let dedupe = Arc::clone(&self.dedupe);
        let mut scanner = LowCreditStreamScanner::for_mode(scan_mode);
        let body_stream = upstream.bytes_stream().map(move |chunk| {
            if let Ok(bytes) = &chunk {
                if !already_invalidated.load(Ordering::Relaxed)
                    && scanner.push_chunk(bytes)
                    && !already_invalidated.swap(true, Ordering::SeqCst)
                {
                    dedupe.purge_if_generation(start_generation, PurgeReason::LeaseInvalidated);
                    if let Some(invalidate) = stream_invalidator.as_ref() {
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
    ) -> Response<ProxyBody>
    where
        S: futures_util::Stream<Item = Result<Bytes, reqwest::Error>> + Send + 'static,
    {
        let already_invalidated = Arc::new(AtomicBool::new(initial_invalidated));
        let stream_invalidator = self.invalidate_lease.clone();
        let dedupe = Arc::clone(&self.dedupe);
        let tail = rest.map(move |chunk| {
            if let Ok(bytes) = &chunk {
                if !already_invalidated.load(Ordering::Relaxed)
                    && scanner.push_chunk(bytes)
                    && !already_invalidated.swap(true, Ordering::SeqCst)
                {
                    dedupe.purge_if_generation(start_generation, PurgeReason::LeaseInvalidated);
                    if let Some(invalidate) = stream_invalidator.as_ref() {
                        let invalidate = Arc::clone(invalidate);
                        tokio::task::spawn_blocking(move || invalidate());
                    }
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
            drop(write);
            self.dedupe.purge(PurgeReason::LeaseRotated);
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

enum GatewayRequestBody {
    Incoming(Incoming),
    Buffered(Bytes),
    Spilled {
        prefix: Bytes,
        overflow_chunk: Bytes,
        rest: Incoming,
    },
}

enum BoundedBody {
    Complete(Bytes),
    Exceeded {
        prefix: Bytes,
        overflow_chunk: Bytes,
        rest: Incoming,
    },
    Error,
}

fn build_gateway_url(route: &Url, host: &str, suffix: &str) -> Option<Url> {
    let prefix = format!("{}/{host}", route.as_str().trim_end_matches('/'));
    let url = Url::parse(&format!("{prefix}{suffix}")).ok()?;
    if !url.as_str().starts_with(&format!("{prefix}/")) || url.fragment().is_some() {
        return None;
    }
    Some(url)
}

fn parse_content_length(headers: &HeaderMap) -> Option<usize> {
    headers
        .get(CONTENT_LENGTH)
        .and_then(|v| v.to_str().ok())
        .and_then(|s| s.trim().parse::<usize>().ok())
}

async fn read_bounded_request_body(mut body: Incoming, max_bytes: usize) -> BoundedBody {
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

fn cached_response_to_http(cached: CachedResponse) -> Response<ProxyBody> {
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

fn authority_matches_host(target: &Authority, host: &str) -> bool {
    target
        .host()
        .trim_end_matches('.')
        .eq_ignore_ascii_case(host)
        && target.port_u16().unwrap_or(443) == 443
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
        assert!(
            stream::classify_gateway_response_headers(
                StatusCode::TOO_MANY_REQUESTS,
                false,
                false,
                None
            )
            .invalidate_lease
        );
        assert!(
            stream::classify_gateway_response_headers(StatusCode::UNAUTHORIZED, false, false, None)
                .invalidate_lease
        );
        assert!(
            !stream::classify_gateway_response_headers(StatusCode::FORBIDDEN, false, false, None)
                .invalidate_lease
        );
        assert!(
            stream::classify_gateway_response_headers(StatusCode::FORBIDDEN, true, false, None)
                .invalidate_lease
        );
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

    #[test]
    fn clearcut_live_loopback_http1_and_http2_responses() {
        let dir = tempfile::tempdir().unwrap();
        let route = Url::parse("http://127.0.0.1:9/v1/agy-gateway/lease_clearcut").unwrap();
        let proxy = SessionProxy::start(
            dir.path(),
            route,
            "grant_test".into(),
            None,
            None,
            None,
            UpstreamProxyConfig::default(),
        )
        .unwrap();
        let ca_pem = std::fs::read(&proxy.ca_cert).unwrap();
        let ca = reqwest::Certificate::from_pem(&ca_pem).unwrap();

        let h2_client = reqwest::blocking::Client::builder()
            .proxy(reqwest::Proxy::https(proxy.url.as_str()).unwrap())
            .add_root_certificate(ca.clone())
            .no_gzip()
            .build()
            .unwrap();
        let proto = h2_client
            .post("https://play.googleapis.com/log")
            .body("synthetic telemetry")
            .send()
            .unwrap();
        assert_eq!(proto.status(), StatusCode::OK);
        assert_eq!(
            proto
                .headers()
                .get("content-type")
                .and_then(|v| v.to_str().ok()),
            Some("application/x-protobuf")
        );
        assert_eq!(
            proto
                .headers()
                .get(CONTENT_LENGTH)
                .and_then(|v| v.to_str().ok()),
            Some("0")
        );
        assert!(proto.bytes().unwrap().is_empty());

        let json_acc = h2_client
            .post("https://play.googleapis.com/log")
            .header("accept", "application/vnd.clearcut+json;q=0.9")
            .body("synthetic telemetry")
            .send()
            .unwrap();
        assert_eq!(json_acc.status(), StatusCode::OK);
        assert_eq!(
            json_acc
                .headers()
                .get("content-type")
                .and_then(|v| v.to_str().ok()),
            Some("application/json")
        );
        assert_eq!(json_acc.text().unwrap(), "{}");

        let q0 = h2_client
            .post("https://play.googleapis.com/log")
            .header("accept", "application/json;q=0, application/x-protobuf")
            .body("synthetic telemetry")
            .send()
            .unwrap();
        assert_eq!(q0.status(), StatusCode::OK);
        assert_eq!(
            q0.headers()
                .get("content-type")
                .and_then(|v| v.to_str().ok()),
            Some("application/x-protobuf")
        );
        assert!(q0.bytes().unwrap().is_empty());

        let h2_head = h2_client
            .head("https://play.googleapis.com/log?format=json")
            .send()
            .unwrap();
        assert_eq!(h2_head.version(), reqwest::Version::HTTP_2);
        assert_eq!(h2_head.status(), StatusCode::OK);
        assert_eq!(
            h2_head
                .headers()
                .get("content-type")
                .and_then(|v| v.to_str().ok()),
            Some("application/json")
        );
        assert_eq!(
            h2_head
                .headers()
                .get(CONTENT_LENGTH)
                .and_then(|v| v.to_str().ok()),
            Some("2")
        );
        assert!(h2_head.bytes().unwrap().is_empty());

        let h1_client = reqwest::blocking::Client::builder()
            .proxy(reqwest::Proxy::https(proxy.url.as_str()).unwrap())
            .add_root_certificate(ca)
            .http1_only()
            .no_gzip()
            .build()
            .unwrap();
        let h1_head = h1_client
            .head("https://play.googleapis.com/log?format=json")
            .send()
            .unwrap();
        assert_eq!(h1_head.version(), reqwest::Version::HTTP_11);
        assert_eq!(h1_head.status(), StatusCode::OK);
        assert_eq!(
            h1_head
                .headers()
                .get("content-type")
                .and_then(|v| v.to_str().ok()),
            Some("application/json")
        );
        assert_eq!(
            h1_head
                .headers()
                .get(CONTENT_LENGTH)
                .and_then(|v| v.to_str().ok()),
            Some("2")
        );
        assert!(h1_head.bytes().unwrap().is_empty());
    }
}
