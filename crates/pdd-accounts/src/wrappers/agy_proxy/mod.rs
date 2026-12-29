// Prompt: prompts/cli/pdd-agy.prompt.md

mod clearcut;
mod dedupe;
mod session_end;
#[cfg(test)]
mod session_end_tests;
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
use self::session_end::{
    canonical_definitive_code, check_session_gate, extract_gateway_error_code,
    extract_gateway_error_code_from_wire, local_ended_response_to_http, record_gateway_response,
    LocalEndedResponse, RecordGatewayResponseInput, SessionEndState, MAX_ERROR_BODY_BYTES,
};
use self::stream::{
    apply_gateway_gzip_request_headers, classify_content_encoding, classify_gateway_response,
    join_header_values, response_has_flag_header, LowCreditStreamScanner, StreamScanMode,
    LEASE_INVALID_HEADER, NO_RETRY_HEADER,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use bytes::Bytes;
use futures_util::StreamExt;
use http_body_util::{combinators::UnsyncBoxBody, BodyDataStream, BodyExt, Full, StreamBody};
use hyper::body::{Body, Frame, Incoming};
use hyper::header::{
    ACCEPT_ENCODING, AUTHORIZATION, CONNECTION, CONTENT_ENCODING, CONTENT_LENGTH, HOST,
    PROXY_AUTHORIZATION, TRANSFER_ENCODING,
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
#[cfg(test)]
use std::sync::atomic::AtomicUsize;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::thread;
use std::time::{Duration, Instant};
use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::{mpsc, oneshot, Mutex as TokioMutex};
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
const ERROR_BODY_PEEK_TIMEOUT: Duration = Duration::from_millis(500);
const DETACHED_INSPECTION_TIMEOUT: Duration = Duration::from_secs(15);
const NOTICE_WRITE_WAIT_CAP: Duration = Duration::from_millis(50);

/// Emits the redacted session-ended notice on a detached OS thread so a blocked stderr pipe or
/// stalled sink can never block `reacquire_lock`, lease invalidation, response completion, or
/// proxy shutdown. Waits briefly (<= 50 ms) after critical locks are dropped so healthy unblocked
/// stderr/test sinks still flush before response completion.
async fn emit_notice_decoupled(notice_sink: Option<NoticeSink>, notice: &'static str) {
    let (done_tx, done_rx) = oneshot::channel::<()>();
    let spawned = thread::Builder::new()
        .name("pdd-agy-notice".into())
        .spawn(move || {
            if let Some(sink) = notice_sink {
                sink(notice);
            } else {
                let mut err = io::stderr().lock();
                let _ = writeln!(err, "{notice}");
                let _ = err.flush();
            }
            let _ = done_tx.send(());
        });
    if spawned.is_ok() {
        let _ = tokio::time::timeout(NOTICE_WRITE_WAIT_CAP, done_rx).await;
    }
}

/// Linearizes concurrent 403 body-code publication by `spawn_403_upstream_pump` against
/// `commit_403_transition` releasing `reacquire_lock`.
struct Shared403BodyState {
    error_code: Option<String>,
    transition_unlocked: bool,
}

impl Shared403BodyState {
    fn new(error_code: Option<String>) -> Self {
        Self {
            error_code,
            transition_unlocked: false,
        }
    }

    /// Publishes an extracted error code from a completed bounded 403 body.
    /// Returns `true` iff `commit_403_transition` already unlocked without seeing this code.
    fn publish(&mut self, error_code: Option<String>) -> bool {
        self.error_code = error_code;
        self.transition_unlocked
    }
}

type ProxyBody = UnsyncBoxBody<Bytes, reqwest::Error>;
pub(super) type LeaseInvalidator = Arc<dyn Fn(&str) -> bool + Send + Sync>;
const DISK_INVALIDATION_FAILED_WARNING: &str =
    "pdd agy: warning: failed to invalidate ended local lease on disk.";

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
pub(super) type HeartbeatStopper = Arc<dyn Fn(&str) + Send + Sync>;
pub(super) type NoticeSink = Arc<dyn Fn(&str) + Send + Sync>;

#[derive(Clone, Default)]
pub(super) struct SessionProxyHooks {
    pub invalidate_lease: Option<LeaseInvalidator>,
    pub invalidate_ended_lease: Option<LeaseInvalidator>,
    pub reacquire_lease: Option<LeaseReacquirer>,
    pub stop_heartbeat: Option<HeartbeatStopper>,
    pub notice_sink: Option<NoticeSink>,
}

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
    invalidate_ended_lease: Option<LeaseInvalidator>,
    reacquire_lease: Option<LeaseReacquirer>,
    stop_heartbeat: Option<HeartbeatStopper>,
    notice_sink: Option<NoticeSink>,
    reacquire_lock: Arc<TokioMutex<()>>,
    direct_upstream: Option<Url>,
    upstream_proxy: UpstreamProxyConfig,
    dedupe: Arc<DedupeCache>,
    session_end: Arc<Mutex<SessionEndState>>,
    detached_inspection_timeout: Duration,
    #[cfg(test)]
    reacquire_waiters: Arc<AtomicUsize>,
    #[cfg(test)]
    published_403_bodies: Arc<AtomicUsize>,
    #[cfg(test)]
    overflowed_403_bodies: Arc<AtomicUsize>,
}

pub(super) struct SessionProxy {
    url: String,
    userinfo_url: String,
    ca_cert: PathBuf,
    dedupe: Arc<DedupeCache>,
    #[cfg(test)]
    reacquire_waiters: Arc<AtomicUsize>,
    #[cfg(test)]
    published_403_bodies: Arc<AtomicUsize>,
    #[cfg(test)]
    overflowed_403_bodies: Arc<AtomicUsize>,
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

    #[cfg(test)]
    pub(super) fn start_with_dedupe(
        dir: &Path,
        initial_lease: LeaseRoute,
        invalidate_lease: Option<LeaseInvalidator>,
        reacquire_lease: Option<LeaseReacquirer>,
        direct_upstream: Option<Url>,
        upstream_proxy: UpstreamProxyConfig,
        dedupe: Arc<DedupeCache>,
    ) -> io::Result<Self> {
        let hooks = SessionProxyHooks {
            invalidate_ended_lease: invalidate_lease.clone(),
            invalidate_lease,
            reacquire_lease,
            stop_heartbeat: None,
            notice_sink: None,
        };
        Self::start_with_hooks(
            dir,
            initial_lease,
            hooks,
            direct_upstream,
            upstream_proxy,
            dedupe,
        )
    }

    pub(super) fn start_with_hooks(
        dir: &Path,
        initial_lease: LeaseRoute,
        hooks: SessionProxyHooks,
        direct_upstream: Option<Url>,
        upstream_proxy: UpstreamProxyConfig,
        dedupe: Arc<DedupeCache>,
    ) -> io::Result<Self> {
        Self::start_with_hooks_inner(
            dir,
            initial_lease,
            hooks,
            direct_upstream,
            upstream_proxy,
            dedupe,
            DETACHED_INSPECTION_TIMEOUT,
        )
    }

    #[cfg(test)]
    pub(super) fn start_with_hooks_and_detached_timeout(
        dir: &Path,
        initial_lease: LeaseRoute,
        hooks: SessionProxyHooks,
        direct_upstream: Option<Url>,
        upstream_proxy: UpstreamProxyConfig,
        dedupe: Arc<DedupeCache>,
        detached_inspection_timeout: Duration,
    ) -> io::Result<Self> {
        Self::start_with_hooks_inner(
            dir,
            initial_lease,
            hooks,
            direct_upstream,
            upstream_proxy,
            dedupe,
            detached_inspection_timeout,
        )
    }

    fn start_with_hooks_inner(
        dir: &Path,
        mut initial_lease: LeaseRoute,
        hooks: SessionProxyHooks,
        direct_upstream: Option<Url>,
        upstream_proxy: UpstreamProxyConfig,
        dedupe: Arc<DedupeCache>,
        detached_inspection_timeout: Duration,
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
        initial_lease.lease_id = initial_lease.lease_id.trim().to_string();
        #[cfg(test)]
        let reacquire_waiters = Arc::new(AtomicUsize::new(0));
        #[cfg(test)]
        let published_403_bodies = Arc::new(AtomicUsize::new(0));
        #[cfg(test)]
        let overflowed_403_bodies = Arc::new(AtomicUsize::new(0));
        let router = Arc::new(Router {
            upstream,
            lease_route: Arc::new(RwLock::new(initial_lease)),
            proxy_auth,
            userinfo_path,
            tls,
            invalidate_ended_lease: hooks
                .invalidate_ended_lease
                .or_else(|| hooks.invalidate_lease.clone()),
            invalidate_lease: hooks.invalidate_lease,
            reacquire_lease: hooks.reacquire_lease,
            stop_heartbeat: hooks.stop_heartbeat,
            notice_sink: hooks.notice_sink,
            reacquire_lock: Arc::new(TokioMutex::new(())),
            direct_upstream,
            upstream_proxy,
            dedupe: Arc::clone(&dedupe),
            session_end: Arc::new(Mutex::new(SessionEndState::default())),
            detached_inspection_timeout,
            #[cfg(test)]
            reacquire_waiters: Arc::clone(&reacquire_waiters),
            #[cfg(test)]
            published_403_bodies: Arc::clone(&published_403_bodies),
            #[cfg(test)]
            overflowed_403_bodies: Arc::clone(&overflowed_403_bodies),
        });
        let thread = thread::Builder::new()
            .name("pdd-agy-proxy".into())
            .spawn(move || {
                runtime.block_on(async {
                    let mut next_accept_warning = Instant::now();
                    let accept_warn_in_flight = Arc::new(AtomicBool::new(false));
                    loop {
                        let result = tokio::select! {
                            _ = &mut stop => break,
                            result = listener.accept() => result,
                        };
                        let socket = match result {
                            Ok((socket, _)) => socket,
                            Err(error) => {
                                if Instant::now() >= next_accept_warning {
                                    next_accept_warning = Instant::now() + ACCEPT_WARNING_INTERVAL;
                                    if !accept_warn_in_flight.swap(true, Ordering::AcqRel) {
                                        let msg = format!("pdd-agy: proxy accept failed: {error}");
                                        let flag = Arc::clone(&accept_warn_in_flight);
                                        if thread::Builder::new()
                                            .name("pdd-agy-accept-warn".into())
                                            .spawn(move || {
                                                let mut err = io::stderr().lock();
                                                let _ = writeln!(err, "{msg}");
                                                let _ = err.flush();
                                                flag.store(false, Ordering::Release);
                                            })
                                            .is_err()
                                        {
                                            accept_warn_in_flight.store(false, Ordering::Release);
                                        }
                                    }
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
            #[cfg(test)]
            reacquire_waiters,
            #[cfg(test)]
            published_403_bodies,
            #[cfg(test)]
            overflowed_403_bodies,
            shutdown: Some(shutdown),
            thread: Some(thread),
        })
    }
}

#[cfg(test)]
impl SessionProxy {
    pub(super) fn reacquire_waiters(&self) -> usize {
        self.reacquire_waiters.load(Ordering::SeqCst)
    }

    pub(super) fn published_403_bodies(&self) -> usize {
        self.published_403_bodies.load(Ordering::SeqCst)
    }

    pub(super) fn overflowed_403_bodies(&self) -> usize {
        self.overflowed_403_bodies.load(Ordering::SeqCst)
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

    fn snapshot_lease_and_check_gate(
        &self,
        host: &str,
        suffix: &str,
        method: &str,
        path: &str,
    ) -> Result<(LeaseRoute, Url, u64, Option<LocalEndedResponse>), StatusCode> {
        let route_guard = self
            .lease_route
            .read()
            .unwrap_or_else(|err| err.into_inner());
        let url =
            build_gateway_url(&route_guard.route, host, suffix).ok_or(StatusCode::BAD_REQUEST)?;
        let current = route_guard.clone();
        let mut end_guard = self
            .session_end
            .lock()
            .unwrap_or_else(|err| err.into_inner());
        let decision = check_session_gate(
            &mut end_guard,
            true,
            Some(&current.lease_id),
            method,
            host,
            path,
        );
        if let Some(local) = decision.local_response {
            return Ok((current, url, 0, Some(local)));
        }
        let generation = self.dedupe.generation();
        Ok((current, url, generation, None))
    }

    /// Atomically snapshots the active lease, evaluates the session-ended gate, and registers
    /// singleflight/cache lookup under `(lease_route.read(), session_end.lock())` so neither a
    /// concurrent rotation (`lease_route.write()`) nor a concurrent terminal latch+purge
    /// (`lease_route.read()` + `session_end.lock()` + `dedupe.purge()`) can interleave between
    /// `check_session_gate` and `lookup_or_begin`, preventing a retired or ended lease's flight
    /// from ever registering in the post-rotation or post-latch generation.
    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn snapshot_gate_and_lookup_dedupe(
        &self,
        host: &str,
        suffix: &str,
        method: &str,
        path: &str,
        query: Option<&str>,
        body_sha: &str,
        body_len: usize,
        effective_ae: Option<&str>,
        unsafe_req_headers: bool,
    ) -> Result<
        (
            LeaseRoute,
            Url,
            u64,
            Option<LocalEndedResponse>,
            Option<LiveLookup>,
        ),
        StatusCode,
    > {
        let route_guard = self
            .lease_route
            .read()
            .unwrap_or_else(|err| err.into_inner());
        let url =
            build_gateway_url(&route_guard.route, host, suffix).ok_or(StatusCode::BAD_REQUEST)?;
        let current = route_guard.clone();
        let mut end_guard = self
            .session_end
            .lock()
            .unwrap_or_else(|err| err.into_inner());
        let gate = check_session_gate(
            &mut end_guard,
            true,
            Some(&current.lease_id),
            method,
            host,
            path,
        );
        if let Some(local) = gate.local_response {
            return Ok((current, url, 0, Some(local), None));
        }
        // Keep both `route_guard` and `end_guard` held through `lookup_or_begin` so a concurrent
        // failed re-acquisition carrying a definitive 403 code cannot latch and purge between the
        // gate check and singleflight registration (strict lock order: lease_route -> session_end
        // -> dedupe.inner).
        let decision = classify_dedupe_request(&ClassifyInput {
            is_gateway_route: true,
            lease_id: Some(&current.lease_id),
            method,
            host,
            path,
            query,
            req_body_sha256: Some(body_sha),
            req_body_bytes: Some(body_len as i64),
            accept_encoding: effective_ae,
            has_unsafe_request_headers: unsafe_req_headers,
        });
        if let (Some(cache_key), Some(ttl_seconds)) = (decision.cache_key, decision.ttl_seconds) {
            let (lookup, generation) = self.dedupe.lookup_or_begin(cache_key, ttl_seconds);
            Ok((current, url, generation, None, Some(lookup)))
        } else {
            let generation = self.dedupe.generation();
            Ok((current, url, generation, None, None))
        }
    }

    fn evict_cached_entries_for_active_lease(&self, candidate: &LeaseRoute) -> Option<u64> {
        let candidate_id = candidate.lease_id.trim();
        let route_guard = self
            .lease_route
            .read()
            .unwrap_or_else(|err| err.into_inner());
        if route_guard.lease_id.trim() != candidate_id {
            return None;
        }
        let end_guard = self
            .session_end
            .lock()
            .unwrap_or_else(|err| err.into_inner());
        if end_guard.ended && end_guard.ended_lease_id.as_deref() == Some(candidate_id) {
            return None;
        }
        Some(self.dedupe.evict_cached_entries_for_recovery())
    }

    fn purge_dedupe_if_active_lease(&self, lease_id: &str, reason: PurgeReason) -> bool {
        let target_id = lease_id.trim();
        let route_guard = self
            .lease_route
            .read()
            .unwrap_or_else(|err| err.into_inner());
        if route_guard.lease_id.trim() != target_id {
            return false;
        }
        self.dedupe.purge(reason);
        true
    }

    fn transition_commit_context(&self) -> TransitionCommitContext {
        TransitionCommitContext {
            lease_route: Arc::clone(&self.lease_route),
            session_end: Arc::clone(&self.session_end),
            reacquire_lock: Arc::clone(&self.reacquire_lock),
            dedupe: Arc::clone(&self.dedupe),
            invalidate_lease: self.invalidate_lease.clone(),
            invalidate_ended_lease: self.invalidate_ended_lease.clone(),
            reacquire_lease: self.reacquire_lease.clone(),
            stop_heartbeat: self.stop_heartbeat.clone(),
            notice_sink: self.notice_sink.clone(),
            #[cfg(test)]
            reacquire_waiters: Arc::clone(&self.reacquire_waiters),
        }
    }

    fn deferred_latch_context(&self) -> DeferredLatchContext {
        DeferredLatchContext {
            lease_route: Arc::clone(&self.lease_route),
            session_end: Arc::clone(&self.session_end),
            reacquire_lock: Arc::clone(&self.reacquire_lock),
            dedupe: Arc::clone(&self.dedupe),
            invalidate_ended_lease: self.invalidate_ended_lease.clone(),
            stop_heartbeat: self.stop_heartbeat.clone(),
            notice_sink: self.notice_sink.clone(),
        }
    }

    fn record_gateway_network_error(&self, current: &LeaseRoute) {
        let route_guard = self
            .lease_route
            .read()
            .unwrap_or_else(|err| err.into_inner());
        let mut end_guard = self
            .session_end
            .lock()
            .unwrap_or_else(|err| err.into_inner());
        let _ = record_gateway_response(
            &mut end_guard,
            &RecordGatewayResponseInput {
                is_gateway_route: true,
                lease_id: Some(&current.lease_id),
                active_lease_id: Some(&route_guard.lease_id),
                status: None,
                network_error: true,
                lease_invalid_header: false,
                no_retry_header: false,
                error_code: None,
                reacquire_succeeded: false,
            },
        );
    }

    async fn run_invalidation_callback(cb: Option<LeaseInvalidator>, lease_id: &str) -> bool {
        if let Some(invalidate) = cb {
            let lease_id = lease_id.trim().to_string();
            tokio::task::spawn_blocking(move || invalidate(&lease_id))
                .await
                .unwrap_or(false)
        } else {
            false
        }
    }

    async fn forward_to_gateway(
        &self,
        host: &str,
        suffix: &str,
        parts: RequestParts,
        body: Incoming,
    ) -> Response<ProxyBody> {
        let (path, query) = match suffix.split_once('?') {
            Some((p, q)) => (p, Some(q)),
            None => (suffix, None),
        };
        let (current, url, start_generation, local_ended) =
            match self.snapshot_lease_and_check_gate(host, suffix, parts.method.as_str(), path) {
                Ok(snapshot) => snapshot,
                Err(status) => return respond(status),
            };
        if let Some(local) = local_ended {
            return local_ended_response_to_http(&local);
        }
        let unsafe_req_headers = has_unsafe_request_headers(&parts.headers);
        let mut headers = filtered_headers(&parts.headers);
        headers.remove(HOST);
        headers.remove(AUTHORIZATION);
        headers.remove("cookie");
        apply_gateway_gzip_request_headers(&mut headers);
        let effective_ae = join_header_values(&headers, &ACCEPT_ENCODING);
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
                let (current, url, start_generation, local_ended) = match self
                    .snapshot_lease_and_check_gate(host, suffix, parts.method.as_str(), path)
                {
                    Ok(snapshot) => snapshot,
                    Err(status) => return respond(status),
                };
                if let Some(local) = local_ended {
                    return local_ended_response_to_http(&local);
                }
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
        // Atomically re-check the active lease & session-ended gate AND register singleflight
        // lookup under `lease_route.read()` after awaiting body collection!
        let (current, url, start_generation, local_ended, lookup) = match self
            .snapshot_gate_and_lookup_dedupe(
                host,
                suffix,
                parts.method.as_str(),
                path,
                query,
                &body_sha,
                req_body.len(),
                effective_ae.as_deref(),
                unsafe_req_headers,
            ) {
            Ok(res) => res,
            Err(status) => return respond(status),
        };
        if let Some(local) = local_ended {
            return local_ended_response_to_http(&local);
        }
        let Some(lookup) = lookup else {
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

        match lookup {
            LiveLookup::CacheHit(cached) => cached_response_to_http(cached),
            LiveLookup::JoinSingleflight(waiter) => {
                let awaited = waiter.wait(SINGLEFLIGHT_WAIT_TIMEOUT).await;
                self.resolve_singleflight_waiter(
                    awaited,
                    &current,
                    start_generation,
                    host,
                    suffix,
                    parts.method,
                    path,
                    headers,
                    req_body,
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

    #[allow(clippy::too_many_arguments)]
    async fn resolve_singleflight_waiter(
        &self,
        awaited: Option<CachedResponse>,
        current: &LeaseRoute,
        start_generation: u64,
        host: &str,
        suffix: &str,
        method: Method,
        path: &str,
        headers: HeaderMap,
        req_body: Bytes,
    ) -> Response<ProxyBody> {
        // Revalidate active lease identity, cache generation, and session-ended gate before
        // either replaying a stored response or dialing upstream so a waiter can never replay
        // a cached 200 across an intervening terminal latch or lease rotation.
        let (latest, latest_url, latest_gen, local_ended) =
            match self.snapshot_lease_and_check_gate(host, suffix, method.as_str(), path) {
                Ok(snapshot) => snapshot,
                Err(status) => return respond(status),
            };
        if let Some(local) = local_ended {
            return local_ended_response_to_http(&local);
        }
        if let Some(cached) = awaited {
            if latest.lease_id.trim() == current.lease_id.trim() && latest_gen == start_generation {
                return cached_response_to_http(cached);
            }
        }
        self.forward_gateway_streaming(
            &latest,
            latest_gen,
            latest_url,
            method,
            headers,
            GatewayRequestBody::Buffered(req_body),
        )
        .await
    }

    async fn forward_gateway_as_leader(
        &self,
        current: &LeaseRoute,
        url: Url,
        method: Method,
        headers: HeaderMap,
        req_body: Bytes,
        leader_guard: self::dedupe::LeaderGuard,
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
            self.record_gateway_network_error(current);
            drop(leader_guard);
            return respond(StatusCode::BAD_GATEWAY);
        };
        let status = upstream.status();
        let response_decision = classify_gateway_response(status, upstream.headers());
        let lease_invalid_header =
            response_has_flag_header(upstream.headers(), LEASE_INVALID_HEADER);
        let no_retry_header = response_has_flag_header(upstream.headers(), NO_RETRY_HEADER);

        if status == StatusCode::FORBIDDEN {
            return self
                .handle_403_gateway_response(
                    current,
                    start_gen,
                    upstream,
                    response_decision,
                    lease_invalid_header,
                    no_retry_header,
                    Some(leader_guard),
                )
                .await;
        }

        if response_decision.invalidate_lease {
            let completed = leader_guard.finish_without_storing(
                status.as_u16(),
                lease_invalid_header,
                false,
                false,
            );
            let reason = if lease_invalid_header {
                PurgeReason::LeaseInvalidHeader
            } else {
                PurgeReason::LeaseInvalidated
            };
            if completed.purged || self.purge_dedupe_if_active_lease(&current.lease_id, reason) {
                self.commit_lease_invalidation(current, response_decision)
                    .await;
            }
            return self.stream_gateway_response(
                upstream,
                status,
                response_decision.stream_scan_mode,
                true,
                start_gen,
                &current.lease_id,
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
                &current.lease_id,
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
                &current.lease_id,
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
                &current.lease_id,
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
                let completed = leader_guard.finish_without_storing(200, false, true, false);
                if completed.purged
                    || self.purge_dedupe_if_active_lease(
                        &current.lease_id,
                        PurgeReason::LeaseInvalidated,
                    )
                {
                    Self::run_invalidation_callback(
                        self.invalidate_lease.clone(),
                        &current.lease_id,
                    )
                    .await;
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
                    &current.lease_id,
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
                    &current.lease_id,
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
                    &current.lease_id,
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
            let completed = leader_guard.finish_without_storing(200, false, true, false);
            if completed.purged
                || self
                    .purge_dedupe_if_active_lease(&current.lease_id, PurgeReason::LeaseInvalidated)
            {
                Self::run_invalidation_callback(self.invalidate_lease.clone(), &current.lease_id)
                    .await;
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
            self.record_gateway_network_error(current);
            return respond(StatusCode::BAD_GATEWAY);
        };
        let status = upstream.status();
        let response_decision = classify_gateway_response(status, upstream.headers());
        let lease_invalid_header =
            response_has_flag_header(upstream.headers(), LEASE_INVALID_HEADER);
        let no_retry_header = response_has_flag_header(upstream.headers(), NO_RETRY_HEADER);
        if status == StatusCode::FORBIDDEN {
            return self
                .handle_403_gateway_response(
                    current,
                    start_generation,
                    upstream,
                    response_decision,
                    lease_invalid_header,
                    no_retry_header,
                    None,
                )
                .await;
        }
        let already_invalidated = if response_decision.invalidate_lease {
            if self.purge_dedupe_if_active_lease(
                &current.lease_id,
                if lease_invalid_header {
                    PurgeReason::LeaseInvalidHeader
                } else {
                    PurgeReason::LeaseInvalidated
                },
            ) {
                self.commit_lease_invalidation(current, response_decision)
                    .await;
            }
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
            &current.lease_id,
        )
    }

    #[allow(clippy::too_many_arguments)]
    async fn handle_403_gateway_response(
        &self,
        current: &LeaseRoute,
        start_generation: u64,
        upstream: reqwest::Response,
        response_decision: self::stream::GatewayResponseDecision,
        lease_invalid_header: bool,
        no_retry_header: bool,
        leader_guard: Option<self::dedupe::LeaderGuard>,
    ) -> Response<ProxyBody> {
        let upstream_headers = upstream.headers().clone();
        let mut response_headers = filtered_headers(&upstream_headers);
        for name in ["authorization", "set-cookie", "alt-svc", "www-authenticate"] {
            response_headers.remove(name);
        }
        let content_encoding = join_header_values(&upstream_headers, &CONTENT_ENCODING);
        let declared_content_length = if upstream_headers.contains_key(TRANSFER_ENCODING) {
            None
        } else {
            parse_content_length(&upstream_headers)
        };

        // Immediately evict cached entries & advance generation fence on BOTH rotatable and
        // terminal X-PDD-Lease-Invalid: 1 responses BEFORE awaiting body peek or recovery so no
        // concurrent request reads stale cache — even if an intervening mutation repopulated the
        // same active lease's cache after `start_generation`.
        let mut recovery_purge_guard = RecoveryPurgeGuard::new(
            Arc::clone(&self.lease_route),
            Arc::clone(&self.dedupe),
            current.lease_id.trim().to_string(),
        );
        if response_decision.invalidate_lease {
            if let Some(evicted_gen) = self.evict_cached_entries_for_active_lease(current) {
                recovery_purge_guard.arm(evicted_gen);
            }
        }

        // Fast path for declared oversized 403 bodies (> 16 KiB): skip body-code inspection,
        // commit any header-driven transition inside a detached runtime task, and stream directly.
        if declared_content_length.is_some_and(|cl| cl > MAX_ERROR_BODY_BYTES) {
            let shared_body_state = Arc::new(Mutex::new(Shared403BodyState::new(
                extract_gateway_error_code(None, Some(MAX_ERROR_BODY_BYTES + 1)),
            )));
            let commit_ctx = self.transition_commit_context();
            let current_owned = current.clone();
            let commit_handle = tokio::spawn(async move {
                commit_ctx
                    .commit_403_initial(
                        current_owned,
                        response_decision,
                        lease_invalid_header,
                        no_retry_header,
                        shared_body_state,
                        recovery_purge_guard,
                        leader_guard,
                    )
                    .await
            });
            let (_end_outcome, _ran_invalidation_cb, scanner_invalidated, _reacquire_succeeded) =
                match commit_handle.await {
                    Ok(res) => res,
                    Err(_) => (
                        self::session_end::RecordGatewayResponseOutput::unchanged(
                            &self
                                .session_end
                                .lock()
                                .unwrap_or_else(|err| err.into_inner()),
                        ),
                        false,
                        response_decision.invalidate_lease,
                        false,
                    ),
                };
            return self.stream_gateway_response(
                upstream,
                StatusCode::FORBIDDEN,
                response_decision.stream_scan_mode,
                scanner_invalidated,
                start_generation,
                &current.lease_id,
            );
        }

        // Drive BOTH the bounded 500ms peek AND any post-peek bounded 16 KiB error-body inspection
        // inside a single detached runtime pump task, transferring `leader_guard` into the
        // detached transition so downstream leader cancellation during the peek, while queued on
        // `reacquire_lock`, during blocking re-acquisition, or mid-stream before EOF can NEVER
        // prematurely wake singleflight waiters ahead of a pending latch or split rotation.
        let initial_rx = spawn_403_upstream_pump(
            upstream.bytes_stream(),
            self.transition_commit_context(),
            self.deferred_latch_context(),
            current.clone(),
            response_decision,
            lease_invalid_header,
            no_retry_header,
            content_encoding,
            declared_content_length,
            recovery_purge_guard,
            leader_guard,
            self.detached_inspection_timeout,
            #[cfg(test)]
            Arc::clone(&self.published_403_bodies),
            #[cfg(test)]
            Arc::clone(&self.overflowed_403_bodies),
        );

        let Ok(initial) = initial_rx.await else {
            return respond(StatusCode::BAD_GATEWAY);
        };

        let mut scanner_invalidated = initial.scanner_invalidated;
        match initial.body {
            Initial403Body::Complete(body_bytes) => {
                if !scanner_invalidated {
                    let mut scanner =
                        LowCreditStreamScanner::for_mode(response_decision.stream_scan_mode);
                    let matched = scanner.push_chunk(&body_bytes) || scanner.finish();
                    if matched
                        && self.purge_dedupe_if_active_lease(
                            &current.lease_id,
                            PurgeReason::LeaseInvalidated,
                        )
                    {
                        Self::run_invalidation_callback(
                            self.invalidate_lease.clone(),
                            &current.lease_id,
                        )
                        .await;
                    }
                }
                response_headers.remove(CONTENT_LENGTH);
                if let Ok(cl) = hyper::header::HeaderValue::from_str(&body_bytes.len().to_string())
                {
                    response_headers.insert(CONTENT_LENGTH, cl);
                }
                let mut response = Response::new(
                    Full::new(body_bytes)
                        .map_err(|never| match never {})
                        .boxed_unsync(),
                );
                *response.status_mut() = StatusCode::FORBIDDEN;
                *response.headers_mut() = response_headers;
                response
            }
            Initial403Body::Spilled {
                prefix,
                overflow_chunk,
                tail_rx,
            } => {
                let mut scanner =
                    LowCreditStreamScanner::for_mode(response_decision.stream_scan_mode);
                if !scanner_invalidated
                    && (scanner.push_chunk(&prefix)
                        || (!overflow_chunk.is_empty() && scanner.push_chunk(&overflow_chunk)))
                {
                    if self.purge_dedupe_if_active_lease(
                        &current.lease_id,
                        PurgeReason::LeaseInvalidated,
                    ) {
                        Self::run_invalidation_callback(
                            self.invalidate_lease.clone(),
                            &current.lease_id,
                        )
                        .await;
                    }
                    scanner_invalidated = true;
                }
                let rest = futures_util::stream::unfold(tail_rx, |mut rx| async move {
                    rx.recv().await.map(|item| (item, rx))
                });
                self.spill_buffered_and_stream(
                    StatusCode::FORBIDDEN,
                    response_headers,
                    prefix,
                    overflow_chunk,
                    rest,
                    scanner,
                    scanner_invalidated,
                    start_generation,
                    &current.lease_id,
                )
            }
            Initial403Body::Error { prefix, err } => {
                let mut frames: Vec<Result<Frame<Bytes>, reqwest::Error>> = Vec::with_capacity(2);
                if !prefix.is_empty() {
                    frames.push(Ok(Frame::data(prefix)));
                }
                frames.push(Err(err));
                let mut response = Response::new(
                    StreamBody::new(futures_util::stream::iter(frames)).boxed_unsync(),
                );
                *response.status_mut() = StatusCode::FORBIDDEN;
                *response.headers_mut() = response_headers;
                response
            }
        }
    }

    async fn commit_lease_invalidation(
        &self,
        current: &LeaseRoute,
        response_decision: self::stream::GatewayResponseDecision,
    ) {
        if response_decision.reacquire_lease {
            let ctx = self.transition_commit_context();
            let failed = current.clone();
            let handle = tokio::spawn(async move {
                let guard = Arc::clone(&ctx.reacquire_lock).lock_owned().await;
                let _ = ctx
                    .run_cancellation_safe_rotation(guard, &failed, None, None)
                    .await;
            });
            let _ = handle.await;
        } else {
            Self::run_invalidation_callback(self.invalidate_lease.clone(), &current.lease_id).await;
        }
    }

    fn stream_gateway_response(
        &self,
        upstream: reqwest::Response,
        status: StatusCode,
        scan_mode: self::stream::StreamScanMode,
        initial_invalidated: bool,
        _start_generation: u64,
        lease_id: &str,
    ) -> Response<ProxyBody> {
        let mut headers = filtered_headers(upstream.headers());
        for name in ["authorization", "set-cookie", "alt-svc", "www-authenticate"] {
            headers.remove(name);
        }
        let already_invalidated = Arc::new(AtomicBool::new(initial_invalidated));
        let stream_invalidator = self.invalidate_lease.clone();
        let lease_route = Arc::clone(&self.lease_route);
        let dedupe = Arc::clone(&self.dedupe);
        let stream_lease_id = lease_id.trim().to_string();
        let mut scanner = LowCreditStreamScanner::for_mode(scan_mode);
        let body_stream = upstream.bytes_stream().map(move |chunk| {
            if let Ok(bytes) = &chunk {
                if !already_invalidated.load(Ordering::Relaxed)
                    && scanner.push_chunk(bytes)
                    && !already_invalidated.swap(true, Ordering::SeqCst)
                {
                    let is_active = {
                        let route_guard = lease_route.read().unwrap_or_else(|err| err.into_inner());
                        if route_guard.lease_id.trim() == stream_lease_id {
                            dedupe.purge(PurgeReason::LeaseInvalidated);
                            true
                        } else {
                            false
                        }
                    };
                    if is_active {
                        if let Some(invalidate) = stream_invalidator.as_ref() {
                            let invalidate = Arc::clone(invalidate);
                            let lid = stream_lease_id.clone();
                            tokio::task::spawn_blocking(move || {
                                let _ = invalidate(&lid);
                            });
                        }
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
        scanner: LowCreditStreamScanner,
        initial_invalidated: bool,
        _start_generation: u64,
        lease_id: &str,
    ) -> Response<ProxyBody>
    where
        S: futures_util::Stream<Item = Result<Bytes, reqwest::Error>> + Send + 'static,
    {
        struct SpillTailState<S> {
            rest: std::pin::Pin<Box<S>>,
            scanner: LowCreditStreamScanner,
            already_invalidated: Arc<AtomicBool>,
            stream_invalidator: Option<LeaseInvalidator>,
            lease_route: Arc<RwLock<LeaseRoute>>,
            dedupe: Arc<DedupeCache>,
            stream_lease_id: String,
        }

        let state = SpillTailState {
            rest: Box::pin(rest),
            scanner,
            already_invalidated: Arc::new(AtomicBool::new(initial_invalidated)),
            stream_invalidator: self.invalidate_lease.clone(),
            lease_route: Arc::clone(&self.lease_route),
            dedupe: Arc::clone(&self.dedupe),
            stream_lease_id: lease_id.trim().to_string(),
        };
        let tail = futures_util::stream::unfold(state, |mut st| async move {
            match st.rest.next().await {
                Some(chunk) => {
                    if let Ok(bytes) = &chunk {
                        if !st.already_invalidated.load(Ordering::Relaxed)
                            && st.scanner.push_chunk(bytes)
                            && !st.already_invalidated.swap(true, Ordering::SeqCst)
                        {
                            let is_active = {
                                let route_guard =
                                    st.lease_route.read().unwrap_or_else(|err| err.into_inner());
                                if route_guard.lease_id.trim() == st.stream_lease_id {
                                    st.dedupe.purge(PurgeReason::LeaseInvalidated);
                                    true
                                } else {
                                    false
                                }
                            };
                            if is_active {
                                if let Some(invalidate) = st.stream_invalidator.as_ref() {
                                    let invalidate = Arc::clone(invalidate);
                                    let lid = st.stream_lease_id.clone();
                                    tokio::task::spawn_blocking(move || {
                                        let _ = invalidate(&lid);
                                    });
                                }
                            }
                        }
                    }
                    Some((chunk.map(Frame::data), st))
                }
                None => None,
            }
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

struct RecoveryPurgeGuard {
    lease_route: Arc<RwLock<LeaseRoute>>,
    dedupe: Arc<DedupeCache>,
    lease_id: String,
    armed_generation: Option<u64>,
}

impl RecoveryPurgeGuard {
    fn new(
        lease_route: Arc<RwLock<LeaseRoute>>,
        dedupe: Arc<DedupeCache>,
        lease_id: String,
    ) -> Self {
        Self {
            lease_route,
            dedupe,
            lease_id,
            armed_generation: None,
        }
    }

    fn arm(&mut self, generation: u64) {
        self.armed_generation = Some(generation);
    }

    fn is_armed(&self) -> bool {
        self.armed_generation.is_some()
    }

    fn disarm(&mut self) {
        self.armed_generation = None;
    }

    fn purge_if_still_active_and_disarm(&mut self, reason: PurgeReason) {
        if let Some(expected_gen) = self.armed_generation.take() {
            let route_guard = self
                .lease_route
                .read()
                .unwrap_or_else(|err| err.into_inner());
            if route_guard.lease_id.trim() == self.lease_id.trim() {
                self.dedupe.purge_if_generation(expected_gen, reason);
            }
        }
    }
}

impl Drop for RecoveryPurgeGuard {
    fn drop(&mut self) {
        self.purge_if_still_active_and_disarm(PurgeReason::LeaseInvalidHeader);
    }
}

enum Initial403Body {
    Complete(Bytes),
    Spilled {
        prefix: Bytes,
        overflow_chunk: Bytes,
        tail_rx: mpsc::Receiver<Result<Bytes, reqwest::Error>>,
    },
    Error {
        prefix: Bytes,
        err: reqwest::Error,
    },
}

struct Initial403Outcome {
    body: Initial403Body,
    scanner_invalidated: bool,
}

#[allow(clippy::too_many_arguments)]
fn spawn_403_upstream_pump<S>(
    upstream_stream: S,
    commit_ctx: TransitionCommitContext,
    deferred_ctx: DeferredLatchContext,
    current: LeaseRoute,
    response_decision: self::stream::GatewayResponseDecision,
    lease_invalid_header: bool,
    no_retry_header: bool,
    content_encoding: Option<String>,
    declared_content_length: Option<usize>,
    recovery_purge_guard: RecoveryPurgeGuard,
    leader_guard: Option<self::dedupe::LeaderGuard>,
    detached_inspection_timeout: Duration,
    #[cfg(test)] published_403_bodies: Arc<AtomicUsize>,
    #[cfg(test)] overflowed_403_bodies: Arc<AtomicUsize>,
) -> oneshot::Receiver<Initial403Outcome>
where
    S: futures_util::Stream<Item = Result<Bytes, reqwest::Error>> + Send + 'static,
{
    let (mut initial_tx, initial_rx) = oneshot::channel();
    tokio::spawn(async move {
        let mut upstream_stream = Box::pin(upstream_stream);
        let mut buf: Vec<u8> = Vec::new();
        let mut overflow: Option<Bytes> = None;
        let mut stream_err: Option<reqwest::Error> = None;
        let mut timed_out = false;
        let mut downstream_closed = initial_tx.is_closed();
        let mut detached_deadline: Option<tokio::time::Instant> =
            downstream_closed.then(|| tokio::time::Instant::now() + detached_inspection_timeout);
        let peek_deadline = tokio::time::Instant::now() + ERROR_BODY_PEEK_TIMEOUT;

        // Phase 1: bounded 500ms peek up to 16 KiB inside the detached task.
        // Observe downstream disconnect immediately via `initial_tx.closed()` so the detached
        // drain deadline is anchored at the actual disconnect instant (not after commit).
        loop {
            let phase1_deadline = match detached_deadline {
                Some(deadline) => deadline.min(peek_deadline),
                None => peek_deadline,
            };
            let next_item = if downstream_closed {
                match tokio::time::timeout_at(phase1_deadline, upstream_stream.next()).await {
                    Ok(item) => item,
                    Err(_) => {
                        timed_out = true;
                        break;
                    }
                }
            } else {
                tokio::select! {
                    biased;
                    _ = initial_tx.closed() => {
                        downstream_closed = true;
                        detached_deadline = Some(
                            tokio::time::Instant::now() + detached_inspection_timeout,
                        );
                        continue;
                    }
                    res = tokio::time::timeout_at(phase1_deadline, upstream_stream.next()) => {
                        match res {
                            Ok(item) => item,
                            Err(_) => {
                                timed_out = true;
                                break;
                            }
                        }
                    }
                }
            };
            match next_item {
                Some(Ok(chunk)) => {
                    if buf.len().saturating_add(chunk.len()) > MAX_ERROR_BODY_BYTES {
                        overflow = Some(chunk);
                        break;
                    }
                    buf.extend_from_slice(&chunk);
                }
                Some(Err(err)) => {
                    stream_err = Some(err);
                    break;
                }
                None => break,
            }
        }

        let (error_code, continue_error_inspection) = if stream_err.is_some() {
            (None, false)
        } else if overflow.is_some() {
            (
                extract_gateway_error_code(None, Some(MAX_ERROR_BODY_BYTES + 1)),
                false,
            )
        } else if timed_out {
            (None, true)
        } else {
            (
                extract_gateway_error_code_from_wire(&buf, content_encoding.as_deref()),
                false,
            )
        };

        let can_defer_error_inspection = continue_error_inspection
            && !matches!(
                classify_content_encoding(content_encoding.as_deref()),
                StreamScanMode::PassthroughOnly
            );

        // Linearize extracted error code publication with `commit_403_transition` unlocking
        // `reacquire_lock` via `Shared403BodyState` so any bounded <=16 KiB body that completes
        // before unlock commits its definitive latch BEFORE releasing `reacquire_lock` and
        // singleflight waiters.
        let shared_body_state = Arc::new(Mutex::new(Shared403BodyState::new(error_code)));

        // Spawn the initial transition commit onto its own runtime task so timing out or
        // dropping an abandoned upstream drain can never cancel rotation, latch, invalidation,
        // or dedupe purge.
        let mut commit_handle = tokio::spawn(commit_ctx.commit_403_initial(
            current.clone(),
            response_decision,
            lease_invalid_header,
            no_retry_header,
            Arc::clone(&shared_body_state),
            recovery_purge_guard,
            leader_guard,
        ));

        let mut upstream_stream = Some(upstream_stream);
        let mut drained_during_commit_eof = false;
        let mut published_after_unlock = false;

        let publish_completed_body = |buf: &[u8],
                                      ce: Option<&str>,
                                      shared: &Arc<Mutex<Shared403BodyState>>,
                                      #[cfg(test)] counter: &Arc<AtomicUsize>|
         -> bool {
            let extracted = extract_gateway_error_code_from_wire(buf, ce);
            let after_unlock = shared
                .lock()
                .unwrap_or_else(|err| err.into_inner())
                .publish(extracted);
            #[cfg(test)]
            counter.fetch_add(1, Ordering::SeqCst);
            after_unlock
        };

        let commit_result = loop {
            if can_defer_error_inspection
                && !drained_during_commit_eof
                && overflow.is_none()
                && stream_err.is_none()
                && upstream_stream.is_some()
                && declared_content_length.is_some_and(|len| buf.len() >= len)
            {
                published_after_unlock = publish_completed_body(
                    &buf,
                    content_encoding.as_deref(),
                    &shared_body_state,
                    #[cfg(test)]
                    &published_403_bodies,
                );
                drained_during_commit_eof = true;
                upstream_stream = None;
            }

            if downstream_closed {
                if !can_defer_error_inspection || overflow.is_some() || stream_err.is_some() {
                    // Downstream disconnected and no deferred error-body inspection is possible:
                    // drop `upstream_stream` immediately while `commit_handle` finishes detached.
                    return;
                }
                if let Some(stream) = upstream_stream.as_mut() {
                    let deadline = detached_deadline
                        .expect("detached_deadline must be set whenever downstream_closed is true");
                    tokio::select! {
                        biased;
                        res = &mut commit_handle => break res,
                        read_res = tokio::time::timeout_at(deadline, stream.next()) => {
                            match read_res {
                                Ok(Some(Ok(chunk))) => {
                                    if buf.len().saturating_add(chunk.len()) > MAX_ERROR_BODY_BYTES {
                                        // Exceeded 16 KiB cap: body-code inspection disabled.
                                        // Drop the abandoned upstream stream immediately while
                                        // `commit_handle` finishes detached.
                                        return;
                                    }
                                    buf.extend_from_slice(&chunk);
                                    if declared_content_length.is_some_and(|len| buf.len() >= len) {
                                        published_after_unlock = publish_completed_body(
                                            &buf,
                                            content_encoding.as_deref(),
                                            &shared_body_state,
                                            #[cfg(test)]
                                            &published_403_bodies,
                                        );
                                        drained_during_commit_eof = true;
                                        upstream_stream = None;
                                    }
                                }
                                Ok(Some(Err(_))) => {
                                    // Mid-body stream error disables body-code inspection: drop
                                    // the abandoned upstream stream while `commit_handle` finishes.
                                    return;
                                }
                                Ok(None) => {
                                    // Complete <=16 KiB body finished within the detached window:
                                    // publish extracted code to `shared_body_state`, drop the
                                    // upstream socket immediately, and wait for `commit_handle`
                                    // so recovery commits it before unlocking (and survives caps).
                                    published_after_unlock = publish_completed_body(
                                        &buf,
                                        content_encoding.as_deref(),
                                        &shared_body_state,
                                        #[cfg(test)]
                                        &published_403_bodies,
                                    );
                                    drained_during_commit_eof = true;
                                    upstream_stream = None;
                                }
                                Err(_) => {
                                    // Detached drain cap expired before EOF: drop `upstream_stream`
                                    // now while `commit_handle` finishes detached on the runtime.
                                    return;
                                }
                            }
                        }
                    }
                } else {
                    // `upstream_stream` already completed within the detached window and has been
                    // dropped; await `commit_handle` purely in memory with zero open sockets.
                    break commit_handle.await;
                }
            } else if can_defer_error_inspection
                && !drained_during_commit_eof
                && overflow.is_none()
                && stream_err.is_none()
            {
                if let Some(stream) = upstream_stream.as_mut() {
                    tokio::select! {
                        biased;
                        _ = initial_tx.closed() => {
                            downstream_closed = true;
                            detached_deadline = Some(
                                tokio::time::Instant::now() + detached_inspection_timeout,
                            );
                            continue;
                        }
                        res = &mut commit_handle => break res,
                        item = stream.next() => {
                            match item {
                                Some(Ok(chunk)) => {
                                    if buf.len().saturating_add(chunk.len()) > MAX_ERROR_BODY_BYTES {
                                        overflow = Some(chunk);
                                        #[cfg(test)]
                                        overflowed_403_bodies.fetch_add(1, Ordering::SeqCst);
                                    } else {
                                        buf.extend_from_slice(&chunk);
                                        if declared_content_length.is_some_and(|len| buf.len() >= len) {
                                            published_after_unlock = publish_completed_body(
                                                &buf,
                                                content_encoding.as_deref(),
                                                &shared_body_state,
                                                #[cfg(test)]
                                                &published_403_bodies,
                                            );
                                            drained_during_commit_eof = true;
                                            upstream_stream = None;
                                        }
                                    }
                                }
                                Some(Err(err)) => {
                                    stream_err = Some(err);
                                }
                                None => {
                                    published_after_unlock = publish_completed_body(
                                        &buf,
                                        content_encoding.as_deref(),
                                        &shared_body_state,
                                        #[cfg(test)]
                                        &published_403_bodies,
                                    );
                                    drained_during_commit_eof = true;
                                    upstream_stream = None;
                                }
                            }
                        }
                    }
                } else {
                    tokio::select! {
                        biased;
                        _ = initial_tx.closed() => {
                            downstream_closed = true;
                            detached_deadline = Some(
                                tokio::time::Instant::now() + detached_inspection_timeout,
                            );
                            continue;
                        }
                        res = &mut commit_handle => break res,
                    }
                }
            } else {
                tokio::select! {
                    biased;
                    _ = initial_tx.closed() => {
                        downstream_closed = true;
                        detached_deadline = Some(
                            tokio::time::Instant::now() + detached_inspection_timeout,
                        );
                        continue;
                    }
                    res = &mut commit_handle => break res,
                }
            }
        };

        let Ok((end_outcome, ran_invalidation_cb, scanner_invalidated, reacquire_succeeded)) =
            commit_result
        else {
            return;
        };

        if let Some(err) = stream_err {
            if !downstream_closed {
                let _ = initial_tx.send(Initial403Outcome {
                    body: Initial403Body::Error {
                        prefix: Bytes::from(buf),
                        err,
                    },
                    scanner_invalidated,
                });
            }
            return;
        }

        if overflow.is_none() && (!timed_out || drained_during_commit_eof) {
            // Only finalize here if the body completed STRICTLY AFTER `commit_handle` unlocked
            // (so `commit_handle` could not observe it) and recovery did not succeed or latch.
            if published_after_unlock
                && can_defer_error_inspection
                && !reacquire_succeeded
                && !end_outcome.session_ended
            {
                let insp = Deferred403Inspector::new(
                    deferred_ctx,
                    current,
                    content_encoding,
                    declared_content_length,
                    lease_invalid_header,
                    no_retry_header,
                    ran_invalidation_cb,
                    &buf,
                );
                let mut fin_handle = tokio::spawn(insp.finalize_eof());
                if downstream_closed {
                    return;
                }
                tokio::select! {
                    biased;
                    _ = initial_tx.closed() => {
                        return;
                    }
                    _ = &mut fin_handle => {}
                }
            }
            if !downstream_closed {
                let _ = initial_tx.send(Initial403Outcome {
                    body: Initial403Body::Complete(Bytes::from(buf)),
                    scanner_invalidated,
                });
            }
            return;
        }

        // Phase 2: Spilled stream (either >16 KiB overflow or >500ms peek timeout).
        // Whenever `overflow.is_some()` (from either Phase 1 or concurrent commit draining),
        // deferred body-code inspection MUST stay disabled so a <=16 KiB prefix of an oversized
        // 403 body can never latch the session.
        let prefix = Bytes::from(buf);
        let has_overflow = overflow.is_some();
        let overflow_chunk = overflow.unwrap_or_default();
        let mut inspector = if can_defer_error_inspection
            && !has_overflow
            && !reacquire_succeeded
            && !end_outcome.session_ended
        {
            Some(Deferred403Inspector::new(
                deferred_ctx,
                current,
                content_encoding,
                declared_content_length,
                lease_invalid_header,
                no_retry_header,
                ran_invalidation_cb,
                &prefix,
            ))
        } else {
            None
        };

        if inspector
            .as_ref()
            .is_some_and(Deferred403Inspector::reached_declared_length)
        {
            if let Some(insp) = inspector.take() {
                let mut fin_handle = tokio::spawn(insp.finalize_eof());
                if downstream_closed {
                    // Complete body already in hand and downstream is gone: drop any remaining
                    // upstream stream immediately while `fin_handle` commits detached.
                    return;
                }
                tokio::select! {
                    biased;
                    _ = initial_tx.closed() => {
                        return;
                    }
                    _ = &mut fin_handle => {}
                }
            }
        }

        if downstream_closed && inspector.is_none() {
            return;
        }
        let Some(mut upstream_stream) = upstream_stream else {
            return;
        };

        let (tail_tx, tail_rx) = mpsc::channel(8);
        if !downstream_closed
            && initial_tx
                .send(Initial403Outcome {
                    body: Initial403Body::Spilled {
                        prefix,
                        overflow_chunk,
                        tail_rx,
                    },
                    scanner_invalidated,
                })
                .is_err()
        {
            downstream_closed = true;
            detached_deadline
                .get_or_insert_with(|| tokio::time::Instant::now() + detached_inspection_timeout);
        }

        loop {
            let inspector_active = inspector
                .as_ref()
                .is_some_and(Deferred403Inspector::is_active);
            if downstream_closed && !inspector_active {
                break;
            }
            let next_item = if let Some(deadline) = detached_deadline {
                match tokio::time::timeout_at(deadline, upstream_stream.next()).await {
                    Ok(item) => item,
                    Err(_) => break,
                }
            } else {
                tokio::select! {
                    biased;
                    _ = tail_tx.closed() => {
                        downstream_closed = true;
                        if !inspector_active {
                            break;
                        }
                        detached_deadline = Some(
                            tokio::time::Instant::now() + detached_inspection_timeout,
                        );
                        continue;
                    }
                    item = upstream_stream.next() => item,
                }
            };

            match next_item {
                Some(Ok(bytes)) => {
                    if let Some(insp) = inspector.as_mut() {
                        insp.push_chunk(&bytes);
                    }
                    // For fixed-length HTTP/1.1 or HTTP/2 responses with Content-Length, hyper may
                    // stop polling as soon as the declared byte count is written without requesting
                    // a final None poll. Finalize BEFORE delivering that completing chunk, while
                    // keeping finalization detached if downstream disconnects.
                    if inspector
                        .as_ref()
                        .is_some_and(Deferred403Inspector::reached_declared_length)
                    {
                        if let Some(insp) = inspector.take() {
                            let mut fin_handle = tokio::spawn(insp.finalize_eof());
                            if downstream_closed {
                                break;
                            }
                            tokio::select! {
                                biased;
                                _ = tail_tx.closed() => {
                                    break;
                                }
                                _ = &mut fin_handle => {}
                            }
                        }
                    }
                    if !downstream_closed && tail_tx.send(Ok(bytes)).await.is_err() {
                        downstream_closed = true;
                        detached_deadline.get_or_insert_with(|| {
                            tokio::time::Instant::now() + detached_inspection_timeout
                        });
                    }
                }
                Some(Err(err)) => {
                    if let Some(insp) = inspector.as_mut() {
                        insp.mark_error();
                    }
                    if !downstream_closed {
                        let _ = tail_tx.send(Err(err)).await;
                    }
                    break;
                }
                None => {
                    // Finalize BEFORE dropping `tail_tx` so downstream observes EOF only after the
                    // latch, dedupe purge, heartbeat stop, notice, and invalidation have committed.
                    drop(upstream_stream);
                    if let Some(insp) = inspector.take() {
                        let mut fin_handle = tokio::spawn(insp.finalize_eof());
                        if !downstream_closed {
                            tokio::select! {
                                biased;
                                _ = tail_tx.closed() => {}
                                _ = &mut fin_handle => {}
                            }
                        }
                    }
                    break;
                }
            }
        }
    });
    initial_rx
}

struct Rotation403Finalize {
    lease_invalid_header: bool,
    no_retry_header: bool,
    shared_body_state: Arc<Mutex<Shared403BodyState>>,
}

struct ReacquireTaskResult {
    reacquire_succeeded: bool,
    ran_invalidation_cb: bool,
    outcome_403: Option<self::session_end::RecordGatewayResponseOutput>,
    transition_guard: tokio::sync::OwnedMutexGuard<()>,
    recovery_purge_guard: Option<RecoveryPurgeGuard>,
}

#[derive(Clone)]
struct TransitionCommitContext {
    lease_route: Arc<RwLock<LeaseRoute>>,
    session_end: Arc<Mutex<SessionEndState>>,
    reacquire_lock: Arc<TokioMutex<()>>,
    dedupe: Arc<DedupeCache>,
    invalidate_lease: Option<LeaseInvalidator>,
    invalidate_ended_lease: Option<LeaseInvalidator>,
    reacquire_lease: Option<LeaseReacquirer>,
    stop_heartbeat: Option<HeartbeatStopper>,
    notice_sink: Option<NoticeSink>,
    #[cfg(test)]
    reacquire_waiters: Arc<AtomicUsize>,
}

impl TransitionCommitContext {
    fn is_current_active_lease(&self, candidate: &LeaseRoute) -> bool {
        let cur = self
            .lease_route
            .read()
            .unwrap_or_else(|err| err.into_inner());
        cur.lease_id.trim() == candidate.lease_id.trim()
    }

    #[allow(clippy::too_many_arguments)]
    async fn commit_403_initial(
        self,
        current: LeaseRoute,
        response_decision: self::stream::GatewayResponseDecision,
        lease_invalid_header: bool,
        no_retry_header: bool,
        shared_body_state: Arc<Mutex<Shared403BodyState>>,
        mut recovery_purge_guard: RecoveryPurgeGuard,
        leader_guard: Option<self::dedupe::LeaderGuard>,
    ) -> (
        self::session_end::RecordGatewayResponseOutput,
        bool,
        bool,
        bool,
    ) {
        let (initial_error_code, enter_transition) = {
            let mut state = shared_body_state
                .lock()
                .unwrap_or_else(|err| err.into_inner());
            let code = state.error_code.clone();
            let is_latch_candidate = canonical_definitive_code(code.as_deref()).is_some()
                || (lease_invalid_header && no_retry_header);
            let enter = response_decision.reacquire_lease || is_latch_candidate;
            if !enter {
                // Hand off any later body completion to `Deferred403Inspector::finalize_eof()`.
                state.transition_unlocked = true;
            }
            (code, enter)
        };
        if enter_transition {
            return self
                .commit_403_transition(
                    current,
                    response_decision,
                    lease_invalid_header,
                    no_retry_header,
                    shared_body_state,
                    recovery_purge_guard,
                    leader_guard,
                )
                .await;
        }
        let outcome = {
            let route_guard = self
                .lease_route
                .read()
                .unwrap_or_else(|err| err.into_inner());
            let mut end_guard = self
                .session_end
                .lock()
                .unwrap_or_else(|err| err.into_inner());
            record_gateway_response(
                &mut end_guard,
                &RecordGatewayResponseInput {
                    is_gateway_route: true,
                    lease_id: Some(&current.lease_id),
                    active_lease_id: Some(&route_guard.lease_id),
                    status: Some(StatusCode::FORBIDDEN.as_u16()),
                    network_error: false,
                    lease_invalid_header,
                    no_retry_header,
                    error_code: initial_error_code.as_deref(),
                    reacquire_succeeded: false,
                },
            )
        };
        if recovery_purge_guard.is_armed() {
            recovery_purge_guard.purge_if_still_active_and_disarm(PurgeReason::LeaseInvalidHeader);
        }
        if let Some(guard) = leader_guard {
            guard.finish_without_storing(
                StatusCode::FORBIDDEN.as_u16(),
                lease_invalid_header || outcome.purge_dedupe_cache,
                false,
                false,
            );
        }
        (outcome, false, false, false)
    }

    #[allow(clippy::too_many_arguments)]
    async fn commit_403_transition(
        self,
        current: LeaseRoute,
        response_decision: self::stream::GatewayResponseDecision,
        lease_invalid_header: bool,
        no_retry_header: bool,
        shared_body_state: Arc<Mutex<Shared403BodyState>>,
        mut recovery_purge_guard: RecoveryPurgeGuard,
        leader_guard: Option<self::dedupe::LeaderGuard>,
    ) -> (
        self::session_end::RecordGatewayResponseOutput,
        bool,
        bool,
        bool,
    ) {
        #[cfg(test)]
        let mut transition_guard = {
            struct WaiterGuard(Arc<AtomicUsize>);
            impl Drop for WaiterGuard {
                fn drop(&mut self) {
                    self.0.fetch_sub(1, Ordering::SeqCst);
                }
            }
            self.reacquire_waiters.fetch_add(1, Ordering::SeqCst);
            let _waiter = WaiterGuard(Arc::clone(&self.reacquire_waiters));
            Arc::clone(&self.reacquire_lock).lock_owned().await
        };
        #[cfg(not(test))]
        let mut transition_guard = Arc::clone(&self.reacquire_lock).lock_owned().await;

        let mut ran_invalidation_cb = false;
        let mut scanner_invalidated = false;
        let mut reacquire_succeeded = false;
        let mut precomputed_outcome: Option<self::session_end::RecordGatewayResponseOutput> = None;

        if response_decision.invalidate_lease {
            if response_decision.reacquire_lease {
                let rotation = self
                    .run_cancellation_safe_rotation(
                        transition_guard,
                        &current,
                        Some(recovery_purge_guard),
                        Some(Rotation403Finalize {
                            lease_invalid_header,
                            no_retry_header,
                            shared_body_state: Arc::clone(&shared_body_state),
                        }),
                    )
                    .await;
                reacquire_succeeded = rotation.reacquire_succeeded;
                ran_invalidation_cb = rotation.ran_invalidation_cb;
                precomputed_outcome = rotation.outcome_403;
                transition_guard = rotation.transition_guard;
                recovery_purge_guard = rotation.recovery_purge_guard.unwrap_or_else(|| {
                    RecoveryPurgeGuard::new(
                        Arc::clone(&self.lease_route),
                        Arc::clone(&self.dedupe),
                        current.lease_id.clone(),
                    )
                });
            }
            scanner_invalidated = true;
        }

        let mut outcome = if let Some(outcome) = precomputed_outcome {
            // `run_cancellation_safe_rotation` already evaluated `record_gateway_response` and
            // committed all latch/purge/heartbeat/invalidation side effects inside the
            // un-cancellable blocking task while holding `transition_guard`.
            outcome
        } else {
            // Re-read `shared_body_state` while holding `transition_guard` so any body drained
            // concurrently while waiting on `reacquire_lock` commits before unlocking.
            let latest_error_code = shared_body_state
                .lock()
                .unwrap_or_else(|err| err.into_inner())
                .error_code
                .clone();
            let outcome = {
                let route_guard = self
                    .lease_route
                    .read()
                    .unwrap_or_else(|err| err.into_inner());
                let mut end_guard = self
                    .session_end
                    .lock()
                    .unwrap_or_else(|err| err.into_inner());
                let outcome = record_gateway_response(
                    &mut end_guard,
                    &RecordGatewayResponseInput {
                        is_gateway_route: true,
                        lease_id: Some(&current.lease_id),
                        active_lease_id: Some(&route_guard.lease_id),
                        status: Some(StatusCode::FORBIDDEN.as_u16()),
                        network_error: false,
                        lease_invalid_header,
                        no_retry_header,
                        error_code: latest_error_code.as_deref(),
                        reacquire_succeeded,
                    },
                );
                // Commit the latch and dedupe purge atomically under (lease_route, session_end,
                // dedupe) so no concurrent request can observe a CacheHit after the latch flips.
                if outcome.purge_dedupe_cache {
                    self.dedupe.purge(if lease_invalid_header {
                        PurgeReason::LeaseInvalidHeader
                    } else {
                        PurgeReason::LeaseInvalidated
                    });
                }
                outcome
            };

            if outcome.purge_dedupe_cache || reacquire_succeeded {
                // Either purged atomically above, or run_cancellation_safe_rotation (or the
                // winning concurrent rotation) already purged with PurgeReason::LeaseRotated.
                // Otherwise keep `recovery_purge_guard` armed until the final pre-unlock
                // `shared_body_state` check so singleflight waiters never wake ahead of a late
                // definitive revocation.
                recovery_purge_guard.disarm();
            }

            if outcome.stop_heartbeat {
                if let Some(stopper) = &self.stop_heartbeat {
                    stopper(&current.lease_id);
                }
            }
            if outcome.invalidate_lease {
                if !ran_invalidation_cb {
                    ran_invalidation_cb = Router::run_invalidation_callback(
                        self.invalidate_ended_lease.clone(),
                        &current.lease_id,
                    )
                    .await;
                }
                scanner_invalidated = true;
            } else if response_decision.invalidate_lease
                && !ran_invalidation_cb
                && !outcome.session_ended
                && self.is_current_active_lease(&current)
            {
                // Preserve `false` for pinned sessions (where `invalidate_lease` is `None`) so
                // deferred EOF latching still runs `invalidate_ended_lease` on private `lease.json`.
                ran_invalidation_cb = Router::run_invalidation_callback(
                    self.invalidate_lease.clone(),
                    &current.lease_id,
                )
                .await;
                scanner_invalidated = true;
            }
            outcome
        };

        // Linearize body publication, fallback waiter release, and transition unlock through
        // `shared_body_state`: check whether the pump published a definitive error code AFTER our
        // initial snapshot while we STILL hold `transition_guard` AND `recovery_purge_guard` is
        // still armed (keeping singleflight waiters parked). Only run the fallback purge and
        // release `transition_guard` once no uncommitted definitive code exists.
        let mut transition_guard = Some(transition_guard);
        let mut committed_late = false;
        loop {
            let late_code = {
                let mut state = shared_body_state
                    .lock()
                    .unwrap_or_else(|err| err.into_inner());
                let late = if !committed_late && !reacquire_succeeded && !outcome.session_ended {
                    state
                        .error_code
                        .clone()
                        .filter(|c| canonical_definitive_code(Some(c.as_str())).is_some())
                } else {
                    None
                };
                if late.is_none() {
                    state.transition_unlocked = true;
                    None
                } else {
                    committed_late = true;
                    late
                }
            };
            let Some(late_code) = late_code else {
                // No late definitive revocation arrived before unlock (or it already latched and
                // disarmed `recovery_purge_guard` above). Run any remaining fallback purge now,
                // waking singleflight waiters only after the final body decision, then unlock.
                if recovery_purge_guard.is_armed() {
                    recovery_purge_guard
                        .purge_if_still_active_and_disarm(PurgeReason::LeaseInvalidHeader);
                }
                drop(transition_guard.take());
                break;
            };
            // Invariant: `late_code` is only populated when `!outcome.session_ended`.

            outcome = {
                let route_guard = self
                    .lease_route
                    .read()
                    .unwrap_or_else(|err| err.into_inner());
                let mut end_guard = self
                    .session_end
                    .lock()
                    .unwrap_or_else(|err| err.into_inner());
                let out = record_gateway_response(
                    &mut end_guard,
                    &RecordGatewayResponseInput {
                        is_gateway_route: true,
                        lease_id: Some(&current.lease_id),
                        active_lease_id: Some(&route_guard.lease_id),
                        status: Some(StatusCode::FORBIDDEN.as_u16()),
                        network_error: false,
                        lease_invalid_header,
                        no_retry_header,
                        error_code: Some(late_code.as_str()),
                        reacquire_succeeded: false,
                    },
                );
                if out.purge_dedupe_cache {
                    self.dedupe.purge(if lease_invalid_header {
                        PurgeReason::LeaseInvalidHeader
                    } else {
                        PurgeReason::LeaseInvalidated
                    });
                }
                out
            };
            if outcome.purge_dedupe_cache {
                recovery_purge_guard.disarm();
            }
            if outcome.stop_heartbeat {
                if let Some(stopper) = &self.stop_heartbeat {
                    stopper(&current.lease_id);
                }
            }
            if outcome.invalidate_lease {
                if !ran_invalidation_cb {
                    ran_invalidation_cb = Router::run_invalidation_callback(
                        self.invalidate_ended_lease.clone(),
                        &current.lease_id,
                    )
                    .await;
                }
                scanner_invalidated = true;
            }
        }

        // Release any coalesced singleflight leader slot ONLY AFTER the final latch/rotation
        // and dedupe purge have committed so cancelled leaders cannot wake waiters ahead of latch.
        if let Some(guard) = leader_guard {
            guard.finish_without_storing(
                StatusCode::FORBIDDEN.as_u16(),
                lease_invalid_header || outcome.purge_dedupe_cache,
                false,
                false,
            );
        }
        // Emit any redacted stderr notice/warning on a decoupled writer thread AFTER
        // `transition_guard` is dropped and disk invalidation has completed.
        if outcome.invalidate_lease && !ran_invalidation_cb && self.invalidate_ended_lease.is_some()
        {
            emit_notice_decoupled(None, DISK_INVALIDATION_FAILED_WARNING).await;
        }
        if outcome.emit_stderr_notice {
            if let Some(notice) = outcome.stderr_notice {
                emit_notice_decoupled(self.notice_sink.clone(), notice).await;
            }
        }
        (
            outcome,
            ran_invalidation_cb,
            scanner_invalidated,
            reacquire_succeeded,
        )
    }

    async fn run_cancellation_safe_rotation(
        &self,
        transition_guard: tokio::sync::OwnedMutexGuard<()>,
        failed: &LeaseRoute,
        mut recovery_purge_guard: Option<RecoveryPurgeGuard>,
        on_403: Option<Rotation403Finalize>,
    ) -> ReacquireTaskResult {
        enum RotationPrecheck {
            AlreadyEnded,
            AlreadyRotated,
            Proceed,
        }

        let failed_id_trimmed = failed.lease_id.trim();
        let precheck = {
            let cur = self
                .lease_route
                .read()
                .unwrap_or_else(|err| err.into_inner());
            let end_guard = self
                .session_end
                .lock()
                .unwrap_or_else(|err| err.into_inner());
            if end_guard.ended && end_guard.ended_lease_id.as_deref() == Some(failed_id_trimmed) {
                // Never resurrect a session that has already been latched as ended.
                RotationPrecheck::AlreadyEnded
            } else if cur.lease_id.trim() != failed_id_trimmed
                || cur.grant != failed.grant
                || cur.route != failed.route
            {
                // Another concurrent request already swapped in a fresh lease.
                RotationPrecheck::AlreadyRotated
            } else {
                RotationPrecheck::Proceed
            }
        };
        match precheck {
            RotationPrecheck::AlreadyEnded => {
                return ReacquireTaskResult {
                    reacquire_succeeded: false,
                    ran_invalidation_cb: false,
                    outcome_403: None,
                    transition_guard,
                    recovery_purge_guard,
                };
            }
            RotationPrecheck::AlreadyRotated => {
                if let Some(guard) = recovery_purge_guard.as_mut() {
                    guard.disarm();
                }
                return ReacquireTaskResult {
                    reacquire_succeeded: true,
                    ran_invalidation_cb: false,
                    outcome_403: None,
                    transition_guard,
                    recovery_purge_guard,
                };
            }
            RotationPrecheck::Proceed => {}
        }

        if self.invalidate_lease.is_none() && self.reacquire_lease.is_none() {
            return ReacquireTaskResult {
                reacquire_succeeded: false,
                ran_invalidation_cb: false,
                outcome_403: None,
                transition_guard,
                recovery_purge_guard,
            };
        }

        let invalidate = self.invalidate_lease.clone();
        let invalidate_ended = self.invalidate_ended_lease.clone();
        let reacquire = self.reacquire_lease.clone();
        let lease_route = Arc::clone(&self.lease_route);
        let session_end = Arc::clone(&self.session_end);
        let dedupe = Arc::clone(&self.dedupe);
        let stop_heartbeat = self.stop_heartbeat.clone();
        let failed_lease_id = failed_id_trimmed.to_string();

        let join = tokio::task::spawn_blocking(move || {
            let mut ran_invalidation_cb = invalidate.is_some_and(|inv| inv(&failed_lease_id));
            let reacquire_succeeded = if let Some(reacquire_fn) = reacquire {
                if let Some(mut fresh) = reacquire_fn() {
                    fresh.lease_id = fresh.lease_id.trim().to_string();
                    let published = {
                        let mut write = lease_route.write().unwrap_or_else(|err| err.into_inner());
                        let mut end_guard =
                            session_end.lock().unwrap_or_else(|err| err.into_inner());
                        if end_guard.ended
                            && end_guard.ended_lease_id.as_deref() == Some(failed_lease_id.as_str())
                        {
                            false
                        } else {
                            *write = fresh.clone();
                            end_guard.reset();
                            dedupe.purge(PurgeReason::LeaseRotated);
                            true
                        }
                    };
                    if published {
                        if let Some(guard) = recovery_purge_guard.as_mut() {
                            guard.disarm();
                        }
                        true
                    } else {
                        // Defensive fallback (unreachable while holding `transition_guard`):
                        // stop the freshly started heartbeat; normal session cleanup releases
                        // any disk membership/cloud lease.
                        if let Some(stopper) = &stop_heartbeat {
                            stopper(&fresh.lease_id);
                        }
                        false
                    }
                } else {
                    false
                }
            } else {
                false
            };

            let outcome_403 = if let Some(finalize) = on_403 {
                // Re-read `shared_error_code` after `reacquire_fn()` resolves (still holding
                // `transition_guard`) so any definitive body drained concurrently during recovery
                // commits immediately before unlocking and before any queued rotation can run.
                let latest_error_code = finalize
                    .shared_body_state
                    .lock()
                    .unwrap_or_else(|err| err.into_inner())
                    .error_code
                    .clone();
                let outcome = {
                    let route_guard = lease_route.read().unwrap_or_else(|err| err.into_inner());
                    let mut end_guard = session_end.lock().unwrap_or_else(|err| err.into_inner());
                    let outcome = record_gateway_response(
                        &mut end_guard,
                        &RecordGatewayResponseInput {
                            is_gateway_route: true,
                            lease_id: Some(&failed_lease_id),
                            active_lease_id: Some(&route_guard.lease_id),
                            status: Some(StatusCode::FORBIDDEN.as_u16()),
                            network_error: false,
                            lease_invalid_header: finalize.lease_invalid_header,
                            no_retry_header: finalize.no_retry_header,
                            error_code: latest_error_code.as_deref(),
                            reacquire_succeeded,
                        },
                    );
                    if outcome.purge_dedupe_cache {
                        dedupe.purge(if finalize.lease_invalid_header {
                            PurgeReason::LeaseInvalidHeader
                        } else {
                            PurgeReason::LeaseInvalidated
                        });
                    }
                    outcome
                };
                if outcome.purge_dedupe_cache || reacquire_succeeded {
                    if let Some(guard) = recovery_purge_guard.as_mut() {
                        guard.disarm();
                    }
                }
                // If neither rotation nor latch purged yet, intentionally leave
                // `recovery_purge_guard` armed until `commit_403_transition`'s final synchronized
                // `shared_body_state` check so coalesced singleflight waiters stay parked until
                // any late-published definitive body commits its latch!
                if outcome.stop_heartbeat {
                    if let Some(stopper) = &stop_heartbeat {
                        stopper(&failed_lease_id);
                    }
                }
                if outcome.invalidate_lease && !ran_invalidation_cb {
                    if let Some(inv_ended) = invalidate_ended {
                        ran_invalidation_cb = inv_ended(&failed_lease_id);
                    }
                }
                // Stderr notice emission is deferred until after `transition_guard` drops in
                // `commit_403_transition` so a blocked stderr pipe can never stall invalidation
                // or hold `reacquire_lock` / the Tokio blocking thread.
                Some(outcome)
            } else {
                None
            };

            ReacquireTaskResult {
                reacquire_succeeded,
                ran_invalidation_cb,
                outcome_403,
                transition_guard,
                recovery_purge_guard,
            }
        });

        match join.await {
            Ok(result) => result,
            Err(_) => {
                // Only reachable if `invalidate` or `reacquire` panicked.
                let transition_guard = Arc::clone(&self.reacquire_lock).lock_owned().await;
                ReacquireTaskResult {
                    reacquire_succeeded: false,
                    ran_invalidation_cb: false,
                    outcome_403: None,
                    transition_guard,
                    recovery_purge_guard: None,
                }
            }
        }
    }
}

#[derive(Clone)]
struct DeferredLatchContext {
    lease_route: Arc<RwLock<LeaseRoute>>,
    session_end: Arc<Mutex<SessionEndState>>,
    reacquire_lock: Arc<TokioMutex<()>>,
    dedupe: Arc<DedupeCache>,
    invalidate_ended_lease: Option<LeaseInvalidator>,
    stop_heartbeat: Option<HeartbeatStopper>,
    notice_sink: Option<NoticeSink>,
}

struct Deferred403Inspector {
    router: DeferredLatchContext,
    current: LeaseRoute,
    content_encoding: Option<String>,
    expected_content_length: Option<usize>,
    lease_invalid_header: bool,
    no_retry_header: bool,
    ran_invalidation_cb: bool,
    buf: Vec<u8>,
    overflowed: bool,
    errored: bool,
}

impl Deferred403Inspector {
    #[allow(clippy::too_many_arguments)]
    fn new(
        router: DeferredLatchContext,
        current: LeaseRoute,
        content_encoding: Option<String>,
        expected_content_length: Option<usize>,
        lease_invalid_header: bool,
        no_retry_header: bool,
        ran_invalidation_cb: bool,
        prefix: &[u8],
    ) -> Self {
        Self {
            router,
            current,
            content_encoding,
            expected_content_length,
            lease_invalid_header,
            no_retry_header,
            ran_invalidation_cb,
            buf: prefix.to_vec(),
            overflowed: false,
            errored: false,
        }
    }

    fn is_active(&self) -> bool {
        !self.overflowed && !self.errored
    }

    fn reached_declared_length(&self) -> bool {
        self.is_active()
            && self
                .expected_content_length
                .is_some_and(|expected| expected > 0 && self.buf.len() >= expected)
    }

    fn push_chunk(&mut self, chunk: &[u8]) {
        if self.overflowed || self.errored {
            return;
        }
        if self.buf.len().saturating_add(chunk.len()) > MAX_ERROR_BODY_BYTES {
            self.overflowed = true;
            self.buf.clear();
            self.buf.shrink_to_fit();
        } else {
            self.buf.extend_from_slice(chunk);
        }
    }

    fn mark_error(&mut self) {
        self.errored = true;
        self.buf.clear();
        self.buf.shrink_to_fit();
    }

    async fn finalize_eof(self) {
        if self.overflowed || self.errored {
            return;
        }
        let error_code =
            extract_gateway_error_code_from_wire(&self.buf, self.content_encoding.as_deref());
        if canonical_definitive_code(error_code.as_deref()).is_none() {
            return;
        }
        // Runs inside the detached 403 pump task so downstream cancellation cannot interrupt it.
        let transition_guard = self.router.reacquire_lock.lock().await;
        let outcome = {
            let route_guard = self
                .router
                .lease_route
                .read()
                .unwrap_or_else(|err| err.into_inner());
            let mut end_guard = self
                .router
                .session_end
                .lock()
                .unwrap_or_else(|err| err.into_inner());
            let outcome = record_gateway_response(
                &mut end_guard,
                &RecordGatewayResponseInput {
                    is_gateway_route: true,
                    lease_id: Some(&self.current.lease_id),
                    active_lease_id: Some(&route_guard.lease_id),
                    status: Some(StatusCode::FORBIDDEN.as_u16()),
                    network_error: false,
                    lease_invalid_header: self.lease_invalid_header,
                    no_retry_header: self.no_retry_header,
                    error_code: error_code.as_deref(),
                    reacquire_succeeded: false,
                },
            );
            if outcome.purge_dedupe_cache {
                self.router.dedupe.purge(if self.lease_invalid_header {
                    PurgeReason::LeaseInvalidHeader
                } else {
                    PurgeReason::LeaseInvalidated
                });
            }
            outcome
        };
        if outcome.stop_heartbeat {
            if let Some(stopper) = &self.router.stop_heartbeat {
                stopper(&self.current.lease_id);
            }
        }
        let mut invalidated_on_disk = self.ran_invalidation_cb;
        if outcome.invalidate_lease && !invalidated_on_disk {
            invalidated_on_disk = Router::run_invalidation_callback(
                self.router.invalidate_ended_lease.clone(),
                &self.current.lease_id,
            )
            .await;
        }
        drop(transition_guard);
        if outcome.invalidate_lease
            && !invalidated_on_disk
            && self.router.invalidate_ended_lease.is_some()
        {
            emit_notice_decoupled(None, DISK_INVALIDATION_FAILED_WARNING).await;
        }
        if outcome.emit_stderr_notice {
            if let Some(notice) = outcome.stderr_notice {
                emit_notice_decoupled(self.router.notice_sink.clone(), notice).await;
            }
        }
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
