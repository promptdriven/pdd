// Prompt: prompts/cli/pdd-agy.prompt.md

use super::agy_selection::{
    detect_model_group_in_text, extract_model_group_from_request_prefix, AgyModelGroup,
};
use base64::{engine::general_purpose::STANDARD, Engine};
use bytes::Bytes;
use futures_util::StreamExt;
use http_body_util::{combinators::UnsyncBoxBody, BodyDataStream, BodyExt, Full, StreamBody};
use hyper::body::{Body, Frame, Incoming};
use hyper::header::{AUTHORIZATION, CONNECTION, CONTENT_TYPE, HOST, PROXY_AUTHORIZATION};
use hyper::http::uri::Authority;
use hyper::server::conn::http1;
use hyper::service::service_fn;
use hyper::{HeaderMap, Method, Request, Response, StatusCode};
use hyper_util::rt::{TokioIo, TokioTimer};
use rcgen::{BasicConstraints, CertificateParams, IsCa, Issuer, KeyPair};
use rustls::pki_types::{PrivateKeyDer, PrivatePkcs8KeyDer};
use std::collections::BTreeMap;
use std::convert::Infallible;
use std::io::{self, Write};
use std::net::Ipv4Addr;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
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
pub(super) const PLACEHOLDER: &str = "pdd-agy-placeholder";
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(15);
const ACCEPT_WARNING_INTERVAL: Duration = Duration::from_secs(5);

type ProxyBody = UnsyncBoxBody<Bytes, reqwest::Error>;
pub(super) type LeaseInvalidator = Arc<dyn Fn() + Send + Sync>;

#[derive(Debug, Clone)]
pub(super) struct ProxyQuotaEvent {
    pub(super) reason: String,
    pub(super) model_group: Option<AgyModelGroup>,
}

#[derive(Clone, Default)]
pub(super) struct ProxyQuotaSignal {
    triggered: Arc<AtomicBool>,
    event: Arc<Mutex<Option<ProxyQuotaEvent>>>,
}

impl ProxyQuotaSignal {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn record(&self, reason: String, model_group: Option<AgyModelGroup>) {
        if let Ok(mut guard) = self.event.lock() {
            match guard.as_mut() {
                Some(existing) => {
                    if existing.reason == "HTTP 429" && !reason.is_empty() && reason != "HTTP 429" {
                        existing.reason = reason;
                    }
                    if existing.model_group.is_none() {
                        existing.model_group = model_group;
                    }
                }
                None => {
                    *guard = Some(ProxyQuotaEvent {
                        reason,
                        model_group,
                    });
                }
            }
        }
        self.triggered.store(true, Ordering::SeqCst);
    }

    pub(super) fn is_triggered(&self) -> bool {
        self.triggered.load(Ordering::SeqCst)
    }

    pub(super) fn snapshot(&self) -> Option<ProxyQuotaEvent> {
        self.event.lock().ok().and_then(|guard| guard.clone())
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
    let ca_key = KeyPair::generate().map_err(io::Error::other)?;
    let ca = ca_params.self_signed(&ca_key).map_err(io::Error::other)?;
    let cert_path = dir.join("ca.pem");
    pdd_infra::fs_safe::write_atomic_private(&cert_path, ca.pem().as_bytes(), 0o700, 0o600)
        .map_err(io::Error::other)?;

    let issuer = Issuer::from_params(&ca_params, ca_key);
    let leaf_key = KeyPair::generate().map_err(io::Error::other)?;
    let leaf = CertificateParams::new(GOOGLE_HOSTS.map(String::from).to_vec())
        .and_then(|params| params.signed_by(&leaf_key, &issuer))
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
    quota_signal: Option<ProxyQuotaSignal>,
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
        for name in ["NO_PROXY", "no_proxy"] {
            env.insert(name.into(), String::new());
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
        quota_signal: Option<ProxyQuotaSignal>,
    ) -> io::Result<Self> {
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
            quota_signal,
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
        if matches!(host.as_str(), "play.googleapis.com" | UPDATER) {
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
            if req.method() != Method::POST || req.uri().path() != "/token" {
                return respond(StatusCode::FORBIDDEN);
            }
            let body = serde_json::json!({
                "access_token": PLACEHOLDER, "token_type": "Bearer", "expires_in": 3600,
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
            return response;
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
        // A bodyless GET stays bodyless. Send other bodies as they arrive while
        // peeking at most the first 1 KiB to identify the requested model group.
        let req_prefix: Arc<Mutex<Vec<u8>>> = Arc::new(Mutex::new(Vec::new()));
        let request = if body.is_end_stream() {
            request
        } else {
            let prefix_capture = Arc::clone(&req_prefix);
            let stream = BodyDataStream::new(body).map(move |item| {
                if let Ok(bytes) = &item {
                    if let Ok(mut buf) = prefix_capture.lock() {
                        const MAX_REQ_PREFIX: usize = 1024;
                        if buf.len() < MAX_REQ_PREFIX {
                            let take = (MAX_REQ_PREFIX - buf.len()).min(bytes.len());
                            buf.extend_from_slice(&bytes[..take]);
                        }
                    }
                }
                item
            });
            request.body(reqwest::Body::wrap_stream(stream))
        };
        let Ok(upstream) = request.send().await else {
            return respond(StatusCode::BAD_GATEWAY);
        };
        let req_model_group = req_prefix.lock().ok().and_then(|buf| {
            if buf.is_empty() {
                None
            } else {
                extract_model_group_from_request_prefix(&String::from_utf8_lossy(&buf))
            }
        });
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
            if status == StatusCode::TOO_MANY_REQUESTS {
                if let Some(signal) = self.quota_signal.as_ref() {
                    signal.record("HTTP 429".to_string(), req_model_group);
                }
            }
        }
        let mut headers = filtered_headers(upstream.headers());
        for name in ["authorization", "set-cookie", "alt-svc", "www-authenticate"] {
            headers.remove(name);
        }
        let stream_invalidator = self.invalidate_lease.clone();
        let stream_quota_signal = self.quota_signal.clone();
        let mut rolling = String::new();
        let body_stream = upstream.bytes_stream().map(move |chunk| {
            if let Ok(bytes) = &chunk {
                if stream_invalidator.is_some() || stream_quota_signal.is_some() {
                    if let Some(matched) = stream_chunk_reports_low_credit(&mut rolling, bytes) {
                        if let Some(invalidate) = stream_invalidator.as_ref() {
                            if !already_invalidated.load(Ordering::Relaxed)
                                && !already_invalidated.swap(true, Ordering::SeqCst)
                            {
                                let invalidate = Arc::clone(invalidate);
                                tokio::task::spawn_blocking(move || invalidate());
                            }
                        }
                        if let Some(signal) = stream_quota_signal.as_ref() {
                            let chunk_text = String::from_utf8_lossy(bytes);
                            let detected_group =
                                detect_model_group_in_text(&chunk_text).or(req_model_group);
                            signal.record(matched, detected_group);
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
}

const STREAM_LOW_CREDIT_MARKERS: [&str; 9] = [
    "individual quota reached",
    "your ai credits balance is too low to continue",
    "resource_exhausted",
    "insufficient_quota",
    "quota_exhausted",
    "quota has been exhausted",
    "exceeded your current quota",
    "usage_limit_reached",
    "usage_limit_exceeded",
];

fn stream_chunk_reports_low_credit(rolling: &mut String, chunk: &[u8]) -> Option<String> {
    let text = String::from_utf8_lossy(chunk).to_ascii_lowercase();
    rolling.push_str(&text);
    let matched = STREAM_LOW_CREDIT_MARKERS
        .iter()
        .find(|marker| rolling.contains(**marker))
        .map(|marker| (*marker).to_string());
    const KEEP_TAIL_BYTES: usize = 128;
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
