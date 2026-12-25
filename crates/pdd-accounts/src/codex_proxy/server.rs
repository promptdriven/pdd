// Prompt: prompts/cli/pdd-codex.prompt.md

//! Loopback HTTP/1.1 + WebSocket catalog proxy for one Codex lease.

use super::cache::*;
use super::*;
use crate::wrappers::agy_proxy::{
    buffer_unknown_len_body, classify_upstream_error, format_redacted_reqwest_error,
    is_idempotent_method, sanitize_single_line_detail, should_retry_upstream_send,
    StderrRateLimiter, TrackLocalIo, MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES,
};
use rcgen::{
    BasicConstraints, CertificateParams, DnType, ExtendedKeyUsagePurpose, IsCa, Issuer, KeyPair,
    KeyUsagePurpose,
};
use rustls::pki_types::{PrivateKeyDer, PrivatePkcs8KeyDer};
use tokio_rustls::TlsAcceptor;

const MAX_EXISTING_CA_BUNDLE_BYTES: u64 = 4 * 1024 * 1024;

fn build_loopback_tls(
    runtime_dir: Option<&Path>,
    nonce: &str,
    env: &BTreeMap<String, String>,
) -> io::Result<(TlsAcceptor, PathBuf, Option<tempfile::TempDir>)> {
    let mut ca_params = CertificateParams::default();
    ca_params.is_ca = IsCa::Ca(BasicConstraints::Constrained(0));
    ca_params
        .distinguished_name
        .push(DnType::CommonName, "pdd-codex session CA");
    ca_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
    let ca_key = KeyPair::generate().map_err(io::Error::other)?;
    let ca = ca_params.self_signed(&ca_key).map_err(io::Error::other)?;

    let issuer = Issuer::from_params(&ca_params, ca_key);
    let leaf_key = KeyPair::generate().map_err(io::Error::other)?;
    let mut leaf_params =
        CertificateParams::new(vec!["127.0.0.1".to_string(), "localhost".to_string()])
            .map_err(io::Error::other)?;
    leaf_params
        .distinguished_name
        .push(DnType::CommonName, "pdd-codex session proxy");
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
    // HTTP/1.1 ALPN only so RFC 6455 `Upgrade: websocket` (`wss://`) stays on HTTP/1.1.
    config.alpn_protocols = vec![b"http/1.1".to_vec()];

    let mut pem_bundle = String::new();
    let existing_ca_path = env
        .get("CODEX_CA_CERTIFICATE")
        .or_else(|| env.get("SSL_CERT_FILE"))
        .map(|s| s.trim())
        .filter(|s| !s.is_empty());
    if let Some(existing_path) = existing_ca_path {
        if let Ok(meta) = fs::metadata(existing_path) {
            if meta.is_file() && meta.len() <= MAX_EXISTING_CA_BUNDLE_BYTES {
                if let Ok(existing_pem) = fs::read_to_string(existing_path) {
                    if !existing_pem.trim().is_empty() {
                        pem_bundle.push_str(&existing_pem);
                        if !pem_bundle.ends_with('\n') {
                            pem_bundle.push('\n');
                        }
                    }
                }
            }
        }
    }
    pem_bundle.push_str(&ca.pem());

    let (ca_path, temp_dir) = if let Some(rt_dir) = runtime_dir {
        let short_nonce = &nonce[..nonce.len().min(8)];
        let path = rt_dir
            .join("tmp")
            .join(format!("proxy-ca-{}-{short_nonce}.pem", std::process::id()));
        (path, None)
    } else {
        let dir = tempfile::Builder::new().prefix("pdd-cx-ca-").tempdir()?;
        let path = dir.path().join("ca.pem");
        (path, Some(dir))
    };
    write_atomic_private(&ca_path, pem_bundle.as_bytes(), 0o700, 0o600)
        .map_err(io::Error::other)?;

    Ok((TlsAcceptor::from(Arc::new(config)), ca_path, temp_dir))
}

// ---------------------------------------------------------------------------
// Loopback proxy server (`CodexCatalogProxy`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct CodexCatalogProxyConfig {
    pub upstream_backend_api_url: String,
    pub lease_id: Option<String>,
    pub account_id: Option<String>,
    pub plan_type: Option<String>,
    pub owner_solo_mode: bool,
    pub grant_token: String,
    pub runtime_dir: Option<PathBuf>,
    pub env: BTreeMap<String, String>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct UpstreamProxyEnv {
    pub(super) https_proxy: Option<Url>,
    pub(super) http_proxy: Option<Url>,
    pub(super) no_proxy: String,
}

impl UpstreamProxyEnv {
    pub(super) fn from_env(env: &BTreeMap<String, String>) -> Self {
        let parse_var = |keys: &[&str]| -> Option<Url> {
            keys.iter()
                .find_map(|k| env.get(*k).map(|v| v.trim()).filter(|v| !v.is_empty()))
                .and_then(|raw| Url::parse(raw).ok())
                .filter(|u| matches!(u.scheme(), "http" | "https") && u.host_str().is_some())
        };
        let https_proxy = parse_var(&["HTTPS_PROXY", "https_proxy", "ALL_PROXY", "all_proxy"]);
        let http_proxy = parse_var(&["HTTP_PROXY", "http_proxy", "ALL_PROXY", "all_proxy"]);
        let mut no_proxy_parts = Vec::new();
        for (k, v) in env {
            if k.eq_ignore_ascii_case("no_proxy") {
                for entry in v.split(',').map(str::trim).filter(|s| !s.is_empty()) {
                    no_proxy_parts.push(entry.to_string());
                }
            }
        }
        Self {
            https_proxy,
            http_proxy,
            no_proxy: no_proxy_parts.join(","),
        }
    }

    pub(super) fn proxy_for_url(&self, url: &Url) -> Option<Url> {
        let host = url.host_str()?;
        if is_loopback_host(host) || host_matches_no_proxy(host, &self.no_proxy) {
            return None;
        }
        match url.scheme() {
            "https" => self.https_proxy.clone(),
            "http" => self.http_proxy.clone(),
            _ => None,
        }
    }

    pub(super) fn apply_to_builder(
        &self,
        builder: reqwest::ClientBuilder,
    ) -> reqwest::ClientBuilder {
        if self.https_proxy.is_none() && self.http_proxy.is_none() {
            return builder.no_proxy();
        }
        let cfg = self.clone();
        builder
            .no_proxy()
            .proxy(reqwest::Proxy::custom(move |url| cfg.proxy_for_url(url)))
    }
}

pub(super) fn is_loopback_host(host: &str) -> bool {
    matches!(
        host.trim_matches(['[', ']']).to_ascii_lowercase().as_str(),
        "localhost" | "127.0.0.1" | "::1"
    )
}

pub(super) fn host_matches_no_proxy(host: &str, no_proxy: &str) -> bool {
    let target = host
        .trim_matches(['[', ']'])
        .trim_end_matches('.')
        .to_ascii_lowercase();
    no_proxy
        .split(',')
        .map(str::trim)
        .filter(|e| !e.is_empty())
        .any(|entry| {
            if entry == "*" {
                return true;
            }
            let host_part = match entry.rsplit_once(':') {
                Some((h, p))
                    if !h.contains(':')
                        && !h.starts_with('[')
                        && !p.is_empty()
                        && p.chars().all(|c| c.is_ascii_digit()) =>
                {
                    h
                }
                _ => entry,
            };
            let stripped = host_part
                .to_ascii_lowercase()
                .trim_start_matches('*')
                .trim_start_matches('.')
                .trim_end_matches('.')
                .to_string();
            !stripped.is_empty()
                && (target == stripped
                    || (target.len() > stripped.len()
                        && target.ends_with(&stripped)
                        && target.as_bytes()[target.len() - stripped.len() - 1] == b'.'))
        })
}

#[derive(Clone)]
pub(super) enum LeaderOutcome {
    SharedSafe200 {
        body: Bytes,
        headers: Vec<(String, String)>,
        etag: Option<String>,
    },
    AuthFailed {
        status: StatusCode,
        body: Bytes,
        headers: Vec<(String, String)>,
    },
    ForwardDirectly,
}

pub(super) struct InFlightSlot {
    pub(super) notify: Notify,
    pub(super) outcome: Mutex<Option<LeaderOutcome>>,
}

impl InFlightSlot {
    pub(super) fn new() -> Self {
        Self {
            notify: Notify::new(),
            outcome: Mutex::new(None),
        }
    }

    pub(super) fn finish(&self, outcome: LeaderOutcome) {
        if let Ok(mut guard) = self.outcome.lock() {
            if guard.is_none() {
                *guard = Some(outcome);
            }
        }
        self.notify.notify_waiters();
    }

    pub(super) async fn wait(&self) -> LeaderOutcome {
        loop {
            let notified = self.notify.notified();
            if let Ok(guard) = self.outcome.lock() {
                if let Some(ref outcome) = *guard {
                    return outcome.clone();
                }
            }
            notified.await;
        }
    }
}

pub(super) struct LeaderGuard {
    pub(super) map: Arc<Mutex<HashMap<String, Arc<InFlightSlot>>>>,
    pub(super) key: String,
    pub(super) slot: Arc<InFlightSlot>,
    pub(super) completed: bool,
}

impl LeaderGuard {
    pub(super) fn complete(mut self, outcome: LeaderOutcome) {
        self.completed = true;
        if let Ok(mut map) = self.map.lock() {
            map.remove(&self.key);
        }
        self.slot.finish(outcome);
    }
}

impl Drop for LeaderGuard {
    fn drop(&mut self) {
        if !self.completed {
            if let Ok(mut map) = self.map.lock() {
                map.remove(&self.key);
            }
            self.slot.finish(LeaderOutcome::ForwardDirectly);
        }
    }
}

pub(super) struct ProxyState {
    pub(super) upstream: reqwest::Client,
    pub(super) upstream_ws: reqwest::Client,
    pub(super) upstream_gateway_root: String,
    pub(super) upstream_origin: String,
    pub(super) expected_host: String,
    pub(super) nonce: String,
    pub(super) lease_id: Option<String>,
    pub(super) account_id: Option<String>,
    pub(super) plan_type: Option<String>,
    pub(super) owner_solo_mode: bool,
    pub(super) initial_grant: String,
    pub(super) current_grant: RwLock<String>,
    pub(super) lease_valid: AtomicBool,
    pub(super) runtime_dir: Option<PathBuf>,
    pub(super) cache_dir: Option<PathBuf>,
    pub(super) cached_models_etag: RwLock<Option<String>>,
    pub(super) in_flight: Arc<Mutex<HashMap<String, Arc<InFlightSlot>>>>,
    pub(super) uid: u32,
    pub(super) error_log_limiter: Arc<StderrRateLimiter>,
}

pub struct CodexCatalogProxy {
    pub(super) local_backend_api_url: String,
    pub(super) ca_cert_path: Option<PathBuf>,
    pub(super) _ca_temp_dir: Option<tempfile::TempDir>,
    pub(super) state: Arc<ProxyState>,
    pub(super) shutdown: Option<oneshot::Sender<()>>,
    pub(super) thread: Option<thread::JoinHandle<()>>,
}

impl CodexCatalogProxy {
    pub fn start(cfg: CodexCatalogProxyConfig, stderr: &mut impl Write) -> io::Result<Self> {
        let trimmed_backend = cfg.upstream_backend_api_url.trim().trim_end_matches('/');
        let parsed_backend = Url::parse(trimmed_backend).map_err(|e| {
            io::Error::new(io::ErrorKind::InvalidInput, format!("invalid url: {e}"))
        })?;
        let upstream_origin = parsed_backend
            .origin()
            .ascii_serialization()
            .trim_end_matches('/')
            .to_ascii_lowercase();

        let has_backend_api_suffix = trimmed_backend.len() >= "/backend-api".len()
            && trimmed_backend[trimmed_backend.len() - "/backend-api".len()..]
                .eq_ignore_ascii_case("/backend-api");
        let upstream_gateway_root = if has_backend_api_suffix {
            trimmed_backend[..trimmed_backend.len() - "/backend-api".len()].to_string()
        } else {
            trimmed_backend.to_string()
        };

        let uid = current_uid();
        let candidate_cache_dir = codex_cache_dir_path(&cfg.env);
        let cache_dir =
            match assert_safe_private_dir(&candidate_cache_dir, true, Some(uid), "PDD Codex cache")
            {
                Ok(safe_dir) => Some(safe_dir),
                Err(err) => {
                    let _ = writeln!(
                        stderr,
                        "pdd-codex: disabling catalog cache ({})",
                        redact_secrets(&err, &[])
                    );
                    None
                }
            };

        let proxy_env = UpstreamProxyEnv::from_env(&cfg.env);
        let upstream = proxy_env
            .apply_to_builder(
                reqwest::Client::builder()
                    .no_gzip()
                    .no_brotli()
                    .no_deflate()
                    .redirect(reqwest::redirect::Policy::none())
                    .connect_timeout(UPSTREAM_CONNECT_TIMEOUT)
                    .pool_idle_timeout(Some(Duration::from_secs(30)))
                    .tcp_keepalive(Some(Duration::from_secs(30)))
                    .http2_keep_alive_interval(Some(Duration::from_secs(30)))
                    .http2_keep_alive_timeout(Duration::from_secs(10))
                    .http2_keep_alive_while_idle(false)
                    .retry(reqwest::retry::never()),
            )
            .build()
            .map_err(io::Error::other)?;
        let upstream_ws = proxy_env
            .apply_to_builder(
                reqwest::Client::builder()
                    .http1_only()
                    .no_gzip()
                    .no_brotli()
                    .no_deflate()
                    .redirect(reqwest::redirect::Policy::none())
                    .connect_timeout(UPSTREAM_CONNECT_TIMEOUT)
                    .pool_idle_timeout(Some(Duration::from_secs(30)))
                    .tcp_keepalive(Some(Duration::from_secs(30)))
                    .retry(reqwest::retry::never()),
            )
            .build()
            .map_err(io::Error::other)?;

        let std_listener = std::net::TcpListener::bind((Ipv4Addr::LOCALHOST, 0))?;
        std_listener.set_nonblocking(true)?;
        let addr = std_listener.local_addr()?;

        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()?;
        let listener = {
            let _entered = runtime.enter();
            TcpListener::from_std(std_listener)?
        };

        let nonce = format!("{}{}", Uuid::new_v4().simple(), Uuid::new_v4().simple());
        remember_secret(&nonce);
        remember_secret(&cfg.grant_token);

        let use_tls = parsed_backend.scheme().eq_ignore_ascii_case("https");
        let (tls_acceptor, ca_cert_path, ca_temp_dir) = if use_tls {
            let (acceptor, path, temp_dir) =
                build_loopback_tls(cfg.runtime_dir.as_deref(), &nonce, &cfg.env)?;
            (Some(acceptor), Some(path), temp_dir)
        } else {
            (None, None, None)
        };
        let local_scheme = if use_tls { "https" } else { "http" };
        let local_backend_api_url = if has_backend_api_suffix {
            format!(
                "{local_scheme}://127.0.0.1:{}{PROXY_PREFIX_ROOT}{nonce}/backend-api",
                addr.port()
            )
        } else {
            format!(
                "{local_scheme}://127.0.0.1:{}{PROXY_PREFIX_ROOT}{nonce}",
                addr.port()
            )
        };

        let initial_models_etag = cache_dir.as_ref().and_then(|dir| {
            cfg.account_id
                .as_deref()
                .and_then(|aid| find_cached_models_etag(dir, aid))
        });

        let state = Arc::new(ProxyState {
            upstream,
            upstream_ws,
            upstream_gateway_root,
            upstream_origin,
            expected_host: format!("127.0.0.1:{}", addr.port()),
            nonce,
            lease_id: cfg.lease_id,
            account_id: cfg.account_id,
            plan_type: cfg.plan_type,
            owner_solo_mode: cfg.owner_solo_mode,
            initial_grant: cfg.grant_token.clone(),
            current_grant: RwLock::new(cfg.grant_token),
            lease_valid: AtomicBool::new(true),
            runtime_dir: cfg.runtime_dir,
            cache_dir,
            cached_models_etag: RwLock::new(initial_models_etag),
            in_flight: Arc::new(Mutex::new(HashMap::new())),
            uid,
            error_log_limiter: Arc::new(StderrRateLimiter::new()),
        });

        let (shutdown, mut stop) = oneshot::channel();
        let state_bg = Arc::clone(&state);
        let thread = thread::Builder::new()
            .name("pdd-codex-proxy".into())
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
                            Err(err) => {
                                if Instant::now() >= next_accept_warning {
                                    let _ = writeln!(
                                        io::stderr().lock(),
                                        "pdd-codex: proxy accept failed: {err}"
                                    );
                                    next_accept_warning = Instant::now() + ACCEPT_WARNING_INTERVAL;
                                }
                                tokio::time::sleep(Duration::from_millis(100)).await;
                                continue;
                            }
                        };
                        let state = Arc::clone(&state_bg);
                        let tls = tls_acceptor.clone();
                        tokio::spawn(async move {
                            let svc = service_fn(move |req| {
                                let state = Arc::clone(&state);
                                async move { Ok::<_, Infallible>(state.handle_request(req).await) }
                            });
                            if let Some(acceptor) = tls {
                                let Ok(tls_stream) = acceptor.accept(socket).await else {
                                    return;
                                };
                                let _ = http1::Builder::new()
                                    .timer(TokioTimer::new())
                                    .serve_connection(TokioIo::new(tls_stream), svc)
                                    .with_upgrades()
                                    .await;
                            } else {
                                let _ = http1::Builder::new()
                                    .timer(TokioTimer::new())
                                    .serve_connection(TokioIo::new(socket), svc)
                                    .with_upgrades()
                                    .await;
                            }
                        });
                    }
                });
            })?;

        Ok(Self {
            local_backend_api_url,
            ca_cert_path,
            _ca_temp_dir: ca_temp_dir,
            state,
            shutdown: Some(shutdown),
            thread: Some(thread),
        })
    }

    pub fn local_backend_api_url(&self) -> &str {
        &self.local_backend_api_url
    }

    pub fn ca_cert_path(&self) -> Option<&Path> {
        self.ca_cert_path.as_deref()
    }

    pub fn invalidate_lease_hook(&self) -> Arc<dyn Fn() + Send + Sync> {
        let state = Arc::clone(&self.state);
        Arc::new(move || {
            // Heartbeat invalidation already holds the runtime directory lock and unlinks
            // `lease.json`; never recursively re-acquire the runtime lock here.
            state.mark_lease_invalid_and_purge_cache_sync();
        })
    }
}

impl Drop for CodexCatalogProxy {
    fn drop(&mut self) {
        if let Some(stop) = self.shutdown.take() {
            let _ = stop.send(());
        }
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
        if let Some(ref ca_path) = self.ca_cert_path {
            unlink_quiet(ca_path);
        }
    }
}

pub(super) fn find_cached_models_etag(cache_dir: &Path, account_id: &str) -> Option<String> {
    with_cache_lock(cache_dir, || {
        let entries = fs::read_dir(cache_dir).ok()?;
        let mut best: Option<(i64, String)> = None;
        for ent in entries.flatten() {
            let name = ent.file_name().to_string_lossy().into_owned();
            if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
                continue;
            }
            if let Some(entry) = read_cache_entry_file(&ent.path()) {
                if entry.account_id == account_id && entry.canonical_path == "/codex/models" {
                    let tag = entry.x_models_etag.or(entry.etag);
                    if let Some(t) = tag {
                        if best
                            .as_ref()
                            .is_none_or(|(ts, _)| entry.fetched_at_unix_s >= *ts)
                        {
                            best = Some((entry.fetched_at_unix_s, t));
                        }
                    }
                }
            }
        }
        best.map(|(_, t)| t)
    })
    .flatten()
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

pub(super) fn empty_response(status: StatusCode) -> Response<ProxyBody> {
    let mut resp = Response::new(
        Full::new(Bytes::new())
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *resp.status_mut() = status;
    resp
}

#[cfg(test)]
pub(super) static TEST_CODEX_PROXY_STDERR: Mutex<Option<Vec<String>>> = Mutex::new(None);

fn emit_codex_proxy_stderr(limiter: &StderrRateLimiter, line: &str) {
    if !limiter.allow_now() {
        return;
    }
    #[cfg(test)]
    {
        if let Ok(mut guard) = TEST_CODEX_PROXY_STDERR.lock() {
            if let Some(buf) = guard.as_mut() {
                buf.push(line.to_string());
            }
        }
    }
    let _ = writeln!(io::stderr().lock(), "{line}");
}

fn sanitize_codex_rel_path(rel_path: &str, extra_secrets: &[&str]) -> String {
    let path_only = rel_path.split(['?', '#']).next().unwrap_or("/");
    let clean = sanitize_single_line_detail(path_only, extra_secrets, 120);
    if clean.is_empty() {
        "/".to_string()
    } else {
        clean
    }
}

impl ProxyState {
    fn extra_secret_values(&self) -> (String, String) {
        let current = self
            .current_grant
            .read()
            .map(|g| g.clone())
            .unwrap_or_else(|_| self.initial_grant.clone());
        (self.nonce.clone(), current)
    }

    fn bad_gateway_json_response(
        &self,
        method: &Method,
        rel_path: &str,
        err: &reqwest::Error,
    ) -> Response<ProxyBody> {
        let (kind, _, _) = classify_upstream_error(err);
        let kind_str = kind.as_str();
        let (nonce, grant) = self.extra_secret_values();
        let mut secrets = vec![nonce.as_str(), self.initial_grant.as_str(), grant.as_str()];
        if let Some(ref lid) = self.lease_id {
            if !lid.is_empty() {
                secrets.push(lid.as_str());
            }
        }
        let clean_path = sanitize_codex_rel_path(rel_path, &secrets);
        let detail = format_redacted_reqwest_error(err, &secrets);
        emit_codex_proxy_stderr(
            &self.error_log_limiter,
            &format!(
                "pdd-codex: proxy upstream error ({kind_str}) for {method} {clean_path}: {detail}"
            ),
        );
        let body = Bytes::from(
            serde_json::json!({
                "error": {
                    "code": 502,
                    "status": "BAD_GATEWAY",
                    "message": format!("pdd codex proxy upstream failed ({kind_str}): {detail}"),
                    "pdd_proxy_error": kind_str,
                }
            })
            .to_string(),
        );
        let len = body.len();
        let wire = if *method == Method::HEAD {
            Bytes::new()
        } else {
            body
        };
        let mut resp = Response::new(
            Full::new(wire)
                .map_err(|never| match never {})
                .boxed_unsync(),
        );
        *resp.status_mut() = StatusCode::BAD_GATEWAY;
        resp.headers_mut().insert(
            hyper::header::CONTENT_TYPE,
            hyper::header::HeaderValue::from_static("application/json"),
        );
        if let Ok(cl) = hyper::header::HeaderValue::from_str(&len.to_string()) {
            resp.headers_mut().insert(CONTENT_LENGTH, cl);
        }
        resp
    }

    fn log_stream_error(&self, route_kind: &str, rel_path: &str, detail_raw: &str) {
        let (nonce, grant) = self.extra_secret_values();
        let mut secrets = vec![nonce.as_str(), self.initial_grant.as_str(), grant.as_str()];
        if let Some(ref lid) = self.lease_id {
            if !lid.is_empty() {
                secrets.push(lid.as_str());
            }
        }
        let clean_path = sanitize_codex_rel_path(rel_path, &secrets);
        let detail = sanitize_single_line_detail(detail_raw, &secrets, 240);
        emit_codex_proxy_stderr(
            &self.error_log_limiter,
            &format!(
                "pdd-codex: proxy upstream {route_kind} stream error for {clean_path}: {detail}"
            ),
        );
    }

    fn stream_upstream_response(
        self: &Arc<Self>,
        status: StatusCode,
        up_headers: &HeaderMap,
        upstream: reqwest::Response,
        rel_path: &str,
    ) -> Response<ProxyBody> {
        let mut headers = filtered_hop_by_hop_headers(up_headers, false);
        headers.remove("alt-svc");
        let state = Arc::clone(self);
        let rel = rel_path.to_string();
        let stream = upstream.bytes_stream().map(move |chunk| {
            if let Err(ref err) = chunk {
                let (nonce, grant) = state.extra_secret_values();
                let mut secrets =
                    vec![nonce.as_str(), state.initial_grant.as_str(), grant.as_str()];
                if let Some(ref lid) = state.lease_id {
                    if !lid.is_empty() {
                        secrets.push(lid.as_str());
                    }
                }
                let detail = format_redacted_reqwest_error(err, &secrets);
                state.log_stream_error("response", &rel, &detail);
            }
            chunk.map(Frame::data)
        });
        let mut resp = Response::new(StreamBody::new(stream).boxed_unsync());
        *resp.status_mut() = status;
        *resp.headers_mut() = headers;
        resp
    }
}

pub(super) fn bytes_response(
    status: StatusCode,
    headers: &[(String, String)],
    body: Bytes,
) -> Response<ProxyBody> {
    let mut resp = Response::new(
        Full::new(body.clone())
            .map_err(|never| match never {})
            .boxed_unsync(),
    );
    *resp.status_mut() = status;
    let map = resp.headers_mut();
    for (k, v) in headers {
        if let (Ok(name), Ok(val)) = (
            HeaderName::from_bytes(k.as_bytes()),
            HeaderValue::from_str(v),
        ) {
            map.insert(name, val);
        }
    }
    if status != StatusCode::NOT_MODIFIED && status != StatusCode::NO_CONTENT {
        if let Ok(cl) = HeaderValue::from_str(&body.len().to_string()) {
            map.insert(CONTENT_LENGTH, cl);
        }
    }
    resp
}

pub(super) fn filtered_hop_by_hop_headers(source: &HeaderMap, preserve_upgrade: bool) -> HeaderMap {
    let mut headers = source.clone();
    if !preserve_upgrade {
        for value in source.get_all(CONNECTION) {
            if let Ok(text) = value.to_str() {
                for name in text.split(',') {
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
    } else {
        for name in [
            "keep-alive",
            "proxy-connection",
            "proxy-authenticate",
            "proxy-authorization",
            "te",
            "trailer",
            "transfer-encoding",
        ] {
            headers.remove(name);
        }
    }
    headers
}

pub(super) fn extract_incoming_grant(headers: &HeaderMap) -> Option<String> {
    let auth_values: Vec<&HeaderValue> = headers.get_all(AUTHORIZATION).iter().collect();
    if !auth_values.is_empty() {
        if auth_values.len() > 1 {
            return None;
        }
        let raw = auth_values[0].to_str().ok()?;
        let mut parts = raw.split_whitespace();
        let scheme = parts.next()?;
        let token = parts.next()?;
        if parts.next().is_some() || !scheme.eq_ignore_ascii_case("bearer") {
            return None;
        }
        return Some(token.to_string());
    }
    let legacy_values: Vec<&HeaderValue> = headers.get_all("x-pdd-gateway-grant").iter().collect();
    if legacy_values.len() == 1 {
        let tok = legacy_values[0].to_str().ok()?.trim();
        if !tok.is_empty() {
            return Some(tok.to_string());
        }
    }
    None
}

pub(super) fn has_exact_loopback_host(headers: &HeaderMap, expected_host: &str) -> bool {
    let values: Vec<&HeaderValue> = headers.get_all(HOST).iter().collect();
    if values.len() != 1 {
        return false;
    }
    values[0]
        .to_str()
        .ok()
        .is_some_and(|v| v.eq_ignore_ascii_case(expected_host))
}

pub(super) fn has_upgrade_header(headers: &HeaderMap) -> bool {
    if headers.contains_key(UPGRADE) {
        return true;
    }
    headers.get_all(CONNECTION).iter().any(|v| {
        v.to_str().ok().is_some_and(|s| {
            s.split(',')
                .any(|tok| tok.trim().eq_ignore_ascii_case("upgrade"))
        })
    })
}

pub(super) fn is_websocket_upgrade_handshake(
    method: &Method,
    headers: &HeaderMap,
    has_req_body: bool,
) -> bool {
    if *method != Method::GET || has_req_body {
        return false;
    }
    let conn_upgrade = headers.get_all(CONNECTION).iter().any(|v| {
        v.to_str().ok().is_some_and(|s| {
            s.split(',')
                .any(|tok| tok.trim().eq_ignore_ascii_case("upgrade"))
        })
    });
    let upgrade_ws = headers.get_all(UPGRADE).iter().any(|v| {
        v.to_str().ok().is_some_and(|s| {
            s.split(',')
                .any(|tok| tok.trim().eq_ignore_ascii_case("websocket"))
        })
    });
    conn_upgrade && upgrade_ws
}

pub(super) fn has_disallowed_cache_headers(headers: &HeaderMap) -> bool {
    for name in headers.keys() {
        let lower = name.as_str().to_ascii_lowercase();
        if matches!(lower.as_str(), "range" | "cookie" | "transfer-encoding") {
            return true;
        }
        if lower.starts_with("if-") && lower != "if-none-match" {
            return true;
        }
    }
    false
}

pub(super) fn header_str(headers: &HeaderMap, name: &str) -> Option<String> {
    headers
        .get(name)
        .and_then(|v| v.to_str().ok())
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
}

pub(super) fn is_private_0600_regular_file(path: &Path, uid: u32) -> bool {
    let Ok(meta) = fs::symlink_metadata(path) else {
        return false;
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return false;
    }
    if metadata_uid(&meta) != uid {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if (meta.permissions().mode() & 0o777) != 0o600 {
            return false;
        }
    }
    true
}

impl ProxyState {
    /// Upstream `401`/`403` ends any warm-lease grace window for the bound lease.
    fn clear_bound_warm_lease_sync(&self) {
        let (Some(ref rt_dir), Some(ref bound_lid)) = (&self.runtime_dir, &self.lease_id) else {
            return;
        };
        let lease_path = rt_dir.join("lease.json");
        let opts = DirectoryLockOptions::standard("lock", "lock_timeout", "PDD Codex runtime");
        let _ = with_directory_lock(rt_dir, &opts, || {
            let matches = read_safe_json_regular_file(&lease_path, Some(self.uid))
                .and_then(|m| {
                    m.get("lease_id")
                        .and_then(Value::as_str)
                        .map(|s| s == bound_lid.as_str())
                })
                .unwrap_or(false);
            if matches {
                unlink_quiet(&lease_path);
            }
            Ok(())
        });
    }

    pub(super) fn mark_lease_invalid_and_purge_cache_sync(&self) {
        self.lease_valid.store(false, Ordering::SeqCst);
        if let (Some(ref cache_dir), Some(ref account_id)) = (&self.cache_dir, &self.account_id) {
            purge_account_in_dir(cache_dir, account_id);
        }
    }

    pub(super) fn invalidate_and_purge_detached(self: &Arc<Self>) {
        // Flip `lease_valid` synchronously so subsequent requests bypass cache immediately,
        // purge disk cache first (no lock dependency), and detach warm-lease unlink off the
        // upstream 401/403 response path.
        self.lease_valid.store(false, Ordering::SeqCst);
        let state = Arc::clone(self);
        drop(tokio::task::spawn_blocking(move || {
            if let (Some(ref cache_dir), Some(ref account_id)) =
                (&state.cache_dir, &state.account_id)
            {
                purge_account_in_dir(cache_dir, account_id);
            }
            state.clear_bound_warm_lease_sync();
        }));
    }

    pub(super) async fn purge_plugins_async(self: &Arc<Self>) {
        if let (Some(cache_dir), Some(account_id)) =
            (self.cache_dir.clone(), self.account_id.clone())
        {
            let _ = tokio::task::spawn_blocking(move || {
                purge_plugins_in_dir(&cache_dir, &account_id);
            })
            .await;
        }
    }

    pub(super) async fn mark_models_stale_async(self: &Arc<Self>) {
        if let (Some(cache_dir), Some(account_id)) =
            (self.cache_dir.clone(), self.account_id.clone())
        {
            let _ = tokio::task::spawn_blocking(move || {
                mark_models_stale_in_dir(&cache_dir, &account_id);
            })
            .await;
        }
    }

    pub(super) fn verify_and_strip_nonce<'a>(&self, req_path: &'a str) -> Option<&'a str> {
        let rest = req_path.strip_prefix(PROXY_PREFIX_ROOT)?;
        let (candidate_nonce, tail) = match rest.split_once('/') {
            Some((n, t)) => (n, format!("/{t}")),
            None => (rest, "/".to_string()),
        };
        let _ = tail;
        if !constant_time_eq(candidate_nonce.as_bytes(), self.nonce.as_bytes()) {
            return None;
        }
        let after_nonce = &rest[candidate_nonce.len()..];
        if after_nonce.is_empty() {
            Some("/")
        } else if after_nonce.starts_with('/') {
            Some(after_nonce)
        } else {
            None
        }
    }

    pub(super) fn verify_runtime_lease_binding(&self) -> bool {
        if !self.lease_valid.load(Ordering::SeqCst) {
            return false;
        }
        let Some(ref rt_dir) = self.runtime_dir else {
            return true;
        };
        let (Some(ref bound_lid), Some(ref bound_aid)) = (&self.lease_id, &self.account_id) else {
            return true;
        };
        let lease_path = rt_dir.join("lease.json");
        let Some(meta) = read_safe_json_regular_file(&lease_path, Some(self.uid)) else {
            self.lease_valid.store(false, Ordering::SeqCst);
            return false;
        };
        let same_lease = meta.get("invalidated").and_then(Value::as_bool) != Some(true)
            && meta.get("lease_id").and_then(Value::as_str) == Some(bound_lid.as_str())
            && meta.get("account_id").and_then(Value::as_str) == Some(bound_aid.as_str());
        if !same_lease {
            self.lease_valid.store(false, Ordering::SeqCst);
        }
        same_lease
    }

    pub(super) fn verify_incoming_grant(&self, incoming: Option<&str>) -> bool {
        let Some(token) = incoming else {
            return false;
        };
        if constant_time_eq(token.as_bytes(), self.initial_grant.as_bytes()) {
            return true;
        }
        if let Ok(guard) = self.current_grant.read() {
            if constant_time_eq(token.as_bytes(), guard.as_bytes()) {
                return true;
            }
        }
        // Check if native Codex refreshed `0600` runtime auth.json for the SAME lease_id + account_id.
        if !self.verify_runtime_lease_binding() {
            return false;
        }
        let Some(ref rt_dir) = self.runtime_dir else {
            return false;
        };
        let auth_path = rt_dir.join("auth.json");
        if !is_private_0600_regular_file(&auth_path, self.uid) {
            return false;
        }
        let Some(auth_obj) = read_safe_json_regular_file(&auth_path, Some(self.uid)) else {
            return false;
        };
        let Some(refreshed) = auth_obj
            .get("tokens")
            .and_then(|t| t.get("access_token"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| s.starts_with("pddg_"))
        else {
            return false;
        };
        if constant_time_eq(token.as_bytes(), refreshed.as_bytes()) {
            remember_secret(refreshed);
            if let Ok(mut guard) = self.current_grant.write() {
                *guard = refreshed.to_string();
            }
            return true;
        }
        false
    }

    pub(super) fn build_upstream_url(&self, rel_path: &str, query: Option<&str>) -> Option<Url> {
        if !rel_path.starts_with('/') || contains_ascii_control(rel_path) || rel_path.contains('\\')
        {
            return None;
        }
        if let Some(decoded) = decode_percent_strict(rel_path) {
            if contains_ascii_control(&decoded)
                || decoded.contains('\\')
                || decoded.split('/').any(|s| s == ".." || s == ".")
            {
                return None;
            }
        }
        let base = self.upstream_gateway_root.trim_end_matches('/');
        let full = match query.filter(|q| !q.is_empty()) {
            Some(q) => format!("{base}{rel_path}?{q}"),
            None => format!("{base}{rel_path}"),
        };
        let parsed = Url::parse(&full).ok()?;
        let parsed_origin = parsed
            .origin()
            .ascii_serialization()
            .trim_end_matches('/')
            .to_ascii_lowercase();
        if parsed_origin != self.upstream_origin || parsed.fragment().is_some() {
            return None;
        }
        if !parsed.as_str().starts_with(base) {
            return None;
        }
        Some(parsed)
    }

    pub(super) async fn inspect_passthrough_response_headers(
        self: &Arc<Self>,
        status: StatusCode,
        headers: &HeaderMap,
    ) {
        let upstream_x_models_etag = header_str(headers, "x-models-etag");
        let cached_models_etag = self.cached_models_etag.read().ok().and_then(|g| g.clone());
        let status_u16 = status.as_u16();
        let eval_status = if status == StatusCode::SWITCHING_PROTOCOLS {
            // Inspect pre-101 WebSocket upgrade X-Models-Etag drift through the same predicate.
            200
        } else {
            status_u16
        };
        let decision = apply_codex_catalog_response(&ApplyCodexCatalogResponseInput {
            upstream_status: eval_status,
            cache_eligible: false,
            has_cached_entry: false,
            client_sent_if_none_match: false,
            client_if_none_match_matches_cached: false,
            is_streaming: false,
            is_json_content_type: false,
            body_bytes: None,
            has_error_field: false,
            has_valid_shape: false,
            has_signed_download_urls: false,
            has_secret_content: false,
            upstream_x_models_etag,
            cached_models_etag,
        });
        if decision.purge_account_cache {
            self.invalidate_and_purge_detached();
        } else if decision.mark_models_stale {
            self.mark_models_stale_async().await;
        }
    }

    pub(super) async fn handle_request(
        self: Arc<Self>,
        mut req: Request<Incoming>,
    ) -> Response<ProxyBody> {
        let req_path = req.uri().path().to_string();
        let req_query = req.uri().query().map(String::from);
        let stripped_path = self.verify_and_strip_nonce(&req_path).map(String::from);
        let proxy_nonce_valid = stripped_path.is_some();
        let host_is_loopback = has_exact_loopback_host(req.headers(), &self.expected_host);
        let has_origin_header = req.headers().contains_key("origin");
        let incoming_grant = extract_incoming_grant(req.headers());
        let bearer_grant_valid = self.verify_incoming_grant(incoming_grant.as_deref());

        if !proxy_nonce_valid || !bearer_grant_valid || !host_is_loopback || has_origin_header {
            return empty_response(StatusCode::FORBIDDEN);
        }

        let rel_path = stripped_path.unwrap_or_else(|| "/".to_string());
        let has_req_body = !req.body().is_end_stream()
            || req
                .headers()
                .get(CONTENT_LENGTH)
                .and_then(|v| v.to_str().ok())
                .and_then(|s| s.trim().parse::<u64>().ok())
                .is_some_and(|n| n > 0)
            || req.headers().contains_key("transfer-encoding");
        let upgrade = has_upgrade_header(req.headers());
        if is_websocket_upgrade_handshake(req.method(), req.headers(), has_req_body) {
            return self
                .handle_websocket_upgrade(&mut req, &rel_path, req_query.as_deref())
                .await;
        }

        let lease_valid = self.verify_runtime_lease_binding();
        let cache_enabled = self.cache_dir.is_some();
        let disallowed_hdrs = has_disallowed_cache_headers(req.headers());
        let client_if_none_match = header_str(req.headers(), "if-none-match");
        let client_version = header_str(req.headers(), "version");
        let openai_beta = header_str(req.headers(), "openai-beta");
        let now_unix_s = now_epoch_ms() / 1000;

        let mut plan_input = PlanCodexCatalogRequestInput {
            method: req.method().as_str().to_string(),
            path: rel_path.clone(),
            query: req_query.clone(),
            account_id: self.account_id.clone(),
            plan_type: self.plan_type.clone(),
            owner_solo_mode: self.owner_solo_mode,
            gateway_origin: self.upstream_origin.clone(),
            client_version,
            openai_beta,
            proxy_nonce_valid: true,
            bearer_grant_valid: true,
            host_is_loopback: true,
            has_origin_header: false,
            lease_valid,
            cache_enabled,
            has_request_body: has_req_body,
            has_upgrade_header: upgrade,
            has_disallowed_request_headers: disallowed_hdrs,
            client_if_none_match: client_if_none_match.clone(),
            force_revalidate: false,
            in_flight_match: false,
            now_unix_s,
            cached_entry: None,
        };

        let initial_plan = plan_codex_catalog_request(&plan_input);
        if initial_plan.action == "reject_unauthenticated" {
            return empty_response(StatusCode::FORBIDDEN);
        }
        if initial_plan.purge_plugins_cache {
            self.purge_plugins_async().await;
            let resp = self
                .forward_passthrough(req, &rel_path, req_query.as_deref())
                .await;
            self.purge_plugins_async().await;
            return resp;
        }
        if !initial_plan.cache_eligible {
            return self
                .forward_passthrough(req, &rel_path, req_query.as_deref())
                .await;
        }

        let Some(cache_key) = initial_plan.cache_key.clone() else {
            return self
                .forward_passthrough(req, &rel_path, req_query.as_deref())
                .await;
        };
        let Some(canonical_path) = initial_plan.canonical_path.clone() else {
            return self
                .forward_passthrough(req, &rel_path, req_query.as_deref())
                .await;
        };
        let (Some(cache_dir), Some(account_id)) = (self.cache_dir.clone(), self.account_id.clone())
        else {
            return self
                .forward_passthrough(req, &rel_path, req_query.as_deref())
                .await;
        };

        // Read existing disk cache entry + epoch snapshot.
        let (disk_entry, epoch_snapshot) = {
            let dir = cache_dir.clone();
            let aid = account_id.clone();
            let ck = cache_key.clone();
            tokio::task::spawn_blocking(move || read_entry_and_epoch(&dir, &aid, &ck))
                .await
                .unwrap_or((None, EpochSnapshot::default()))
        };

        if let Some(ref entry) = disk_entry {
            if canonical_path == "/codex/models" {
                if let Some(tag) = entry.x_models_etag.clone().or_else(|| entry.etag.clone()) {
                    if let Ok(mut g) = self.cached_models_etag.write() {
                        *g = Some(tag);
                    }
                }
            }
        }

        plan_input.cached_entry = disk_entry.as_ref().map(DiskCacheEntry::to_meta);
        let plan_with_disk = plan_codex_catalog_request(&plan_input);

        match plan_with_disk.action.as_str() {
            "serve_fresh_304" => {
                if let Some(entry) = disk_entry {
                    let dir = cache_dir.clone();
                    let ck = cache_key.clone();
                    let _ = tokio::task::spawn_blocking(move || {
                        touch_entry_accessed(&dir, &ck, now_unix_s);
                    })
                    .await;
                    if !self.lease_valid.load(Ordering::SeqCst) {
                        return self
                            .forward_passthrough(req, &rel_path, req_query.as_deref())
                            .await;
                    }
                    let mut hdrs = Vec::new();
                    if let Some(etag) = entry.etag {
                        hdrs.push(("etag".to_string(), etag));
                    }
                    if let Some(xme) = entry.x_models_etag {
                        hdrs.push(("x-models-etag".to_string(), xme));
                    }
                    if let Some(lm) = entry.last_modified {
                        hdrs.push(("last-modified".to_string(), lm));
                    }
                    return bytes_response(StatusCode::NOT_MODIFIED, &hdrs, Bytes::new());
                }
            }
            "serve_fresh_cache" => {
                if let Some(entry) = disk_entry {
                    let dir = cache_dir.clone();
                    let ck = cache_key.clone();
                    let _ = tokio::task::spawn_blocking(move || {
                        touch_entry_accessed(&dir, &ck, now_unix_s);
                    })
                    .await;
                    if !self.lease_valid.load(Ordering::SeqCst) {
                        return self
                            .forward_passthrough(req, &rel_path, req_query.as_deref())
                            .await;
                    }
                    let hdrs = entry.safe_headers();
                    return bytes_response(
                        StatusCode::OK,
                        &hdrs,
                        Bytes::from(entry.body_utf8.into_bytes()),
                    );
                }
            }
            _ => {}
        }

        // Singleflight acquire: either become leader or wait for an existing leader.
        let leader_or_waiter = {
            let mut map = self.in_flight.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(existing) = map.get(&cache_key) {
                Err(Arc::clone(existing))
            } else {
                let slot = Arc::new(InFlightSlot::new());
                map.insert(cache_key.clone(), Arc::clone(&slot));
                Ok(LeaderGuard {
                    map: Arc::clone(&self.in_flight),
                    key: cache_key.clone(),
                    slot,
                    completed: false,
                })
            }
        };

        let leader_guard = match leader_or_waiter {
            Ok(guard) => guard,
            Err(waiter_slot) => match waiter_slot.wait().await {
                LeaderOutcome::SharedSafe200 {
                    body,
                    headers,
                    etag,
                } => {
                    if !self.lease_valid.load(Ordering::SeqCst) {
                        return self
                            .forward_passthrough(req, &rel_path, req_query.as_deref())
                            .await;
                    }
                    if if_none_match_weak_matches(client_if_none_match.as_deref(), etag.as_deref())
                    {
                        let hdrs: Vec<(String, String)> = headers
                            .into_iter()
                            .filter(|(k, _)| {
                                matches!(k.as_str(), "etag" | "x-models-etag" | "last-modified")
                            })
                            .collect();
                        return bytes_response(StatusCode::NOT_MODIFIED, &hdrs, Bytes::new());
                    }
                    return bytes_response(StatusCode::OK, &headers, body);
                }
                LeaderOutcome::AuthFailed {
                    status,
                    body,
                    headers,
                } => {
                    return bytes_response(status, &headers, body);
                }
                LeaderOutcome::ForwardDirectly => {
                    return self
                        .forward_passthrough(req, &rel_path, req_query.as_deref())
                        .await;
                }
            },
        };

        // We are the singleflight leader: execute upstream catalog fetch or conditional revalidation.
        self.execute_catalog_leader(
            req,
            &rel_path,
            req_query.as_deref(),
            &canonical_path,
            &cache_key,
            &account_id,
            &cache_dir,
            disk_entry,
            epoch_snapshot,
            plan_with_disk.upstream_if_none_match.as_deref(),
            client_if_none_match.as_deref(),
            leader_guard,
        )
        .await
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) async fn execute_catalog_leader(
        self: &Arc<Self>,
        req: Request<Incoming>,
        rel_path: &str,
        req_query: Option<&str>,
        canonical_path: &str,
        cache_key: &str,
        account_id: &str,
        cache_dir: &Path,
        disk_entry: Option<DiskCacheEntry>,
        epoch_snapshot: EpochSnapshot,
        upstream_if_none_match: Option<&str>,
        client_if_none_match: Option<&str>,
        leader_guard: LeaderGuard,
    ) -> Response<ProxyBody> {
        let Some(url) = self.build_upstream_url(rel_path, req_query) else {
            leader_guard.complete(LeaderOutcome::ForwardDirectly);
            return empty_response(StatusCode::BAD_REQUEST);
        };
        let (parts, _body) = req.into_parts();
        let mut req_headers = filtered_hop_by_hop_headers(&parts.headers, false);
        req_headers.remove(HOST);
        req_headers.remove(IF_NONE_MATCH);
        req_headers.insert(ACCEPT_ENCODING, HeaderValue::from_static("gzip"));
        if let Some(inm) = upstream_if_none_match {
            if let Ok(val) = HeaderValue::from_str(inm) {
                req_headers.insert(IF_NONE_MATCH, val);
            }
        }

        let mut transport_retries_used = 0u8;
        let upstream = loop {
            match self
                .upstream
                .request(Method::GET, url.clone())
                .headers(req_headers.clone())
                .send()
                .await
            {
                Ok(resp) => break resp,
                Err(err) => {
                    if transport_retries_used == 0 && should_retry_upstream_send(&err, true, true) {
                        transport_retries_used += 1;
                        continue;
                    }
                    leader_guard.complete(LeaderOutcome::ForwardDirectly);
                    return self.bad_gateway_json_response(&Method::GET, rel_path, &err);
                }
            }
        };

        let status = upstream.status();
        let status_u16 = status.as_u16();
        let up_headers = upstream.headers().clone();

        // Handle 401/403 immediately without blocking response delivery on runtime lock I/O.
        if matches!(status_u16, 401 | 403) {
            self.invalidate_and_purge_detached();
            let body = match upstream.bytes().await {
                Ok(bytes) => bytes,
                Err(err) => {
                    leader_guard.complete(LeaderOutcome::ForwardDirectly);
                    return self.bad_gateway_json_response(&Method::GET, rel_path, &err);
                }
            };
            let resp_headers =
                header_map_to_pairs(&filtered_hop_by_hop_headers(&up_headers, false));
            leader_guard.complete(LeaderOutcome::AuthFailed {
                status,
                body: body.clone(),
                headers: resp_headers.clone(),
            });
            return bytes_response(status, &resp_headers, body);
        }

        // Handle 304 Not Modified conditional revalidation.
        if status == StatusCode::NOT_MODIFIED && upstream_if_none_match.is_some() {
            let now_unix_s = now_epoch_ms() / 1000;
            let new_etag = header_str(&up_headers, "etag");
            let new_x_models_etag = header_str(&up_headers, "x-models-etag");
            let new_last_modified = header_str(&up_headers, "last-modified");

            let refreshed = if self.lease_valid.load(Ordering::SeqCst) {
                let dir = cache_dir.to_path_buf();
                let aid = account_id.to_string();
                let cp = canonical_path.to_string();
                let ck = cache_key.to_string();
                let ne = new_etag.clone();
                let nx = new_x_models_etag.clone();
                let nl = new_last_modified.clone();
                tokio::task::spawn_blocking(move || {
                    refresh_entry_on_304_if_epoch_unchanged(
                        &dir,
                        &aid,
                        &cp,
                        &ck,
                        epoch_snapshot,
                        now_unix_s,
                        ne.as_deref(),
                        nx.as_deref(),
                        nl.as_deref(),
                    )
                })
                .await
                .ok()
                .flatten()
                .filter(|_| self.lease_valid.load(Ordering::SeqCst))
            } else {
                None
            };

            if let Some(entry) = refreshed {
                if canonical_path == "/codex/models" {
                    if let Some(tag) = entry.x_models_etag.clone().or_else(|| entry.etag.clone()) {
                        if let Ok(mut g) = self.cached_models_etag.write() {
                            *g = Some(tag);
                        }
                    }
                }
                let client_sent_inm = client_if_none_match.is_some();
                let client_matches =
                    if_none_match_weak_matches(client_if_none_match, entry.etag.as_deref());
                let decision = apply_codex_catalog_response(&ApplyCodexCatalogResponseInput {
                    upstream_status: 304,
                    cache_eligible: true,
                    has_cached_entry: true,
                    client_sent_if_none_match: client_sent_inm,
                    client_if_none_match_matches_cached: client_matches,
                    is_streaming: false,
                    is_json_content_type: true,
                    body_bytes: Some(entry.body_utf8.len() as i64),
                    has_error_field: false,
                    has_valid_shape: true,
                    has_signed_download_urls: false,
                    has_secret_content: false,
                    upstream_x_models_etag: new_x_models_etag,
                    cached_models_etag: None,
                });
                let safe_hdrs = entry.safe_headers();
                let body_bytes = Bytes::from(entry.body_utf8.into_bytes());
                leader_guard.complete(LeaderOutcome::SharedSafe200 {
                    body: body_bytes.clone(),
                    headers: safe_hdrs.clone(),
                    etag: entry.etag.clone(),
                });
                if decision.client_status == 304 {
                    let hdrs_304: Vec<(String, String)> = safe_hdrs
                        .into_iter()
                        .filter(|(k, _)| {
                            matches!(k.as_str(), "etag" | "x-models-etag" | "last-modified")
                        })
                        .collect();
                    return bytes_response(StatusCode::NOT_MODIFIED, &hdrs_304, Bytes::new());
                }
                return bytes_response(StatusCode::OK, &safe_hdrs, body_bytes);
            }

            // Cached body was purged mid-flight: perform ONE fresh uncached origin GET without If-None-Match.
            req_headers.remove(IF_NONE_MATCH);
            req_headers.remove(ACCEPT_ENCODING);
            if let Some(orig_ae) = parts.headers.get(ACCEPT_ENCODING) {
                req_headers.insert(ACCEPT_ENCODING, orig_ae.clone());
            }
            leader_guard.complete(LeaderOutcome::ForwardDirectly);
            let fresh_up = loop {
                match self
                    .upstream
                    .request(Method::GET, url.clone())
                    .headers(req_headers.clone())
                    .send()
                    .await
                {
                    Ok(resp) => break resp,
                    Err(err) => {
                        if transport_retries_used == 0
                            && should_retry_upstream_send(&err, true, true)
                        {
                            transport_retries_used += 1;
                            continue;
                        }
                        return self.bad_gateway_json_response(&Method::GET, rel_path, &err);
                    }
                }
            };
            let fresh_status = fresh_up.status();
            let fresh_headers = fresh_up.headers().clone();
            self.inspect_passthrough_response_headers(fresh_status, &fresh_headers)
                .await;
            return self.stream_upstream_response(fresh_status, &fresh_headers, fresh_up, rel_path);
        }

        // Non-200 status (429, 5xx, etc.): pass straight through.
        if status != StatusCode::OK {
            self.inspect_passthrough_response_headers(status, &up_headers)
                .await;
            leader_guard.complete(LeaderOutcome::ForwardDirectly);
            return self.stream_upstream_response(status, &up_headers, upstream, rel_path);
        }

        // Inspect streaming / content-type / content-encoding before buffering.
        let ct_str = header_str(&up_headers, "content-type");
        let ce_str = header_str(&up_headers, "content-encoding").map(|s| s.to_ascii_lowercase());
        let is_gzip = matches!(ce_str.as_deref(), Some("gzip" | "x-gzip"));
        let is_plain = ce_str.is_none() || ce_str.as_deref() == Some("identity");
        let is_streaming = is_streaming_content_type(ct_str.as_deref());
        let is_json = is_json_content_type(ct_str.as_deref());

        if is_streaming || !is_json || (!is_gzip && !is_plain) {
            self.inspect_passthrough_response_headers(status, &up_headers)
                .await;
            leader_guard.complete(LeaderOutcome::ForwardDirectly);
            return self.stream_upstream_response(status, &up_headers, upstream, rel_path);
        }

        // Bounded read up to MAX_CACHE_ENTRY_BYTES + 1 so oversized payloads stream untouched.
        let mut raw_buf = Vec::new();
        let mut overflow = false;
        let mut stream = upstream.bytes_stream();
        while let Some(chunk_res) = stream.next().await {
            let chunk = match chunk_res {
                Ok(c) => c,
                Err(err) => {
                    leader_guard.complete(LeaderOutcome::ForwardDirectly);
                    return self.bad_gateway_json_response(&Method::GET, rel_path, &err);
                }
            };
            raw_buf.extend_from_slice(&chunk);
            if raw_buf.len() > MAX_CACHE_ENTRY_BYTES {
                overflow = true;
                break;
            }
        }

        if overflow {
            leader_guard.complete(LeaderOutcome::ForwardDirectly);
            let prefix = Bytes::from(raw_buf);
            let state = Arc::clone(self);
            let rel = rel_path.to_string();
            let chained = futures_util::stream::once(async move { Ok(Frame::data(prefix)) }).chain(
                stream.map(move |c| {
                    if let Err(ref err) = c {
                        let (nonce, grant) = state.extra_secret_values();
                        let mut secrets =
                            vec![nonce.as_str(), state.initial_grant.as_str(), grant.as_str()];
                        if let Some(ref lid) = state.lease_id {
                            if !lid.is_empty() {
                                secrets.push(lid.as_str());
                            }
                        }
                        let detail = format_redacted_reqwest_error(err, &secrets);
                        state.log_stream_error("overflow", &rel, &detail);
                    }
                    c.map(Frame::data)
                }),
            );
            let mut resp = Response::new(StreamBody::new(chained).boxed_unsync());
            *resp.status_mut() = status;
            *resp.headers_mut() = filtered_hop_by_hop_headers(&up_headers, false);
            return resp;
        }

        // Decompress gzip under strict 2 MiB decoded cap; fall back to raw passthrough on error/overflow.
        let decoded_bytes = if is_gzip {
            match gunzip_bounded(&raw_buf, MAX_CACHE_ENTRY_BYTES) {
                Some(b) => b,
                None => {
                    leader_guard.complete(LeaderOutcome::ForwardDirectly);
                    let raw_headers =
                        header_map_to_pairs(&filtered_hop_by_hop_headers(&up_headers, false));
                    return bytes_response(status, &raw_headers, Bytes::from(raw_buf));
                }
            }
        } else {
            raw_buf.clone()
        };

        let decoded_utf8 = String::from_utf8(decoded_bytes.clone()).ok();
        let parsed_json = decoded_utf8
            .as_deref()
            .and_then(|s| serde_json::from_str::<Value>(s).ok());

        let etag = header_str(&up_headers, "etag");
        let x_models_etag = header_str(&up_headers, "x-models-etag");
        let last_modified = header_str(&up_headers, "last-modified");
        let safe_ct = ct_str.unwrap_or_else(|| "application/json".to_string());

        let mut safe_headers = vec![("content-type".to_string(), safe_ct.clone())];
        if let Some(ref e) = etag {
            safe_headers.push(("etag".to_string(), e.clone()));
        }
        if let Some(ref x) = x_models_etag {
            safe_headers.push(("x-models-etag".to_string(), x.clone()));
        }
        if let Some(ref lm) = last_modified {
            safe_headers.push(("last-modified".to_string(), lm.clone()));
        }

        let (err_field, valid_shape, signed_urls, secret_content) = match parsed_json.as_ref() {
            Some(val) => (
                has_error_field(val),
                has_valid_catalog_shape(canonical_path, val),
                has_signed_download_urls(val),
                has_secret_content(val, &safe_headers),
            ),
            None => (false, false, false, false),
        };

        let cached_models_etag = self.cached_models_etag.read().ok().and_then(|g| g.clone());
        let decision = apply_codex_catalog_response(&ApplyCodexCatalogResponseInput {
            upstream_status: 200,
            cache_eligible: true,
            has_cached_entry: disk_entry.is_some(),
            client_sent_if_none_match: client_if_none_match.is_some(),
            client_if_none_match_matches_cached: false,
            is_streaming: false,
            is_json_content_type: true,
            body_bytes: Some(decoded_bytes.len() as i64),
            has_error_field: err_field,
            has_valid_shape: valid_shape,
            has_signed_download_urls: signed_urls,
            has_secret_content: secret_content,
            upstream_x_models_etag: x_models_etag.clone(),
            cached_models_etag,
        });

        if decision.store_cache {
            if let Some(body_utf8) = decoded_utf8 {
                let now_unix_s = now_epoch_ms() / 1000;
                let entry = DiskCacheEntry {
                    cache_key: cache_key.to_string(),
                    account_id: account_id.to_string(),
                    canonical_path: canonical_path.to_string(),
                    etag: etag.clone(),
                    x_models_etag: x_models_etag.clone(),
                    last_modified,
                    content_type: safe_ct,
                    fetched_at_unix_s: now_unix_s,
                    last_accessed_unix_s: now_unix_s,
                    stale: false,
                    body_utf8: body_utf8.clone(),
                };
                let dir = cache_dir.to_path_buf();
                let entry_for_write = entry.clone();
                let _ = tokio::task::spawn_blocking(move || {
                    store_entry_if_epoch_unchanged(&dir, &entry_for_write, epoch_snapshot)
                })
                .await;

                if canonical_path == "/codex/models" {
                    if let Some(tag) = x_models_etag.or_else(|| etag.clone()) {
                        if let Ok(mut g) = self.cached_models_etag.write() {
                            *g = Some(tag);
                        }
                    }
                }

                let body_out = Bytes::from(body_utf8.into_bytes());
                leader_guard.complete(LeaderOutcome::SharedSafe200 {
                    body: body_out.clone(),
                    headers: safe_headers.clone(),
                    etag: etag.clone(),
                });
                if if_none_match_weak_matches(client_if_none_match, etag.as_deref()) {
                    let hdrs_304: Vec<(String, String)> = safe_headers
                        .into_iter()
                        .filter(|(k, _)| {
                            matches!(k.as_str(), "etag" | "x-models-etag" | "last-modified")
                        })
                        .collect();
                    return bytes_response(StatusCode::NOT_MODIFIED, &hdrs_304, Bytes::new());
                }
                return bytes_response(StatusCode::OK, &safe_headers, body_out);
            }
        }

        if decision.mark_models_stale {
            self.mark_models_stale_async().await;
        }

        // Unsafe / rejected 200: do not store, do not share with waiters; serve uncompressed if we
        // requested gzip on the client's behalf, else pass raw bytes through untouched.
        leader_guard.complete(LeaderOutcome::ForwardDirectly);
        if is_gzip {
            let mut hdrs = filtered_hop_by_hop_headers(&up_headers, false);
            hdrs.remove(CONTENT_ENCODING);
            hdrs.remove(CONTENT_LENGTH);
            let pairs = header_map_to_pairs(&hdrs);
            bytes_response(StatusCode::OK, &pairs, Bytes::from(decoded_bytes))
        } else {
            let pairs = header_map_to_pairs(&filtered_hop_by_hop_headers(&up_headers, false));
            bytes_response(StatusCode::OK, &pairs, Bytes::from(raw_buf))
        }
    }

    pub(super) async fn forward_passthrough(
        self: &Arc<Self>,
        req: Request<Incoming>,
        rel_path: &str,
        req_query: Option<&str>,
    ) -> Response<ProxyBody> {
        let Some(url) = self.build_upstream_url(rel_path, req_query) else {
            return empty_response(StatusCode::BAD_REQUEST);
        };
        let (parts, body) = req.into_parts();
        let mut headers = filtered_hop_by_hop_headers(&parts.headers, false);
        headers.remove(HOST);
        let upstream = if body.is_end_stream() {
            let idempotent = is_idempotent_method(&parts.method);
            let mut attempt = 0u8;
            loop {
                let request = self
                    .upstream
                    .request(parts.method.clone(), url.clone())
                    .headers(headers.clone());
                match request.send().await {
                    Ok(resp) => break resp,
                    Err(err) => {
                        if attempt == 0 && should_retry_upstream_send(&err, true, idempotent) {
                            attempt += 1;
                            continue;
                        }
                        return self.bad_gateway_json_response(&parts.method, rel_path, &err);
                    }
                }
            }
        } else {
            let req_body = if matches!(parts.method, Method::GET | Method::HEAD)
                && !headers.contains_key(CONTENT_LENGTH)
            {
                match buffer_unknown_len_body(body, MAX_BUFFERED_UNKNOWN_LEN_GET_BYTES).await {
                    Ok(bytes) => reqwest::Body::from(bytes),
                    Err(status) => return empty_response(status),
                }
            } else {
                reqwest::Body::wrap_stream(BodyDataStream::new(body))
            };
            let request = self
                .upstream
                .request(parts.method.clone(), url)
                .headers(headers)
                .body(req_body);
            match request.send().await {
                Ok(resp) => resp,
                Err(err) => return self.bad_gateway_json_response(&parts.method, rel_path, &err),
            }
        };
        let status = upstream.status();
        let up_headers = upstream.headers().clone();
        self.inspect_passthrough_response_headers(status, &up_headers)
            .await;
        self.stream_upstream_response(status, &up_headers, upstream, rel_path)
    }

    pub(super) async fn handle_websocket_upgrade(
        self: &Arc<Self>,
        req: &mut Request<Incoming>,
        rel_path: &str,
        req_query: Option<&str>,
    ) -> Response<ProxyBody> {
        let Some(url) = self.build_upstream_url(rel_path, req_query) else {
            return empty_response(StatusCode::BAD_REQUEST);
        };
        let mut headers = filtered_hop_by_hop_headers(req.headers(), true);
        headers.remove(HOST);
        let ws_idempotent = is_idempotent_method(req.method());
        let mut ws_attempt = 0u8;
        let upstream = loop {
            match self
                .upstream_ws
                .request(req.method().clone(), url.clone())
                .headers(headers.clone())
                .send()
                .await
            {
                Ok(resp) => break resp,
                Err(err) => {
                    if ws_attempt == 0 && should_retry_upstream_send(&err, true, ws_idempotent) {
                        ws_attempt += 1;
                        continue;
                    }
                    return self.bad_gateway_json_response(req.method(), rel_path, &err);
                }
            }
        };
        let status = upstream.status();
        let up_headers = upstream.headers().clone();
        self.inspect_passthrough_response_headers(status, &up_headers)
            .await;

        if status != StatusCode::SWITCHING_PROTOCOLS {
            return self.stream_upstream_response(status, &up_headers, upstream, rel_path);
        }

        let client_upgrade = hyper::upgrade::on(req);
        let mut resp_headers = filtered_hop_by_hop_headers(&up_headers, true);
        resp_headers.remove("alt-svc");
        let state = Arc::clone(self);
        let rel = rel_path.to_string();
        tokio::spawn(async move {
            let (client_res, upstream_res) = tokio::join!(client_upgrade, upstream.upgrade());
            let Ok(mut upstream_upgraded) = upstream_res else {
                state.log_stream_error("websocket", &rel, "websocket upgrade handshake failed");
                return;
            };
            let Ok(client_upgraded) = client_res else {
                return;
            };
            let (mut client_io, local_state) = TrackLocalIo::new(TokioIo::new(client_upgraded));
            if let Err(err) =
                tokio::io::copy_bidirectional(&mut client_io, &mut upstream_upgraded).await
            {
                // Suppress local client errors and normal post-local-EOF TLS close without
                // close_notify, while still logging genuine upstream WSS UnexpectedEof drops
                // that occur while the local client is still open.
                if !local_state.should_suppress_tunnel_error(&err) {
                    state.log_stream_error("websocket", &rel, &err.to_string());
                }
            }
        });

        let mut resp = empty_response(StatusCode::SWITCHING_PROTOCOLS);
        *resp.headers_mut() = resp_headers;
        resp
    }
}

pub(super) fn header_map_to_pairs(map: &HeaderMap) -> Vec<(String, String)> {
    map.iter()
        .filter_map(|(k, v)| {
            v.to_str()
                .ok()
                .map(|vs| (k.as_str().to_string(), vs.to_string()))
        })
        .collect()
}

pub(super) fn gunzip_bounded(compressed: &[u8], max_bytes: usize) -> Option<Vec<u8>> {
    let mut decoder = GzDecoder::new(compressed);
    let mut out = Vec::new();
    let limit = (max_bytes as u64).saturating_add(1);
    decoder.by_ref().take(limit).read_to_end(&mut out).ok()?;
    if out.len() > max_bytes {
        return None;
    }
    Some(out)
}
