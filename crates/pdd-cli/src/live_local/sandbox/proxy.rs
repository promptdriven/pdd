// Prompt: prompts/cli/live-local-access.prompt.md

//! Outside-sandbox local HTTP/TCP proxy & Unix domain socket bridge (P0 + P1 + P2).
//!
//! Runs strictly OUTSIDE the sandbox boundary:
//! - Permits ONLY PDD-spawned local ports (scoped to the active clause's needs) and
//!   signed, repo-linked `test-api` routes (also scoped to the active clause's needs)
//! - Strips every authentication header AND RFC 9110 hop-by-hop header sent from inside the sandbox
//! - Rejects `CONNECT` tunneling on `test-api` hosts, duplicate/mismatched `Host:` headers,
//!   header CRLF injection, and `Transfer-Encoding` request smuggling
//! - Injects the real test key strictly outside the sandbox ONLY for approved hosts in the linked repo
//! - Enforces real `rustls` TLS (port 443 default, zero redirects, pinned validated IP) for all
//!   non-loopback `test-api` hosts, blocking private/loopback/metadata/IPv4-mapped IPv6 addresses
//! - Enforces atomic `min(repo, approved, profile, pdd)` caps for BOTH per-run (mutex-protected)
//!   and persistent rolling 24-hour windows (OS advisory file-locked) BEFORE upstream connection
//! - Masks secret values as `[REDACTED]` in logs and responses, recomputing exact `Content-Length`
//! - Exports `proxy_socket` (`/pdd/sock/px.sock`) and `PDD_HTTP_PROXY_SOCKET` for Linux sandboxes

use pdd_core::live_local::{reserve_rolling_24h_call, RepoKey, TestApiLimits, UsageKind};
use pdd_infra::http::forward_pinned_http_request;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

const MAX_HEADER_BYTES: usize = 32 * 1024;
const MAX_BODY_BYTES: usize = 4 * 1024 * 1024;

/// Category of an attempted outbound or host access recorded by the sandbox/proxy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SandboxAttemptKind {
    Host,
    Port,
    Path,
    Tool,
    Service,
    TestApi,
}

impl SandboxAttemptKind {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Host => "host",
            Self::Port => "port",
            Self::Path => "path",
            Self::Tool => "tool",
            Self::Service => "service",
            Self::TestApi => "test-api",
        }
    }
}

/// Disposition recorded for a blocked or refused sandbox attempt.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SandboxDisposition {
    HardBlocked,
    DeniedUnlisted,
    HostNotApproved,
    PerRunCap,
    Per24hCap,
}

/// Structured attempt record used for exact clause-attributed diagnostics.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SandboxAttempt {
    kind: SandboxAttemptKind,
    target: String,
    disposition: SandboxDisposition,
    clauses: Vec<String>,
    detail: Option<String>,
}

impl SandboxAttempt {
    pub fn new(
        kind: SandboxAttemptKind,
        target: impl Into<String>,
        disposition: SandboxDisposition,
        clauses: Vec<String>,
    ) -> Self {
        Self {
            kind,
            target: sanitize_target(&target.into()),
            disposition,
            clauses,
            detail: None,
        }
    }

    pub fn with_detail(mut self, detail: impl Into<String>) -> Self {
        self.detail = Some(detail.into());
        self
    }

    pub const fn kind(&self) -> SandboxAttemptKind {
        self.kind
    }

    pub fn target(&self) -> &str {
        &self.target
    }

    pub const fn disposition(&self) -> SandboxDisposition {
        self.disposition
    }

    pub fn clauses(&self) -> &[String] {
        &self.clauses
    }

    pub fn format_diagnostic(&self) -> String {
        match self.disposition {
            SandboxDisposition::HardBlocked => {
                format!(
                    "PDD blocked {} {}: prohibited by the sandbox.",
                    self.kind.as_str(),
                    self.target
                )
            }
            SandboxDisposition::DeniedUnlisted => {
                format!(
                    "PDD blocked {} {}: no need covers this attempt.",
                    self.kind.as_str(),
                    self.target
                )
            }
            SandboxDisposition::HostNotApproved => {
                format!(
                    "PDD blocked host {}: host not in signed approval.",
                    self.target
                )
            }
            SandboxDisposition::PerRunCap => {
                format!("PDD blocked test-api {}: per-run cap reached.", self.target)
            }
            SandboxDisposition::Per24hCap => {
                format!("PDD blocked test-api {}: 24h cap reached.", self.target)
            }
        }
    }
}

/// Effective call ceilings computed as `min(repo, approved, profile?, pdd)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EffectiveCaps {
    pub per_run: u64,
    pub per_24h: u64,
    pub remaining_24h: u64,
}

/// Signed outside-repo approval record read by the proxy (never from `pdd.json`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProxyApproval {
    pub need: String,
    pub repo: String,
    pub connected: bool,
    pub repo_linked: bool,
    pub server_signed: bool,
    pub approved_hosts: Vec<String>,
    pub approved_limits: Option<TestApiLimits>,
}

/// Outbound HTTP request metadata evaluated by `authorize_proxy_call`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProxyRequestInfo {
    pub repo: String,
    pub host: String,
    pub headers: Vec<(String, String)>,
}

/// Structured proxy decision matching `contracts/live-local.md#connections-and-approvals`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProxyDecision {
    pub allowed: bool,
    pub reason: Option<String>,
    pub stripped_headers: Vec<String>,
    pub injected_need: Option<String>,
    pub effective_caps: EffectiveCaps,
    pub masked_log: Option<String>,
}

/// Pure, fail-closed proxy authorization matching `prompts/cli/live-local-access.prompt.md`.
#[allow(clippy::too_many_arguments)]
pub fn authorize_proxy_call(
    approval: Option<&ProxyApproval>,
    request: &ProxyRequestInfo,
    repo_limits: Option<TestApiLimits>,
    profile_limits: Option<TestApiLimits>,
    pdd_limits: Option<TestApiLimits>,
    used_run: u64,
    used_24h: u64,
    secret_value: Option<&str>,
    raw_log: Option<&str>,
) -> ProxyDecision {
    let stripped_headers = collect_stripped_auth_headers(&request.headers);
    let masked_log = raw_log.map(|log| mask_secret_text(log, secret_value));

    let deny = |reason: &str, caps: EffectiveCaps| ProxyDecision {
        allowed: false,
        reason: Some(reason.to_string()),
        stripped_headers: stripped_headers.clone(),
        injected_need: None,
        effective_caps: caps,
        masked_log: masked_log.clone(),
    };

    let zero_caps = EffectiveCaps {
        per_run: 0,
        per_24h: 0,
        remaining_24h: 0,
    };

    // 1. Non-optional positive pdd_limits MUST be valid.
    let Some(pdd_lim) = pdd_limits.filter(TestApiLimits::is_valid) else {
        return deny("invalid_caps", zero_caps);
    };
    let Some(repo_lim) = repo_limits.filter(TestApiLimits::is_valid) else {
        return deny("invalid_caps", zero_caps);
    };
    if let Some(prof) = profile_limits {
        if !prof.is_valid() {
            return deny("invalid_caps", zero_caps);
        }
    }

    // 2. Approval presence and server signature.
    let Some(app) = approval else {
        return deny("unsigned_approval", zero_caps);
    };
    if !app.server_signed {
        return deny("unsigned_approval", zero_caps);
    }

    // Compute preliminary effective caps whenever approved_limits is valid.
    let compute_caps = |app_lim: TestApiLimits, consume: bool| {
        let mut per_run = repo_lim
            .max_calls_per_run
            .min(app_lim.max_calls_per_run)
            .min(pdd_lim.max_calls_per_run);
        let mut per_24h = repo_lim
            .max_calls_per_24h
            .min(app_lim.max_calls_per_24h)
            .min(pdd_lim.max_calls_per_24h);
        if let Some(prof) = profile_limits {
            per_run = per_run.min(prof.max_calls_per_run);
            per_24h = per_24h.min(prof.max_calls_per_24h);
        }
        let rem = if consume {
            per_24h.saturating_sub(used_24h.saturating_add(1))
        } else {
            per_24h.saturating_sub(used_24h)
        };
        EffectiveCaps {
            per_run,
            per_24h,
            remaining_24h: rem,
        }
    };
    let prelim_caps = app
        .approved_limits
        .filter(TestApiLimits::is_valid)
        .map(|l| compute_caps(l, false))
        .unwrap_or(zero_caps);

    // 3. Connected check.
    if !app.connected {
        return deny("not_connected", prelim_caps);
    }

    // 4. Single-repo binding check.
    if !app.repo_linked || app.repo != request.repo {
        return deny("repo_mismatch", prelim_caps);
    }

    // 5. Approved host check.
    let req_host = request.host.trim().to_ascii_lowercase();
    let host_ok = app
        .approved_hosts
        .iter()
        .any(|h| h.trim().to_ascii_lowercase() == req_host);
    if !host_ok {
        return deny("host_unapproved", prelim_caps);
    }

    // 6. Signed cap check: repo_limits MUST NOT exceed approved_limits.
    let Some(app_lim) = app.approved_limits.filter(TestApiLimits::is_valid) else {
        return deny("cap_unapproved", zero_caps);
    };
    if repo_lim.max_calls_per_run > app_lim.max_calls_per_run
        || repo_lim.max_calls_per_24h > app_lim.max_calls_per_24h
    {
        return deny("cap_unapproved", prelim_caps);
    }

    let caps = compute_caps(app_lim, false);

    // 7. Per-run cap check.
    if used_run >= caps.per_run {
        return deny("per_run_cap_exceeded", caps);
    }

    // 8. Persistent rolling 24h cap check.
    if used_24h >= caps.per_24h {
        return deny("per_24h_cap_exceeded", caps);
    }

    ProxyDecision {
        allowed: true,
        reason: None,
        stripped_headers,
        injected_need: Some(app.need.clone()),
        effective_caps: compute_caps(app_lim, true),
        masked_log,
    }
}

/// Mask every occurrence of a nonempty `secret_value` in `text` with `[REDACTED]`.
pub fn mask_secret_text(text: &str, secret_value: Option<&str>) -> String {
    match secret_value {
        Some(secret) if !secret.is_empty() => text.replace(secret, "[REDACTED]"),
        _ => text.to_string(),
    }
}

/// Returns `true` if `ip` is loopback, private, link-local, metadata, multicast,
/// unspecified, reserved, or an IPv4-mapped IPv6 address pointing to any of those.
pub fn is_forbidden_upstream_ip(ip: IpAddr) -> bool {
    match ip {
        IpAddr::V4(v4) => is_forbidden_ipv4(v4),
        IpAddr::V6(v6) => is_forbidden_ipv6(v6),
    }
}

fn is_forbidden_ipv4(v4: Ipv4Addr) -> bool {
    let o = v4.octets();
    v4.is_loopback()
        || v4.is_private()
        || v4.is_link_local()
        || v4.is_unspecified()
        || v4.is_broadcast()
        || v4.is_multicast()
        || v4.is_documentation()
        // CGNAT 100.64.0.0/10
        || (o[0] == 100 && (o[1] & 0xc0) == 64)
        // Benchmark 198.18.0.0/15
        || (o[0] == 198 && (o[1] == 18 || o[1] == 19))
        // Reserved 240.0.0.0/4 & 0.0.0.0/8
        || o[0] == 0
        || o[0] >= 240
}

fn is_forbidden_ipv6(v6: Ipv6Addr) -> bool {
    if let Some(mapped) = v6.to_ipv4_mapped() {
        return is_forbidden_ipv4(mapped);
    }
    let segs = v6.segments();
    v6.is_loopback()
        || v6.is_unspecified()
        || v6.is_multicast()
        // Link-local fe80::/10
        || (segs[0] & 0xffc0) == 0xfe80
        // Unique local (ULA) fc00::/7 (includes fd00:ec2::254!)
        || (segs[0] & 0xfe00) == 0xfc00
        // Documentation 2001:db8::/32
        || (segs[0] == 0x2001 && segs[1] == 0x0db8)
}

/// Live outside-sandbox `test-api` route configured on `SandboxProxy`.
#[derive(Debug, Clone)]
pub struct TestApiProxyRoute {
    pub approval: ProxyApproval,
    pub repo_limits: TestApiLimits,
    pub profile_limits: Option<TestApiLimits>,
    pub pdd_limits: TestApiLimits,
    pub secret_value: String,
    /// Optional loopback-only upstream address override (`127.0.0.1:port` / `[::1]:port`)
    /// strictly honored under `#[cfg(any(test, debug_assertions))]`.
    pub upstream_override: Option<SocketAddr>,
}

#[derive(Debug)]
struct LiveTestApiState {
    route: TestApiProxyRoute,
    used_run: AtomicU64,
}

#[derive(Debug)]
struct ProxyState {
    repo_identity: String,
    env: BTreeMap<String, String>,
    active: AtomicBool,
    call_count: AtomicU64,
    allowed_local_ports: BTreeSet<u16>,
    port_need_owners: BTreeMap<u16, String>,
    test_api_routes: Vec<LiveTestApiState>,
    cap_lock: Mutex<()>,
    active_clauses: Mutex<Vec<String>>,
    active_needs: Mutex<Option<BTreeSet<String>>>,
    attempts: Mutex<Vec<SandboxAttempt>>,
}

enum ForwardTarget {
    LocalSpawn(SocketAddr),
    #[cfg(any(test, debug_assertions))]
    TestApiLoopback {
        addr: SocketAddr,
        host: String,
        port: u16,
        inject_secret: String,
    },
    TestApiTls {
        addr: SocketAddr,
        host: String,
        port: u16,
        inject_secret: String,
    },
}

impl ProxyState {
    fn record_attempt(
        &self,
        kind: SandboxAttemptKind,
        target: &str,
        disposition: SandboxDisposition,
        detail: Option<&str>,
    ) {
        let clauses = self
            .active_clauses
            .lock()
            .map(|g| g.clone())
            .unwrap_or_default();
        let mut att = SandboxAttempt::new(kind, target, disposition, clauses);
        if let Some(d) = detail {
            att = att.with_detail(d);
        }
        if let Ok(mut guard) = self.attempts.lock() {
            guard.push(att);
        }
    }

    fn is_need_active(&self, need_id: &str) -> bool {
        match self.active_needs.lock() {
            Ok(guard) => match guard.as_ref() {
                Some(allowed) => allowed.contains(need_id),
                None => true,
            },
            Err(_) => false,
        }
    }

    fn is_local_port_active(&self, port: u16) -> bool {
        if !self.allowed_local_ports.contains(&port) {
            return false;
        }
        if let Some(owner_need) = self.port_need_owners.get(&port) {
            return self.is_need_active(owner_need);
        }
        true
    }

    /// Resolve and authorize an outbound proxy request atomically BEFORE opening upstream.
    fn authorize_and_reserve_live_target(
        &self,
        method: &str,
        host: &str,
        port: u16,
        headers: &[(String, String)],
    ) -> Result<ForwardTarget, (u16, &'static str)> {
        let lower = host.trim().to_ascii_lowercase();
        let host_with_port = format!("{lower}:{port}");

        if is_hard_denied_host(&lower) {
            self.record_attempt(
                SandboxAttemptKind::Host,
                &lower,
                SandboxDisposition::HardBlocked,
                None,
            );
            return Err((403, "Forbidden"));
        }

        // 1. PDD-spawned local ports (127.0.0.1 / localhost ONLY, scoped to active clause needs).
        if lower == "127.0.0.1" || lower == "localhost" || lower == "::1" {
            if self.is_local_port_active(port) {
                let addr: SocketAddr = format!("127.0.0.1:{port}")
                    .parse()
                    .map_err(|_| (403, "Forbidden"))?;
                return Ok(ForwardTarget::LocalSpawn(addr));
            }
            self.record_attempt(
                SandboxAttemptKind::Host,
                &host_with_port,
                SandboxDisposition::HardBlocked,
                None,
            );
            return Err((403, "Forbidden"));
        }

        // 2. Reject blind CONNECT tunnels for ALL test-api / non-local hosts (never tunnel secrets!).
        if method.eq_ignore_ascii_case("CONNECT") {
            self.record_attempt(
                SandboxAttemptKind::Host,
                &lower,
                SandboxDisposition::HostNotApproved,
                Some("CONNECT tunnel forbidden for non-local hosts"),
            );
            return Err((403, "Forbidden"));
        }

        // 3. Match a configured, active-clause `test-api` route with strict host:port authority matching:
        //    - Bare host (`api.stripe.com`): matches ONLY default ports (80/443) and ALWAYS pins TLS to 443.
        //    - Explicit `host:port` (`api.example.com:8443`): matches ONLY exact `host_with_port` and pins TLS to `port`.
        let matched = self.test_api_routes.iter().find_map(|entry| {
            if !self.is_need_active(&entry.route.approval.need) {
                return None;
            }
            for h in &entry.route.approval.approved_hosts {
                let hl = h.trim().to_ascii_lowercase();
                if hl.contains(':') {
                    if hl == host_with_port {
                        return Some((entry, host_with_port.clone(), port));
                    }
                } else if hl == lower && (port == 443 || port == 80) {
                    return Some((entry, lower.clone(), 443));
                }
            }
            None
        });

        let Some((entry, matched_authority, tls_port)) = matched else {
            let disp = if self.test_api_routes.is_empty() {
                SandboxDisposition::DeniedUnlisted
            } else {
                SandboxDisposition::HostNotApproved
            };
            let target = if port == 80 || port == 443 {
                lower.as_str()
            } else {
                host_with_port.as_str()
            };
            self.record_attempt(SandboxAttemptKind::Host, target, disp, None);
            return Err((403, "Forbidden"));
        };

        // 4. Atomic cap check + reservation under `cap_lock` + OS advisory file lock `usage-24h.lock`!
        let _cap_guard = self
            .cap_lock
            .lock()
            .map_err(|_| (500, "Internal Server Error"))?;
        let used_run = entry.used_run.load(Ordering::SeqCst);
        let req_info = ProxyRequestInfo {
            repo: self.repo_identity.clone(),
            host: matched_authority,
            headers: headers.to_vec(),
        };
        // Pre-validate approval/host/per-run/limits using pure policy table (used_24h checked atomically below).
        let pre = authorize_proxy_call(
            Some(&entry.route.approval),
            &req_info,
            Some(entry.route.repo_limits),
            entry.route.profile_limits,
            Some(entry.route.pdd_limits),
            used_run,
            0,
            Some(&entry.route.secret_value),
            None,
        );
        if !pre.allowed {
            let reason = pre.reason.as_deref().unwrap_or("denied");
            let (kind, target, disp, status) = match reason {
                "per_run_cap_exceeded" => (
                    SandboxAttemptKind::TestApi,
                    entry.route.approval.need.as_str(),
                    SandboxDisposition::PerRunCap,
                    429,
                ),
                "host_unapproved" => (
                    SandboxAttemptKind::Host,
                    lower.as_str(),
                    SandboxDisposition::HostNotApproved,
                    403,
                ),
                _ => (
                    SandboxAttemptKind::TestApi,
                    entry.route.approval.need.as_str(),
                    SandboxDisposition::DeniedUnlisted,
                    403,
                ),
            };
            self.record_attempt(kind, target, disp, Some(reason));
            return Err((
                status,
                if status == 429 {
                    "Too Many Requests"
                } else {
                    "Forbidden"
                },
            ));
        }

        // Atomically check AND reserve the rolling 24h slot across processes BEFORE connecting upstream.
        let eff_24h = pre.effective_caps.per_24h;
        match reserve_rolling_24h_call(
            UsageKind::TestApi,
            RepoKey(&self.repo_identity),
            &entry.route.approval.need,
            eff_24h,
            &self.env,
        ) {
            Ok(Some(_new_count)) => {}
            Ok(None) => {
                self.record_attempt(
                    SandboxAttemptKind::TestApi,
                    &entry.route.approval.need,
                    SandboxDisposition::Per24hCap,
                    Some("per_24h_cap_exceeded"),
                );
                return Err((429, "Too Many Requests"));
            }
            Err(_) => {
                return Err((500, "Internal Server Error"));
            }
        }

        // Reserve per-run slot atomically while still holding `cap_lock`.
        entry.used_run.fetch_add(1, Ordering::SeqCst);
        drop(_cap_guard);

        // 5. Resolve & validate upstream address (loopback override ONLY in debug/test!).
        #[cfg(any(test, debug_assertions))]
        if let Some(override_addr) = entry.route.upstream_override {
            if !override_addr.ip().is_loopback() {
                self.record_attempt(
                    SandboxAttemptKind::Host,
                    &lower,
                    SandboxDisposition::HardBlocked,
                    Some("non-loopback test upstream override refused"),
                );
                return Err((403, "Forbidden"));
            }
            return Ok(ForwardTarget::TestApiLoopback {
                addr: override_addr,
                host: lower,
                port: override_addr.port(),
                inject_secret: entry.route.secret_value.clone(),
            });
        }

        // Production / real test-api host: ALWAYS TLS on strict matched port (443 for bare hosts) and validate EVERY resolved IP!
        let Ok(addrs_iter) = (lower.as_str(), tls_port).to_socket_addrs() else {
            return Err((502, "Bad Gateway"));
        };
        let resolved: Vec<SocketAddr> = addrs_iter.collect();
        if resolved.is_empty() || resolved.iter().any(|a| is_forbidden_upstream_ip(a.ip())) {
            self.record_attempt(
                SandboxAttemptKind::Host,
                &lower,
                SandboxDisposition::HardBlocked,
                Some("resolved upstream IP is private, loopback, or metadata"),
            );
            return Err((403, "Forbidden"));
        }

        Ok(ForwardTarget::TestApiTls {
            addr: resolved[0],
            host: lower,
            port: tls_port,
            inject_secret: entry.route.secret_value.clone(),
        })
    }
}

/// Active outside-sandbox proxy handle (revoked and cleaned up on drop).
pub struct SandboxProxy {
    run_id: String,
    tcp_port: u16,
    #[cfg(unix)]
    sock_dir: PathBuf,
    http_uds_path: Option<PathBuf>,
    endpoint_sockets: BTreeMap<String, PathBuf>,
    #[cfg(unix)]
    endpoint_ports: BTreeMap<String, u16>,
    #[cfg(unix)]
    endpoint_owners: BTreeMap<String, String>,
    extra_sockets: Vec<PathBuf>,
    has_postgres_socket: bool,
    state: Arc<ProxyState>,
    threads: Vec<thread::JoinHandle<()>>,
}

impl SandboxProxy {
    /// Start an outside-sandbox proxy for P0 local spawns only.
    pub fn start(
        run_id: &str,
        sock_dir: &Path,
        allowed_endpoints: &BTreeMap<String, u16>,
    ) -> Result<Self, String> {
        Self::start_with_test_apis(
            run_id,
            "",
            sock_dir,
            allowed_endpoints,
            Vec::new(),
            &BTreeMap::new(),
        )
    }

    /// Start an outside-sandbox proxy supporting both PDD-spawned local ports and
    /// signed, repo-linked `test-api` routes with real TLS & atomic caps.
    pub fn start_with_test_apis(
        run_id: &str,
        repo_identity: &str,
        sock_dir: &Path,
        allowed_endpoints: &BTreeMap<String, u16>,
        test_api_routes: Vec<TestApiProxyRoute>,
        env: &BTreeMap<String, String>,
    ) -> Result<Self, String> {
        Self::start_with_test_apis_and_owners(
            run_id,
            repo_identity,
            sock_dir,
            allowed_endpoints,
            &BTreeMap::new(),
            test_api_routes,
            env,
        )
    }

    /// Start an outside-sandbox proxy with explicit endpoint-to-canonical-`need_id` ownership mapping
    /// so multi-port spawns (e.g. `mailpit_smtp` -> `"mailpit"`) enforce exact need isolation without
    /// prefix heuristics.
    pub fn start_with_test_apis_and_owners(
        run_id: &str,
        repo_identity: &str,
        sock_dir: &Path,
        allowed_endpoints: &BTreeMap<String, u16>,
        endpoint_owners: &BTreeMap<String, String>,
        test_api_routes: Vec<TestApiProxyRoute>,
        env: &BTreeMap<String, String>,
    ) -> Result<Self, String> {
        let tcp_listener = TcpListener::bind("127.0.0.1:0")
            .map_err(|e| format!("Failed to bind PDD sandbox proxy: {e}"))?;
        let tcp_port = tcp_listener
            .local_addr()
            .map_err(|e| format!("Failed to inspect proxy address: {e}"))?
            .port();
        tcp_listener
            .set_nonblocking(true)
            .map_err(|e| format!("Failed to configure proxy socket: {e}"))?;

        let mut allowed_local_ports = BTreeSet::new();
        let mut port_need_owners = BTreeMap::new();
        for (name, &port) in allowed_endpoints {
            allowed_local_ports.insert(port);
            let owner = endpoint_owners
                .get(name)
                .cloned()
                .unwrap_or_else(|| name.clone());
            port_need_owners.insert(port, owner);
        }

        let live_routes: Vec<LiveTestApiState> = test_api_routes
            .into_iter()
            .map(|route| LiveTestApiState {
                route,
                used_run: AtomicU64::new(0),
            })
            .collect();

        let state = Arc::new(ProxyState {
            repo_identity: repo_identity.to_string(),
            env: env.clone(),
            active: AtomicBool::new(true),
            call_count: AtomicU64::new(0),
            allowed_local_ports,
            port_need_owners,
            test_api_routes: live_routes,
            cap_lock: Mutex::new(()),
            active_clauses: Mutex::new(Vec::new()),
            active_needs: Mutex::new(None),
            attempts: Mutex::new(Vec::new()),
        });

        let mut threads = Vec::new();
        let tcp_state = Arc::clone(&state);
        threads.push(thread::spawn(move || {
            accept_tcp_http_loop(tcp_listener, tcp_state);
        }));

        let mut endpoint_sockets = BTreeMap::new();
        #[cfg_attr(not(unix), allow(unused_mut))]
        let mut extra_sockets: Vec<PathBuf> = Vec::new();
        #[cfg_attr(not(unix), allow(unused_mut))]
        let mut has_postgres_socket = false;
        #[cfg(unix)]
        let http_uds_path = {
            let p = sock_dir.join("px.sock");
            let _ = std::fs::remove_file(&p);
            let uds = UnixListener::bind(&p)
                .map_err(|e| format!("Failed to bind proxy UDS {}: {e}", p.display()))?;
            let _ = uds.set_nonblocking(true);
            let st = Arc::clone(&state);
            threads.push(thread::spawn(move || {
                accept_uds_http_loop(uds, st);
            }));

            for (idx, (name, &port)) in allowed_endpoints.iter().enumerate() {
                let ep_sock = sock_dir.join(format!("e{idx}.sock"));
                let _ = std::fs::remove_file(&ep_sock);
                let ep_listener = UnixListener::bind(&ep_sock).map_err(|e| {
                    format!("Failed to bind endpoint UDS {}: {e}", ep_sock.display())
                })?;
                let _ = ep_listener.set_nonblocking(true);
                let st_ep = Arc::clone(&state);
                let need_owner = endpoint_owners
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| name.clone());
                threads.push(thread::spawn(move || {
                    accept_uds_tunnel_loop(ep_listener, port, need_owner, st_ep);
                }));
                endpoint_sockets.insert(name.clone(), ep_sock);
                if !has_postgres_socket && (name == "postgres" || name.ends_with("_postgres")) {
                    let pg_sock = sock_dir.join(".s.PGSQL.5432");
                    let _ = std::fs::remove_file(&pg_sock);
                    if let Ok(pg_listener) = UnixListener::bind(&pg_sock) {
                        let _ = pg_listener.set_nonblocking(true);
                        let st_pg = Arc::clone(&state);
                        let pg_owner = endpoint_owners
                            .get(name)
                            .cloned()
                            .unwrap_or_else(|| name.clone());
                        threads.push(thread::spawn(move || {
                            accept_uds_tunnel_loop(pg_listener, port, pg_owner, st_pg);
                        }));
                        extra_sockets.push(pg_sock);
                        has_postgres_socket = true;
                    }
                }
            }
            Some(p)
        };
        #[cfg(not(unix))]
        let http_uds_path: Option<PathBuf> = None;

        Ok(Self {
            run_id: run_id.to_string(),
            tcp_port,
            #[cfg(unix)]
            sock_dir: sock_dir.to_path_buf(),
            http_uds_path,
            endpoint_sockets,
            #[cfg(unix)]
            endpoint_ports: allowed_endpoints.clone(),
            #[cfg(unix)]
            endpoint_owners: endpoint_owners.clone(),
            extra_sockets,
            has_postgres_socket,
            state,
            threads,
        })
    }

    pub fn run_id(&self) -> &str {
        &self.run_id
    }

    pub const fn tcp_port(&self) -> u16 {
        self.tcp_port
    }

    pub fn http_proxy_url(&self) -> String {
        format!("http://127.0.0.1:{}", self.tcp_port)
    }

    pub fn http_uds_path(&self) -> Option<&Path> {
        self.http_uds_path.as_deref()
    }

    /// Populate `ep_map` with read-only sandbox socket entries for every allowed endpoint
    /// plus `proxy_socket` (`/pdd/sock/px.sock`) for Linux `bwrap`/`LockedDocker` consumers.
    pub fn write_socket_endpoints(&self, ep_map: &mut BTreeMap<String, String>) {
        if let Some(ref px) = self.http_uds_path {
            if let Some(fname) = px.file_name().and_then(|s| s.to_str()) {
                ep_map.insert("proxy_socket".to_string(), format!("/pdd/sock/{fname}"));
            }
        }
        for (name, sock_path) in &self.endpoint_sockets {
            if let Some(fname) = sock_path.file_name().and_then(|s| s.to_str()) {
                ep_map.insert(format!("{name}.socket"), format!("/pdd/sock/{fname}"));
            }
        }
    }

    /// Populate `PDD_HTTP_PROXY_SOCKET` and `PDD_NEED_<NAME>_SOCKET` env variables.
    pub fn write_socket_env(
        &self,
        use_container_mount_paths: bool,
        env: &mut BTreeMap<String, String>,
    ) {
        if let Some(ref px) = self.http_uds_path {
            let val = if use_container_mount_paths {
                let fname = px.file_name().and_then(|s| s.to_str()).unwrap_or("px.sock");
                format!("/pdd/sock/{fname}")
            } else {
                px.to_string_lossy().into_owned()
            };
            env.insert("PDD_HTTP_PROXY_SOCKET".to_string(), val);
        }
        for (name, sock) in &self.endpoint_sockets {
            let key = format!(
                "PDD_NEED_{}_SOCKET",
                name.to_ascii_uppercase().replace('-', "_")
            );
            let val = if use_container_mount_paths {
                let fname = sock
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("e.sock");
                format!("/pdd/sock/{fname}")
            } else {
                sock.to_string_lossy().into_owned()
            };
            env.insert(key, val);
        }
        if self.has_postgres_socket {
            let pg_host_dir = if use_container_mount_paths {
                "/pdd/sock".to_string()
            } else {
                self.http_uds_path
                    .as_deref()
                    .and_then(|p| p.parent())
                    .map(|p| p.to_string_lossy().into_owned())
                    .unwrap_or_else(|| "/pdd/sock".to_string())
            };
            env.insert("PGHOST".to_string(), pg_host_dir);
            env.insert("PGPORT".to_string(), "5432".to_string());
            env.insert("PGUSER".to_string(), "pdd".to_string());
            env.insert("PGPASSWORD".to_string(), "pdd_local".to_string());
            env.insert("PGDATABASE".to_string(), "pdd_test".to_string());
        }
    }

    /// Bind `.s.PGSQL.5432` and expose `PGHOST`/`PGPORT`/`PGUSER`/`PGPASSWORD`/`PGDATABASE`
    /// for a spawned Postgres need with a custom need ID (such as `"db"`).
    pub fn ensure_postgres_uds_for_endpoint(&mut self, endpoint_name: &str) {
        if self.has_postgres_socket {
            return;
        }
        #[cfg(unix)]
        if let Some(&port) = self.endpoint_ports.get(endpoint_name) {
            let pg_sock = self.sock_dir.join(".s.PGSQL.5432");
            let _ = std::fs::remove_file(&pg_sock);
            if let Ok(pg_listener) = UnixListener::bind(&pg_sock) {
                let _ = pg_listener.set_nonblocking(true);
                let st_pg = Arc::clone(&self.state);
                let pg_owner = self
                    .endpoint_owners
                    .get(endpoint_name)
                    .cloned()
                    .unwrap_or_else(|| endpoint_name.to_string());
                self.threads.push(thread::spawn(move || {
                    accept_uds_tunnel_loop(pg_listener, port, pg_owner, st_pg);
                }));
                self.extra_sockets.push(pg_sock);
                self.has_postgres_socket = true;
            }
        }
        #[cfg(not(unix))]
        let _ = endpoint_name;
    }

    pub fn call_count(&self) -> u64 {
        self.state.call_count.load(Ordering::SeqCst)
    }

    pub fn set_active_clauses(&self, clauses: Vec<String>) {
        if let Ok(mut guard) = self.state.active_clauses.lock() {
            *guard = clauses;
        }
    }

    /// Scope active `test-api` routes and spawn tunnels strictly to `needs` declared on the
    /// currently executing clause (prevents cross-clause credential/service access!).
    pub fn set_active_clause_needs(&self, needs: Option<BTreeSet<String>>) {
        if let Ok(mut guard) = self.state.active_needs.lock() {
            *guard = needs;
        }
    }

    pub fn drain_attempts(&self) -> Vec<SandboxAttempt> {
        self.state
            .attempts
            .lock()
            .map(|mut g| std::mem::take(&mut *g))
            .unwrap_or_default()
    }

    /// Revoke proxy authority immediately before teardown.
    pub fn revoke(&self) {
        self.state.active.store(false, Ordering::SeqCst);
    }
}

impl Drop for SandboxProxy {
    fn drop(&mut self) {
        self.revoke();
        for handle in self.threads.drain(..) {
            let _ = handle.join();
        }
        if let Some(ref p) = self.http_uds_path {
            let _ = std::fs::remove_file(p);
        }
        for p in self.endpoint_sockets.values() {
            let _ = std::fs::remove_file(p);
        }
        for p in &self.extra_sockets {
            let _ = std::fs::remove_file(p);
        }
    }
}

fn accept_tcp_http_loop(listener: TcpListener, state: Arc<ProxyState>) {
    while state.active.load(Ordering::SeqCst) {
        match listener.accept() {
            Ok((stream, _)) => {
                let st = Arc::clone(&state);
                thread::spawn(move || handle_http_stream(stream, st));
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(15));
            }
            Err(_) => break,
        }
    }
}

#[cfg(unix)]
fn accept_uds_http_loop(listener: UnixListener, state: Arc<ProxyState>) {
    while state.active.load(Ordering::SeqCst) {
        match listener.accept() {
            Ok((stream, _)) => {
                let st = Arc::clone(&state);
                thread::spawn(move || handle_http_stream(stream, st));
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(15));
            }
            Err(_) => break,
        }
    }
}

#[cfg(unix)]
fn accept_uds_tunnel_loop(
    listener: UnixListener,
    target_port: u16,
    owner_need: String,
    state: Arc<ProxyState>,
) {
    while state.active.load(Ordering::SeqCst) {
        match listener.accept() {
            Ok((uds, _)) => {
                let _ = uds.set_nonblocking(false);
                let st = Arc::clone(&state);
                let owner = owner_need.clone();
                thread::spawn(move || {
                    if !st.active.load(Ordering::SeqCst) || !st.is_need_active(&owner) {
                        st.record_attempt(
                            SandboxAttemptKind::Service,
                            &owner,
                            SandboxDisposition::DeniedUnlisted,
                            Some("service not mapped to active clause"),
                        );
                        return;
                    }
                    let Ok(addr) = format!("127.0.0.1:{target_port}").parse::<SocketAddr>() else {
                        return;
                    };
                    if let Ok(tcp) = TcpStream::connect_timeout(&addr, Duration::from_secs(3)) {
                        st.call_count.fetch_add(1, Ordering::SeqCst);
                        let _ = bridge_uds_tcp(uds, tcp);
                    }
                });
            }
            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(15));
            }
            Err(_) => break,
        }
    }
}

#[cfg(unix)]
fn bridge_uds_tcp(mut uds: UnixStream, mut tcp: TcpStream) -> std::io::Result<()> {
    let mut uds_clone = uds.try_clone()?;
    let mut tcp_clone = tcp.try_clone()?;
    let t1 = thread::spawn(move || {
        let _ = std::io::copy(&mut uds_clone, &mut tcp_clone);
    });
    let _ = std::io::copy(&mut tcp, &mut uds);
    let _ = t1.join();
    Ok(())
}

fn send_error_response<S: Write>(stream: &mut S, status: u16, reason: &str, body: &str) {
    let resp = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Type: text/plain\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}",
        body.len()
    );
    let _ = stream.write_all(resp.as_bytes());
}

fn handle_http_stream<S: Read + Write>(mut stream: S, state: Arc<ProxyState>) {
    handle_http_stream_inner(&mut stream, &state);
}

fn handle_http_stream_inner<S: Read + Write>(stream: &mut S, state: &ProxyState) {
    if !state.active.load(Ordering::SeqCst) {
        send_error_response(stream, 403, "Forbidden", "Proxy revoked");
        return;
    }

    let mut raw = Vec::with_capacity(2048);
    let mut chunk = [0u8; 2048];
    let header_end = loop {
        match stream.read(&mut chunk) {
            Ok(0) => return,
            Ok(n) => {
                raw.extend_from_slice(&chunk[..n]);
                if let Some(pos) = raw.windows(4).position(|w| w == b"\r\n\r\n") {
                    break pos + 4;
                }
                if raw.len() >= MAX_HEADER_BYTES {
                    send_error_response(
                        stream,
                        431,
                        "Request Header Fields Too Large",
                        "Headers too large",
                    );
                    return;
                }
            }
            Err(_) => return,
        }
    };

    let head_str = String::from_utf8_lossy(&raw[..header_end - 4]);
    let mut lines = head_str.split("\r\n");
    let Some(req_line) = lines.next() else {
        return;
    };
    let parts: Vec<&str> = req_line.split_whitespace().collect();
    if parts.len() < 3 {
        send_error_response(stream, 400, "Bad Request", "Malformed request line");
        return;
    }
    let method = parts[0];
    let target = parts[1];
    let version = parts[2];

    // Parse & strictly validate all incoming headers (reject CRLF injection, Transfer-Encoding, duplicate Host).
    let mut raw_headers: Vec<(String, String)> = Vec::new();
    let mut host_headers: Vec<String> = Vec::new();
    let mut connection_tokens: BTreeSet<String> = BTreeSet::new();
    let mut content_length: Option<usize> = None;

    for line in lines {
        if line.is_empty() {
            continue;
        }
        if line.contains('\r') || line.contains('\n') || line.contains('\0') {
            send_error_response(
                stream,
                400,
                "Bad Request",
                "Malformed header control character",
            );
            return;
        }
        let Some((name, val)) = line.split_once(':') else {
            send_error_response(stream, 400, "Bad Request", "Malformed header line");
            return;
        };
        let name_trim = name.trim();
        let val_trim = val.trim();
        if name_trim.is_empty() || name_trim.bytes().any(|b| b <= 0x20 || b >= 0x7f) {
            send_error_response(stream, 400, "Bad Request", "Invalid header name");
            return;
        }
        let lower = name_trim.to_ascii_lowercase();
        if lower == "transfer-encoding" {
            send_error_response(
                stream,
                400,
                "Bad Request",
                "Transfer-Encoding is not permitted",
            );
            return;
        }
        if lower == "host" {
            host_headers.push(val_trim.to_string());
        }
        if lower == "connection" {
            for tok in val_trim.split(',') {
                let t = tok.trim().to_ascii_lowercase();
                if !t.is_empty() {
                    connection_tokens.insert(t);
                }
            }
        }
        if lower == "content-length" {
            let Ok(cl) = val_trim.parse::<usize>() else {
                send_error_response(stream, 400, "Bad Request", "Invalid Content-Length");
                return;
            };
            if content_length.is_some_and(|prev| prev != cl) || cl > MAX_BODY_BYTES {
                send_error_response(
                    stream,
                    400,
                    "Bad Request",
                    "Conflicting or oversized Content-Length",
                );
                return;
            }
            content_length = Some(cl);
        }
        raw_headers.push((name_trim.to_string(), val_trim.to_string()));
    }

    // Reject duplicate Host headers.
    if host_headers.len() > 1 {
        send_error_response(stream, 400, "Bad Request", "Duplicate Host header");
        return;
    }

    let Some((target_host, target_port, forward_path)) =
        parse_proxy_target(method, target, &raw_headers)
    else {
        send_error_response(stream, 400, "Bad Request", "Invalid proxy target");
        return;
    };

    // Require exact canonical Host header matching parsed authority (on non-CONNECT HTTP/1.1).
    if !method.eq_ignore_ascii_case("CONNECT") {
        let Some(host_val) = host_headers.first() else {
            send_error_response(stream, 400, "Bad Request", "Missing Host header");
            return;
        };
        let Some((hdr_host, hdr_port)) = split_host_port(host_val, target_port) else {
            send_error_response(stream, 400, "Bad Request", "Invalid Host header");
            return;
        };
        if !hdr_host.eq_ignore_ascii_case(&target_host) || hdr_port != target_port {
            send_error_response(stream, 400, "Bad Request", "Host header mismatch");
            return;
        }
    }

    // Strip ALL auth headers AND RFC 9110 hop-by-hop headers before forwarding!
    let mut forwarded_headers: Vec<(String, String)> = Vec::new();
    for (k, v) in &raw_headers {
        let lower = k.to_ascii_lowercase();
        if is_stripped_auth_header(&lower)
            || is_hop_by_hop_header(&lower)
            || connection_tokens.contains(&lower)
        {
            continue;
        }
        forwarded_headers.push((k.clone(), v.clone()));
    }

    // Read remaining request body bytes if Content-Length was provided.
    let mut body = raw[header_end..].to_vec();
    let expected_cl = content_length.unwrap_or(0);
    while body.len() < expected_cl {
        match stream.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                let need = (expected_cl - body.len()).min(n);
                body.extend_from_slice(&chunk[..need]);
            }
            Err(_) => break,
        }
    }
    body.truncate(expected_cl);

    let forward_target = match state.authorize_and_reserve_live_target(
        method,
        &target_host,
        target_port,
        &raw_headers,
    ) {
        Ok(t) => t,
        Err((status, reason)) => {
            send_error_response(stream, status, reason, "Blocked by PDD sandbox proxy");
            return;
        }
    };

    state.call_count.fetch_add(1, Ordering::SeqCst);

    match forward_target {
        ForwardTarget::LocalSpawn(addr) => {
            let Ok(mut upstream) = TcpStream::connect_timeout(&addr, Duration::from_secs(5)) else {
                send_error_response(stream, 502, "Bad Gateway", "Upstream unavailable");
                return;
            };
            let _ = upstream.set_read_timeout(Some(Duration::from_secs(10)));
            let _ = upstream.set_write_timeout(Some(Duration::from_secs(10)));
            if method.eq_ignore_ascii_case("CONNECT") {
                let _ = stream.write_all(b"HTTP/1.1 200 Connection Established\r\n\r\n");
                let mut buf = [0u8; 8192];
                if let Ok(n) = stream.read(&mut buf) {
                    if n > 0 {
                        let _ = upstream.write_all(&buf[..n]);
                        let _ = std::io::copy(&mut upstream, stream);
                    }
                }
                return;
            }
            let mut out = format!("{method} {forward_path} {version}\r\n");
            for (k, v) in &forwarded_headers {
                out.push_str(&format!("{k}: {v}\r\n"));
            }
            out.push_str("Connection: close\r\n\r\n");
            if upstream.write_all(out.as_bytes()).is_err() || upstream.write_all(&body).is_err() {
                send_error_response(stream, 502, "Bad Gateway", "Upstream write failed");
                return;
            }
            let _ = std::io::copy(&mut upstream, stream);
        }
        #[cfg(any(test, debug_assertions))]
        ForwardTarget::TestApiLoopback {
            addr,
            host,
            port,
            inject_secret,
        } => {
            let mut req_hdrs = forwarded_headers;
            req_hdrs.push((
                "Authorization".to_string(),
                format!("Bearer {inject_secret}"),
            ));
            match forward_pinned_http_request(
                "http",
                &host,
                port,
                addr,
                method,
                &forward_path,
                &req_hdrs,
                &body,
                10_000,
            ) {
                Ok(resp) => write_masked_http_response(stream, &resp, &inject_secret),
                Err(_) => send_error_response(stream, 502, "Bad Gateway", "Upstream failed"),
            }
        }
        ForwardTarget::TestApiTls {
            addr,
            host,
            port,
            inject_secret,
        } => {
            let mut req_hdrs = forwarded_headers;
            req_hdrs.push((
                "Authorization".to_string(),
                format!("Bearer {inject_secret}"),
            ));
            match forward_pinned_http_request(
                "https",
                &host,
                port,
                addr,
                method,
                &forward_path,
                &req_hdrs,
                &body,
                15_000,
            ) {
                Ok(resp) => write_masked_http_response(stream, &resp, &inject_secret),
                Err(_) => send_error_response(stream, 502, "Bad Gateway", "Upstream TLS failed"),
            }
        }
    }
}

/// Mask `secret` in both headers and body, and emit an exact recomputed `Content-Length`!
fn write_masked_http_response<S: Write>(
    stream: &mut S,
    resp: &pdd_infra::http::PinnedHttpResponse,
    secret: &str,
) {
    let body_text = String::from_utf8_lossy(&resp.body);
    let masked_body = mask_secret_text(&body_text, Some(secret));
    let body_bytes = masked_body.as_bytes();

    let mut head = format!("HTTP/1.1 {} {}\r\n", resp.status, resp.reason);
    for (k, v) in &resp.headers {
        let lower = k.to_ascii_lowercase();
        if lower == "content-length"
            || lower == "transfer-encoding"
            || lower == "connection"
            || is_hop_by_hop_header(&lower)
        {
            continue;
        }
        let clean_v = mask_secret_text(v, Some(secret)).replace(['\r', '\n'], " ");
        head.push_str(&format!("{k}: {clean_v}\r\n"));
    }
    head.push_str(&format!(
        "Content-Length: {}\r\nConnection: close\r\n\r\n",
        body_bytes.len()
    ));
    let _ = stream.write_all(head.as_bytes());
    let _ = stream.write_all(body_bytes);
}

fn is_hop_by_hop_header(lower_name: &str) -> bool {
    matches!(
        lower_name,
        "connection"
            | "keep-alive"
            | "proxy-authenticate"
            | "proxy-authorization"
            | "proxy-connection"
            | "te"
            | "trailer"
            | "transfer-encoding"
            | "upgrade"
    )
}

/// Match every auth/credential header name that MUST be stripped from sandbox traffic.
pub fn is_stripped_auth_header(lower_name: &str) -> bool {
    matches!(
        lower_name,
        "authorization"
            | "proxy-authorization"
            | "cookie"
            | "x-api-key"
            | "api-key"
            | "private-token"
            | "x-auth-token"
    ) || lower_name.contains("auth")
        || lower_name.contains("token")
        || lower_name.contains("secret")
        || lower_name.contains("key")
}

fn collect_stripped_auth_headers(headers: &[(String, String)]) -> Vec<String> {
    let mut set = BTreeSet::new();
    for (k, _) in headers {
        let kl = k.trim().to_ascii_lowercase();
        if is_stripped_auth_header(&kl) {
            set.insert(kl);
        }
    }
    set.into_iter().collect()
}

fn is_hard_denied_host(lower: &str) -> bool {
    matches!(
        lower,
        "169.254.169.254"
            | "169.254.170.2"
            | "metadata.google.internal"
            | "metadata"
            | "fd00:ec2::254"
            | "0.0.0.0"
    ) || lower.starts_with("169.254.")
        || lower
            .parse::<IpAddr>()
            .is_ok_and(|ip| !ip.is_loopback() && is_forbidden_upstream_ip(ip))
}

fn parse_proxy_target(
    method: &str,
    target: &str,
    headers: &[(String, String)],
) -> Option<(String, u16, String)> {
    if method.eq_ignore_ascii_case("CONNECT") {
        let (h, p) = split_host_port(target, 443)?;
        return Some((h, p, String::new()));
    }
    if let Some(rest) = target
        .strip_prefix("http://")
        .or_else(|| target.strip_prefix("https://"))
    {
        let default_port = if target.starts_with("https://") {
            443
        } else {
            80
        };
        let (authority, path) = match rest.find('/') {
            Some(idx) => (&rest[..idx], &rest[idx..]),
            None => (rest, "/"),
        };
        if authority.contains('@') {
            return None;
        }
        let (h, p) = split_host_port(authority, default_port)?;
        return Some((h, p, path.to_string()));
    }
    let host_hdr = headers
        .iter()
        .find(|(k, _)| k.eq_ignore_ascii_case("host"))
        .map(|(_, v)| v.as_str())?;
    let (h, p) = split_host_port(host_hdr, 80)?;
    Some((h, p, target.to_string()))
}

fn split_host_port(authority: &str, default_port: u16) -> Option<(String, u16)> {
    let authority = authority.trim();
    if authority.is_empty() || authority.contains('@') {
        return None;
    }
    if let Some(rest) = authority.strip_prefix('[') {
        let end = rest.find(']')?;
        let host = &rest[..end];
        let port = rest[end + 1..]
            .strip_prefix(':')
            .and_then(|p| p.parse::<u16>().ok())
            .unwrap_or(default_port);
        return Some((host.to_string(), port));
    }
    if let Some((h, p)) = authority.rsplit_once(':') {
        if let Ok(port) = p.parse::<u16>() {
            return Some((h.to_string(), port));
        }
    }
    Some((authority.to_string(), default_port))
}

fn sanitize_target(raw: &str) -> String {
    raw.chars()
        .filter(|c| !c.is_control() && !c.is_whitespace())
        .take(128)
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn forbidden_upstream_ip_catches_metadata_loopback_private_and_v4_mapped_v6() {
        assert!(is_forbidden_upstream_ip("169.254.169.254".parse().unwrap()));
        assert!(is_forbidden_upstream_ip(
            "::ffff:169.254.169.254".parse().unwrap()
        ));
        assert!(is_forbidden_upstream_ip("127.0.0.1".parse().unwrap()));
        assert!(is_forbidden_upstream_ip("127.0.0.2".parse().unwrap()));
        assert!(is_forbidden_upstream_ip(
            "::ffff:127.0.0.1".parse().unwrap()
        ));
        assert!(is_forbidden_upstream_ip("::1".parse().unwrap()));
        assert!(is_forbidden_upstream_ip("fd00:ec2::254".parse().unwrap()));
        assert!(is_forbidden_upstream_ip("fe80::1".parse().unwrap()));
        assert!(is_forbidden_upstream_ip("10.0.0.1".parse().unwrap()));
        assert!(is_forbidden_upstream_ip("192.168.1.1".parse().unwrap()));
        assert!(!is_forbidden_upstream_ip("1.1.1.1".parse().unwrap()));
    }

    #[test]
    fn proxy_blocks_metadata_unlisted_ports_connect_and_transfer_encoding() {
        let dir = tempdir().unwrap();
        let mut allowed = BTreeMap::new();
        allowed.insert("pg".to_string(), 54321);
        let px = SandboxProxy::start("testrun1", dir.path(), &allowed).unwrap();

        let send = |raw_req: &str| -> String {
            let mut s = TcpStream::connect(("127.0.0.1", px.tcp_port())).unwrap();
            let _ = s.set_read_timeout(Some(Duration::from_secs(2)));
            s.write_all(raw_req.as_bytes()).unwrap();
            let mut resp = String::new();
            let _ = s.read_to_string(&mut resp);
            resp
        };

        assert!(send(
            "GET http://169.254.169.254/latest/ HTTP/1.1\r\nHost: 169.254.169.254\r\n\r\n"
        )
        .contains("403"));
        assert!(
            send("GET http://example.com/ HTTP/1.1\r\nHost: example.com\r\n\r\n").contains("403")
        );
        assert!(
            send("CONNECT api.stripe.com:443 HTTP/1.1\r\nHost: api.stripe.com:443\r\n\r\n")
                .contains("403")
        );
        assert!(send("POST http://api.stripe.com/ HTTP/1.1\r\nHost: api.stripe.com\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n").contains("400"));
        assert!(
            send("GET http://api.stripe.com/ HTTP/1.1\r\nHost: evil.com\r\n\r\n").contains("400")
        );
    }

    #[test]
    fn authorize_proxy_call_enforces_order_effective_caps_stripping_and_masking() {
        let approval = ProxyApproval {
            need: "stripe".to_string(),
            repo: "/repo/app".to_string(),
            connected: true,
            repo_linked: true,
            server_signed: true,
            approved_hosts: vec!["api.stripe.com".to_string()],
            approved_limits: Some(TestApiLimits {
                max_calls_per_run: 15,
                max_calls_per_24h: 80,
            }),
        };
        let req = ProxyRequestInfo {
            repo: "/repo/app".to_string(),
            host: "api.stripe.com".to_string(),
            headers: vec![
                ("Authorization".to_string(), "Bearer evil".to_string()),
                ("X-API-Key".to_string(), "bad".to_string()),
            ],
        };
        let dec = authorize_proxy_call(
            Some(&approval),
            &req,
            Some(TestApiLimits {
                max_calls_per_run: 10,
                max_calls_per_24h: 60,
            }),
            Some(TestApiLimits {
                max_calls_per_run: 5,
                max_calls_per_24h: 100,
            }),
            Some(TestApiLimits {
                max_calls_per_run: 10,
                max_calls_per_24h: 40,
            }),
            0,
            3,
            Some("sk_test_secret_1"),
            Some("Bearer sk_test_secret_1"),
        );
        assert!(dec.allowed);
        assert_eq!(dec.effective_caps.per_run, 5);
        assert_eq!(dec.effective_caps.per_24h, 40);
        assert_eq!(dec.effective_caps.remaining_24h, 36);
        assert_eq!(dec.stripped_headers, vec!["authorization", "x-api-key"]);
        assert_eq!(dec.masked_log.as_deref(), Some("Bearer [REDACTED]"));
    }
}
