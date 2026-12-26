// Prompt: prompts/cli/live-local-sandbox.prompt.md

//! Real throwaway OS / VM / native Windows sandbox orchestration:
//! - macOS Seatbelt (`sandbox-exec -p <profile>`)
//! - Linux Bubblewrap (`bwrap`)
//! - Native Windows AppContainer + restricted token + Job Object (when ready)
//! - Locked container fallback (`docker run --network none --read-only --cap-drop ALL`)
//! - VM isolation (`--sandbox vm` / untrusted repos, strictly zero silent downgrade to OS)
//! - Always-on fail-closed self-test, disposable copy, outside-sandbox proxy, and container reclaim

pub mod bwrap;
pub mod docker;
pub mod proxy;
pub mod seatbelt;
pub mod self_test;
pub mod vm;
pub mod windows;
pub mod workspace;

pub use docker::validate_safe_container_ro_mount;
pub use proxy::{
    authorize_proxy_call, is_forbidden_upstream_ip, mask_secret_text, EffectiveCaps, ProxyApproval,
    ProxyDecision, ProxyRequestInfo, SandboxAttempt, SandboxAttemptKind, SandboxDisposition,
    SandboxProxy, TestApiProxyRoute,
};
pub use self_test::{run_sandbox_self_test, ProbeOutcome, SelfTestReport};
pub use vm::{
    cleanup_vm_workspace, copy_vm_reports_back, is_valid_lima_instance_name, prepare_vm_backend,
    VmBackendInfo,
};
pub use windows::{
    probe_windows_appcontainer_ready, WindowsSandboxPlan, WINDOWS_REQUIRED_CANARIES,
};
pub use workspace::{DisposableWorkspace, UntrustedReportArtifact};

use super::slots::reclaim_docker_containers_for_run;
#[cfg(target_os = "linux")]
use bwrap::probe_bwrap_startup;
use bwrap::{run_in_bwrap_with_stdin, BwrapConfig};
use docker::{
    ensure_locked_docker_runner_image, run_in_locked_docker_with_stdin, LockedDockerConfig,
};
use pdd_core::live_local::{
    canonical_repo_identity, find_host_tool_outside_repo, read_sandbox_attestation,
};
use pdd_infra::redact::{known_secret_values, redact_secrets};
use pdd_infra::subprocess::ExecResult;
use seatbelt::{run_in_seatbelt_with_stdin, SeatbeltPolicy};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// Requested isolation boundary mode (`os` or `vm`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SandboxMode {
    Os,
    Vm,
}

impl SandboxMode {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Os => "os",
            Self::Vm => "vm",
        }
    }
}

/// Active verified sandbox backend selected by PDD (zero unsandboxed bypass backend!).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SandboxBackend {
    Seatbelt,
    Bwrap,
    WindowsAppContainer,
    LockedDocker,
    Vm,
}

impl SandboxBackend {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Self::Seatbelt => "seatbelt",
            Self::Bwrap => "bwrap",
            Self::WindowsAppContainer => "windows-appcontainer",
            Self::LockedDocker => "locked-docker",
            Self::Vm => "vm",
        }
    }

    pub const fn mode(&self) -> SandboxMode {
        match self {
            Self::Vm => SandboxMode::Vm,
            _ => SandboxMode::Os,
        }
    }
}

/// Why sandbox preparation refused to run any project command.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrepareFailure {
    Unavailable,
    SelfTestFailed,
    VmUnavailable,
    VmSelfTestFailed,
}

/// Captured, secret-redacted output of a single sandboxed command execution.
#[derive(Debug, Clone)]
pub struct SandboxedExecOutput {
    ok: bool,
    exit_code: Option<i32>,
    timed_out: bool,
    stdout: String,
    stderr: String,
}

impl SandboxedExecOutput {
    pub const fn ok(&self) -> bool {
        self.ok
    }

    pub const fn exit_code(&self) -> Option<i32> {
        self.exit_code
    }

    pub const fn timed_out(&self) -> bool {
        self.timed_out
    }

    pub fn stdout(&self) -> &str {
        &self.stdout
    }

    pub fn stderr(&self) -> &str {
        &self.stderr
    }
}

/// Prepared, fail-closed sandbox instance owning disposable workspace + proxy + container reclaim.
pub struct SandboxRunner {
    backend: SandboxBackend,
    run_id: String,
    env: BTreeMap<String, String>,
    workspace: DisposableWorkspace,
    proxy: Option<SandboxProxy>,
    real_home: PathBuf,
    real_repo_root: PathBuf,
    bwrap_bin: Option<PathBuf>,
    docker_bin: Option<PathBuf>,
    docker_image: Option<String>,
    vm_info: Option<VmBackendInfo>,
    allowed_local_ports: Vec<u16>,
    allowed_bind_ports: Vec<u16>,
    extra_ro_dirs: Vec<PathBuf>,
    extra_ro_tool_files: Vec<(String, PathBuf)>,
    extra_secrets: Vec<String>,
}

impl SandboxRunner {
    /// Prepare a disposable OS sandbox (P0-compatible entry point; refuses `unsafe_no_sandbox`).
    pub fn prepare(
        run_id: &str,
        repo_root: &Path,
        env: &BTreeMap<String, String>,
        allowed_endpoints: &BTreeMap<String, u16>,
        extra_ro_dirs: Vec<PathBuf>,
        unsafe_no_sandbox: bool,
    ) -> Result<Self, (PrepareFailure, String)> {
        Self::prepare_with_mode(
            run_id,
            repo_root,
            env,
            allowed_endpoints,
            Vec::new(),
            extra_ro_dirs,
            SandboxMode::Os,
            unsafe_no_sandbox,
        )
    }

    /// Prepare a disposable OS or VM sandbox with optional outside-sandbox `test-api` routes.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare_with_mode(
        run_id: &str,
        repo_root: &Path,
        env: &BTreeMap<String, String>,
        allowed_endpoints: &BTreeMap<String, u16>,
        test_api_routes: Vec<TestApiProxyRoute>,
        extra_ro_dirs: Vec<PathBuf>,
        requested_mode: SandboxMode,
        unsafe_no_sandbox: bool,
    ) -> Result<Self, (PrepareFailure, String)> {
        Self::prepare_with_mode_and_owners(
            run_id,
            repo_root,
            env,
            allowed_endpoints,
            &BTreeMap::new(),
            test_api_routes,
            extra_ro_dirs,
            requested_mode,
            unsafe_no_sandbox,
        )
    }

    /// Prepare a disposable OS or VM sandbox with explicit spawn endpoint-to-need ownership
    /// mapping and optional outside-sandbox `test-api` routes.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare_with_mode_and_owners(
        run_id: &str,
        repo_root: &Path,
        env: &BTreeMap<String, String>,
        allowed_endpoints: &BTreeMap<String, u16>,
        endpoint_owners: &BTreeMap<String, String>,
        test_api_routes: Vec<TestApiProxyRoute>,
        extra_ro_dirs: Vec<PathBuf>,
        requested_mode: SandboxMode,
        unsafe_no_sandbox: bool,
    ) -> Result<Self, (PrepareFailure, String)> {
        if unsafe_no_sandbox {
            return Err((
                PrepareFailure::Unavailable,
                "--unsafe-no-sandbox is forbidden; local proof requires verified sandbox isolation."
                    .to_string(),
            ));
        }

        #[cfg(any(test, debug_assertions))]
        if requested_mode == SandboxMode::Os
            && env
                .get("PDD_TEST_SANDBOX_UNAVAILABLE")
                .is_some_and(|v| v == "1")
        {
            return Err((
                PrepareFailure::Unavailable,
                "sandbox marked unavailable".to_string(),
            ));
        }

        let real_home = resolve_real_home(env);
        let real_repo_root =
            std::fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
        let repo_identity = canonical_repo_identity(&real_repo_root);
        let workspace = DisposableWorkspace::prepare(&real_repo_root, run_id).map_err(|e| {
            let kind = if requested_mode == SandboxMode::Vm {
                PrepareFailure::VmUnavailable
            } else {
                PrepareFailure::Unavailable
            };
            (kind, e)
        })?;

        let mut extra_secrets = known_secret_values(env, &[]);
        for route in &test_api_routes {
            if !route.secret_value.is_empty() {
                extra_secrets.push(route.secret_value.clone());
            }
        }

        let proxy = SandboxProxy::start_with_test_apis_and_owners(
            run_id,
            &repo_identity,
            workspace.sock_dir(),
            allowed_endpoints,
            endpoint_owners,
            test_api_routes,
            env,
        )
        .map_err(|e| {
            let kind = if requested_mode == SandboxMode::Vm {
                PrepareFailure::VmUnavailable
            } else {
                PrepareFailure::Unavailable
            };
            (kind, e)
        })?;

        let mut ep_map = BTreeMap::new();
        for (name, &port) in allowed_endpoints {
            ep_map.insert(format!("{name}.tcp"), format!("127.0.0.1:{port}"));
        }
        proxy.write_socket_endpoints(&mut ep_map);
        let _ = workspace.write_endpoints_map(&ep_map);

        let selected = if requested_mode == SandboxMode::Vm {
            match prepare_vm_backend(
                &real_repo_root,
                workspace.work_dir(),
                workspace.endpoints_file(),
                run_id,
                env,
            ) {
                Ok(vm_info) => SelectedBackend {
                    backend: SandboxBackend::Vm,
                    bwrap_bin: None,
                    docker_bin: None,
                    docker_image: None,
                    vm_info: Some(vm_info),
                },
                Err(detail) => {
                    proxy.revoke();
                    let _ = workspace.cleanup();
                    return Err((PrepareFailure::VmUnavailable, detail));
                }
            }
        } else {
            select_working_backend(&real_repo_root, env)?
        };

        // Fail closed against any silent VM -> OS downgrade.
        if requested_mode == SandboxMode::Vm && selected.backend.mode() != SandboxMode::Vm {
            proxy.revoke();
            let _ = workspace.cleanup();
            return Err((
                PrepareFailure::VmUnavailable,
                "Refusing silent downgrade from VM to OS sandbox.".to_string(),
            ));
        }

        let SelectedBackend {
            backend,
            bwrap_bin,
            docker_bin,
            docker_image,
            vm_info,
        } = selected;

        let allowed_local_ports: Vec<u16> = allowed_endpoints.values().copied().collect();

        let runner = Self {
            backend,
            run_id: run_id.to_string(),
            env: env.clone(),
            workspace,
            proxy: Some(proxy),
            real_home: real_home.clone(),
            real_repo_root,
            bwrap_bin,
            docker_bin,
            docker_image,
            vm_info,
            allowed_local_ports,
            allowed_bind_ports: Vec::new(),
            extra_ro_dirs,
            extra_ro_tool_files: Vec::new(),
            extra_secrets,
        };

        let attestation_key = runner.attestation_backend_key();
        let force_retest = {
            #[cfg(any(test, debug_assertions))]
            {
                env.get("PDD_TEST_SANDBOX_SELF_TEST_FAIL")
                    .is_some_and(|v| v == "1")
                    || env
                        .get("PDD_LIVE_LOCAL_FORCE_SELF_TEST")
                        .is_some_and(|v| v == "1")
            }
            #[cfg(not(any(test, debug_assertions)))]
            {
                env.get("PDD_LIVE_LOCAL_FORCE_SELF_TEST")
                    .is_some_and(|v| v == "1")
            }
        };
        let cached_ok = !force_retest
            && read_sandbox_attestation(&attestation_key, env).is_some_and(|att| att.passed);
        if !cached_ok {
            let report = runner.run_self_test(env);
            if !report.passed {
                let _ = runner.release();
                let failure = if requested_mode == SandboxMode::Vm {
                    PrepareFailure::VmSelfTestFailed
                } else {
                    PrepareFailure::SelfTestFailed
                };
                let failed_detail = report
                    .probes
                    .iter()
                    .filter(|p| !p.passed)
                    .map(|p| format!("{}: {}", p.name, p.detail))
                    .collect::<Vec<_>>()
                    .join("; ");
                return Err((
                    failure,
                    format!(
                        "sandbox self-test failed for {} ({failed_detail})",
                        report.backend
                    ),
                ));
            }
        }

        Ok(runner)
    }

    pub const fn backend(&self) -> SandboxBackend {
        self.backend
    }

    pub const fn mode(&self) -> SandboxMode {
        self.backend.mode()
    }

    /// Unified attestation backend key matching `pdd doctor` (`vm-lima`, `seatbelt`, `bwrap`, `locked-docker`).
    pub fn attestation_backend_key(&self) -> String {
        if let Some(ref vm) = self.vm_info {
            return vm.name().to_string();
        }
        self.backend.as_str().to_string()
    }

    pub fn scratch_root(&self) -> &Path {
        self.workspace.root()
    }

    pub fn work_dir(&self) -> &Path {
        self.workspace.work_dir()
    }

    /// Attach verified read-only host tool binaries declared in `pdd.json` for `locked-docker`
    /// parity (resolves tool identities internally so callers never manipulate raw mount lists).
    pub fn attach_declared_host_tools(
        &mut self,
        decl: &pdd_core::live_local::LiveLocalDeclarations,
        snapshot: &pdd_core::live_local::HostReadinessSnapshot,
    ) {
        self.extra_ro_tool_files = decl
            .needs()
            .iter()
            .filter_map(|(id, spec)| match spec {
                pdd_core::live_local::NeedSpec::Tool { binary } => snapshot
                    .tool_identities()
                    .get(id)
                    .map(|ident| (binary.clone(), PathBuf::from(ident.path()))),
                _ => None,
            })
            .collect();
    }

    pub fn ensure_postgres_socket_for_need(&mut self, need_id: &str) {
        if let Some(ref mut px) = self.proxy {
            px.ensure_postgres_uds_for_endpoint(need_id);
        }
    }

    /// Return the non-builtin host tool binary names mounted read-only at `/pdd-tools/<bin>`.
    pub fn mounted_ro_tool_names(&self) -> Vec<String> {
        self.extra_ro_tool_files
            .iter()
            .filter(|(bin, _)| !pdd_core::live_local::is_locked_docker_builtin_tool(bin, None))
            .map(|(bin, _)| bin.clone())
            .collect()
    }

    /// Atomically configure active clause attribution, proxy need isolation, and
    /// sandbox-internal loopback bind ports for the clause about to execute.
    pub fn enter_clause_scope(
        &mut self,
        clauses: Vec<String>,
        allowed_needs: Option<BTreeSet<String>>,
        bind_ports: Vec<u16>,
    ) {
        if let Some(ref px) = self.proxy {
            px.set_active_clauses(clauses);
            px.set_active_clause_needs(allowed_needs);
        }
        self.allowed_bind_ports = bind_ports;
    }

    pub fn drain_blocked_attempts(&self) -> Vec<SandboxAttempt> {
        self.proxy
            .as_ref()
            .map(SandboxProxy::drain_attempts)
            .unwrap_or_default()
    }

    /// Execute the full controller-owned fail-closed self-test suite on this sandbox.
    pub fn run_self_test(&self, env: &BTreeMap<String, String>) -> SelfTestReport {
        let exec_fn =
            |prog: &str, args: &[String], timeout_ms: u64| self.exec_probe(prog, args, timeout_ms);
        let att_key = self.attestation_backend_key();
        run_sandbox_self_test(
            &att_key,
            self.backend == SandboxBackend::Seatbelt,
            self.proxy.as_ref(),
            &exec_fn,
            &self.real_home,
            env,
        )
    }

    /// Assemble the minimal, credential-free environment passed into the sandbox.
    pub fn build_clean_env(
        &self,
        extra_env: &BTreeMap<String, String>,
    ) -> BTreeMap<String, String> {
        let mut env = BTreeMap::new();
        let (home_val, tmp_val, report_val, ep_val) = match self.backend {
            SandboxBackend::Bwrap | SandboxBackend::LockedDocker => (
                "/home/pdd".to_string(),
                "/tmp".to_string(),
                "/report".to_string(),
                "/pdd/endpoints.json".to_string(),
            ),
            SandboxBackend::Vm => {
                if let Some(ref vm_info) = self.vm_info {
                    (
                        vm_info.guest_home_dir(),
                        vm_info.guest_tmp_dir(),
                        vm_info.guest_report_dir(),
                        vm_info.guest_endpoints_file(),
                    )
                } else {
                    (
                        "/tmp/pdd-vm/h".to_string(),
                        "/tmp/pdd-vm/t".to_string(),
                        "/tmp/pdd-vm/r".to_string(),
                        "/tmp/pdd-vm/e.json".to_string(),
                    )
                }
            }
            SandboxBackend::Seatbelt | SandboxBackend::WindowsAppContainer => (
                self.workspace.home_dir().to_string_lossy().into_owned(),
                self.workspace.tmp_dir().to_string_lossy().into_owned(),
                self.workspace.report_dir().to_string_lossy().into_owned(),
                self.workspace
                    .endpoints_file()
                    .to_string_lossy()
                    .into_owned(),
            ),
        };
        env.insert("HOME".to_string(), home_val);
        env.insert("TMPDIR".to_string(), tmp_val);
        env.insert(
            "PATH".to_string(),
            "/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin".to_string(),
        );
        env.insert("PDD_SANDBOX".to_string(), "1".to_string());
        env.insert(
            "PDD_SANDBOX_MODE".to_string(),
            self.mode().as_str().to_string(),
        );
        env.insert("PDD_RUN_ID".to_string(), self.run_id.clone());
        env.insert("PDD_REPORT_DIR".to_string(), report_val);
        env.insert("PDD_ENDPOINTS_FILE".to_string(), ep_val);
        env.insert("GIT_CONFIG_NOSYSTEM".to_string(), "1".to_string());
        env.insert("GIT_TERMINAL_PROMPT".to_string(), "0".to_string());
        env.insert("GIT_PAGER".to_string(), "cat".to_string());
        env.insert("GIT_CONFIG_COUNT".to_string(), "1".to_string());
        env.insert("GIT_CONFIG_KEY_0".to_string(), "safe.directory".to_string());
        env.insert(
            "GIT_CONFIG_VALUE_0".to_string(),
            match self.backend {
                SandboxBackend::Bwrap | SandboxBackend::LockedDocker => "/work".to_string(),
                _ => self.workspace.work_dir().to_string_lossy().into_owned(),
            },
        );
        env.insert("LC_ALL".to_string(), "C".to_string());

        if let Some(px) = &self.proxy {
            if matches!(
                self.backend,
                SandboxBackend::Seatbelt | SandboxBackend::WindowsAppContainer
            ) {
                env.insert("HTTP_PROXY".to_string(), px.http_proxy_url());
                env.insert("HTTPS_PROXY".to_string(), px.http_proxy_url());
            }
            if self.backend != SandboxBackend::Vm {
                let use_container_paths = matches!(
                    self.backend,
                    SandboxBackend::Bwrap | SandboxBackend::LockedDocker
                );
                px.write_socket_env(use_container_paths, &mut env);
            }
        }
        for (k, v) in extra_env {
            env.insert(k.clone(), v.clone());
        }
        env
    }

    /// Execute a command inside the isolated sandbox with secret-redacted output.
    pub fn run_command(
        &self,
        program: &str,
        args: &[String],
        extra_env: &BTreeMap<String, String>,
        timeout_ms: u64,
    ) -> Result<SandboxedExecOutput, String> {
        self.run_command_with_stdin(program, args, extra_env, None, None, timeout_ms)
    }

    /// Execute a command inside the isolated sandbox with optional literal stdin and
    /// safe relative `cwd` inside the disposable workspace copy.
    pub fn run_command_with_stdin(
        &self,
        program: &str,
        args: &[String],
        extra_env: &BTreeMap<String, String>,
        stdin_bytes: Option<&[u8]>,
        rel_cwd: Option<&str>,
        timeout_ms: u64,
    ) -> Result<SandboxedExecOutput, String> {
        let clean_env = self.build_clean_env(extra_env);
        let raw = self.exec_raw(program, args, &clean_env, stdin_bytes, rel_cwd, timeout_ms)?;
        Ok(SandboxedExecOutput {
            ok: raw.ok(),
            exit_code: raw.exit_code(),
            timed_out: raw.timed_out(),
            stdout: redact_secrets(raw.stdout(), &self.extra_secrets),
            stderr: redact_secrets(raw.stderr(), &self.extra_secrets),
        })
    }

    pub(crate) fn exec_probe(
        &self,
        program: &str,
        args: &[String],
        timeout_ms: u64,
    ) -> Result<ExecResult, String> {
        let clean_env = self.build_clean_env(&BTreeMap::new());
        self.exec_raw(program, args, &clean_env, None, None, timeout_ms)
    }

    fn resolve_seatbelt_cwd(&self, rel_cwd: Option<&str>) -> Result<PathBuf, String> {
        let base = std::fs::canonicalize(self.workspace.work_dir())
            .unwrap_or_else(|_| self.workspace.work_dir().to_path_buf());
        let Some(raw) = rel_cwd
            .map(str::trim)
            .filter(|s| !s.is_empty() && *s != ".")
        else {
            return Ok(base);
        };
        if raw.starts_with('/')
            || raw.contains('\\')
            || raw.contains('\0')
            || raw
                .split('/')
                .any(|s| s.is_empty() || s == "." || s == "..")
        {
            return Err("invalid relative cwd outside disposable workspace".to_string());
        }
        let target =
            std::fs::canonicalize(base.join(raw)).map_err(|e| format!("invalid cwd {raw}: {e}"))?;
        if !target.starts_with(&base) || !target.is_dir() {
            return Err("cwd escapes disposable workspace".to_string());
        }
        Ok(target)
    }

    fn exec_raw(
        &self,
        program: &str,
        args: &[String],
        clean_env: &BTreeMap<String, String>,
        stdin_bytes: Option<&[u8]>,
        rel_cwd: Option<&str>,
        timeout_ms: u64,
    ) -> Result<ExecResult, String> {
        match self.backend {
            SandboxBackend::Seatbelt => {
                let policy = SeatbeltPolicy {
                    sandbox_root: self.workspace.root(),
                    real_home: &self.real_home,
                    real_repo_root: &self.real_repo_root,
                    proxy_port: self.proxy.as_ref().map(SandboxProxy::tcp_port),
                    allowed_local_ports: &self.allowed_local_ports,
                    allowed_bind_ports: &self.allowed_bind_ports,
                    extra_ro_tool_dirs: &self.extra_ro_dirs,
                };
                let cwd = self.resolve_seatbelt_cwd(rel_cwd)?;
                run_in_seatbelt_with_stdin(
                    &policy,
                    &cwd,
                    program,
                    args,
                    clean_env,
                    stdin_bytes,
                    timeout_ms,
                )
            }
            SandboxBackend::Bwrap => {
                let bwrap_bin = self
                    .bwrap_bin
                    .as_deref()
                    .ok_or_else(|| "missing bwrap binary".to_string())?;
                let cfg = BwrapConfig {
                    bwrap_bin,
                    workspace: &self.workspace,
                    extra_ro_dirs: &self.extra_ro_dirs,
                    real_home: &self.real_home,
                    real_repo_root: &self.real_repo_root,
                };
                run_in_bwrap_with_stdin(
                    &cfg,
                    program,
                    args,
                    clean_env,
                    stdin_bytes,
                    rel_cwd,
                    timeout_ms,
                )
            }
            SandboxBackend::LockedDocker => {
                let docker_bin = self
                    .docker_bin
                    .as_deref()
                    .ok_or_else(|| "missing docker binary".to_string())?;
                let runner_image_ref = self
                    .docker_image
                    .as_deref()
                    .ok_or_else(|| "missing pinned docker runner image".to_string())?;
                let cfg = LockedDockerConfig {
                    docker_bin,
                    runner_image_ref,
                    run_id: &self.run_id,
                    workspace: &self.workspace,
                    real_home: &self.real_home,
                    real_repo_root: &self.real_repo_root,
                    extra_ro_dirs: &self.extra_ro_dirs,
                    extra_ro_tool_files: &self.extra_ro_tool_files,
                };
                run_in_locked_docker_with_stdin(
                    &cfg,
                    program,
                    args,
                    clean_env,
                    stdin_bytes,
                    rel_cwd,
                    timeout_ms,
                )
            }
            SandboxBackend::Vm => {
                let info = self
                    .vm_info
                    .as_ref()
                    .ok_or_else(|| "missing VM backend info".to_string())?;
                vm::run_in_vm(info, program, args, clean_env, timeout_ms)
            }
            SandboxBackend::WindowsAppContainer => {
                #[cfg(target_os = "windows")]
                {
                    let plan = WindowsSandboxPlan::build(
                        &self.run_id,
                        self.workspace.work_dir(),
                        self.workspace.home_dir(),
                        self.workspace.report_dir(),
                        &self.real_home,
                        &self.real_repo_root,
                        self.proxy.as_ref().map(|p| p.http_proxy_url()).as_deref(),
                    );
                    windows::run_in_windows_sandbox(&plan, program, args, timeout_ms)
                }
                #[cfg(not(target_os = "windows"))]
                {
                    Err("Windows AppContainer sandbox is only available on Windows.".to_string())
                }
            }
        }
    }

    pub fn collect_untrusted_reports(&self) -> Vec<UntrustedReportArtifact> {
        if self.backend == SandboxBackend::Vm {
            if let Some(ref vm_info) = self.vm_info {
                copy_vm_reports_back(vm_info, self.workspace.report_dir());
            }
        }
        self.workspace
            .collect_untrusted_reports(&self.extra_secrets)
    }

    fn reclaim_backend_resources(&self) {
        if self.backend == SandboxBackend::LockedDocker {
            reclaim_docker_containers_for_run(&self.run_id, &self.env);
        }
        if let Some(ref vm_info) = self.vm_info {
            cleanup_vm_workspace(vm_info);
        }
    }

    pub fn release(&self) -> Result<(), String> {
        if let Some(ref px) = self.proxy {
            px.revoke();
        }
        self.reclaim_backend_resources();
        self.workspace.cleanup()
    }
}

impl Drop for SandboxRunner {
    fn drop(&mut self) {
        if let Some(ref px) = self.proxy {
            px.revoke();
        }
        self.reclaim_backend_resources();
    }
}

struct SelectedBackend {
    backend: SandboxBackend,
    bwrap_bin: Option<PathBuf>,
    docker_bin: Option<PathBuf>,
    docker_image: Option<String>,
    vm_info: Option<VmBackendInfo>,
}

fn select_working_backend(
    repo_root: &Path,
    env: &BTreeMap<String, String>,
) -> Result<SelectedBackend, (PrepareFailure, String)> {
    #[cfg(target_os = "macos")]
    {
        if Path::new("/usr/bin/sandbox-exec").is_file() {
            return Ok(SelectedBackend {
                backend: SandboxBackend::Seatbelt,
                bwrap_bin: None,
                docker_bin: None,
                docker_image: None,
                vm_info: None,
            });
        }
    }

    #[cfg(target_os = "linux")]
    {
        if let Some(bwrap_id) = find_host_tool_outside_repo("bwrap", repo_root, env) {
            let bwrap_path = PathBuf::from(bwrap_id.path());
            if probe_bwrap_startup(&bwrap_path).is_ok() {
                return Ok(SelectedBackend {
                    backend: SandboxBackend::Bwrap,
                    bwrap_bin: Some(bwrap_path),
                    docker_bin: None,
                    docker_image: None,
                    vm_info: None,
                });
            }
        }
    }

    #[cfg(target_os = "windows")]
    {
        if probe_windows_appcontainer_ready() {
            return Ok(SelectedBackend {
                backend: SandboxBackend::WindowsAppContainer,
                bwrap_bin: None,
                docker_bin: None,
                docker_image: None,
                vm_info: None,
            });
        }
    }

    if let Some(docker_id) = find_host_tool_outside_repo("docker", repo_root, env) {
        let docker_path = PathBuf::from(docker_id.path());
        if let Some(img_ref) = ensure_locked_docker_runner_image(&docker_path, repo_root, env) {
            return Ok(SelectedBackend {
                backend: SandboxBackend::LockedDocker,
                bwrap_bin: None,
                docker_bin: Some(docker_path),
                docker_image: Some(img_ref),
                vm_info: None,
            });
        }
    }

    Err((
        PrepareFailure::Unavailable,
        "No working OS sandbox backend (Seatbelt, bwrap, Windows AppContainer, or pinned locked Docker container) is available."
            .to_string(),
    ))
}

fn resolve_real_home(env: &BTreeMap<String, String>) -> PathBuf {
    env.get("HOME")
        .or_else(|| env.get("USERPROFILE"))
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("/nonexistent-home"))
}
