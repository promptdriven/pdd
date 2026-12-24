// Prompt: prompts/cli/live-local-sandbox.prompt.md

//! VM isolation backend (`--sandbox vm` and untrusted repositories).
//!
//! Strictly requires a real hypervisor/VM boundary (`limactl`, `tart`, `vfkit`,
//! `firecracker`, or `qemu-system-*`) returning `mode == "vm"`. Never silently
//! downgrades to an OS sandbox (`Seatbelt`, `bwrap`, or `locked-docker`).

use pdd_core::live_local::detect_vm_sandbox_backend_readonly;
use pdd_infra::subprocess::{run_prepared_command, ExecResult};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Validate `PDD_LIMA_INSTANCE` strictly against `^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$`
/// (prevents leading `-flag`, `:` host:path injection, path traversal, or whitespace).
pub fn is_valid_lima_instance_name(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() || bytes.len() > 64 {
        return false;
    }
    if !bytes[0].is_ascii_alphanumeric() {
        return false;
    }
    bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'.' || b == b'_' || b == b'-')
}

/// Discovered VM runtime details for a run (stores `lima_instance` separately from `run_id`,
/// with explicit guest-side disposable directories `/tmp/pdd-vm-<run_id>/{w,h,t,r,e.json}`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VmBackendInfo {
    name: String,
    binary: PathBuf,
    lima_instance: String,
    run_id: String,
    guest_root: String,
}

impl VmBackendInfo {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn binary(&self) -> &Path {
        &self.binary
    }

    pub fn lima_instance(&self) -> &str {
        &self.lima_instance
    }

    pub fn run_id(&self) -> &str {
        &self.run_id
    }

    pub fn guest_root(&self) -> &str {
        &self.guest_root
    }

    pub fn guest_work_dir(&self) -> String {
        format!("{}/w", self.guest_root)
    }

    pub fn guest_home_dir(&self) -> String {
        format!("{}/h", self.guest_root)
    }

    pub fn guest_tmp_dir(&self) -> String {
        format!("{}/t", self.guest_root)
    }

    pub fn guest_report_dir(&self) -> String {
        format!("{}/r", self.guest_root)
    }

    pub fn guest_endpoints_file(&self) -> String {
        format!("{}/e.json", self.guest_root)
    }
}

/// Probe whether a conforming VM runtime is installed and booted for isolated runs.
/// Stages the disposable workspace into `/tmp/pdd-vm-<run_id>/{w,h,t,r,e.json}` inside
/// the VM guest. Fails closed with `Err` whenever no VM runtime can start or `PDD_LIMA_INSTANCE`
/// is invalid — never falls back to OS isolation.
pub fn prepare_vm_backend(
    repo_root: &Path,
    work_dir: &Path,
    endpoints_file: &Path,
    run_id: &str,
    env: &BTreeMap<String, String>,
) -> Result<VmBackendInfo, String> {
    #[cfg(any(test, debug_assertions))]
    if env
        .get("PDD_TEST_VM_SANDBOX_UNAVAILABLE")
        .is_some_and(|v| v == "1")
    {
        return Err("VM sandbox unavailable".to_string());
    }

    if let Some(raw_inst) = env.get("PDD_LIMA_INSTANCE") {
        let trimmed = raw_inst.trim();
        if !trimmed.is_empty() && !is_valid_lima_instance_name(trimmed) {
            return Err(format!(
                "Invalid PDD_LIMA_INSTANCE \"{trimmed}\": must match ^[A-Za-z0-9][A-Za-z0-9._-]{{0,63}}$."
            ));
        }
    }

    let Some(backend_name) = detect_vm_sandbox_backend_readonly(repo_root, env) else {
        return Err(
            "No supported VM runtime (limactl, tart, vfkit, firecracker, qemu) found on host."
                .to_string(),
        );
    };

    if backend_name == "vm-lima" {
        if let Some(lima_id) =
            pdd_core::live_local::find_host_tool_outside_repo("limactl", repo_root, env)
        {
            let instance = env
                .get("PDD_LIMA_INSTANCE")
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| "pdd-sandbox".to_string());
            if !is_valid_lima_instance_name(&instance) {
                return Err(format!("Invalid PDD_LIMA_INSTANCE \"{instance}\"."));
            }
            let mut probe = Command::new(lima_id.path());
            probe.args(["shell", &instance, "--", "true"]);
            let res = run_prepared_command(probe, None, 5_000);
            if !res.ok() {
                return Err(format!(
                    "Lima VM instance \"{instance}\" is not running; refusing OS downgrade."
                ));
            }
            let guest_root = format!("/tmp/pdd-vm-{run_id}");
            let guest_w = format!("{guest_root}/w");
            let guest_h = format!("{guest_root}/h");
            let guest_t = format!("{guest_root}/t");
            let guest_r = format!("{guest_root}/r");
            let guest_ep = format!("{guest_root}/e.json");

            let mut mk = Command::new(lima_id.path());
            mk.args([
                "shell", &instance, "--", "mkdir", "-p", "--", &guest_w, &guest_h, &guest_t,
                &guest_r,
            ]);
            if !run_prepared_command(mk, None, 5_000).ok() {
                return Err("Failed to prepare disposable workspace inside Lima VM.".to_string());
            }
            let mut cp = Command::new(lima_id.path());
            cp.args([
                "copy",
                "-r",
                &format!("{}/.", work_dir.display()),
                &format!("{instance}:{guest_w}"),
            ]);
            if !run_prepared_command(cp, None, 15_000).ok() {
                return Err("Failed to stage disposable workspace into Lima VM.".to_string());
            }
            let mut cp_ep = Command::new(lima_id.path());
            cp_ep.args([
                "copy",
                &endpoints_file.display().to_string(),
                &format!("{instance}:{guest_ep}"),
            ]);
            let _ = run_prepared_command(cp_ep, None, 5_000);

            return Ok(VmBackendInfo {
                name: backend_name,
                binary: PathBuf::from(lima_id.path()),
                lima_instance: instance,
                run_id: run_id.to_string(),
                guest_root,
            });
        }
    }

    Err(format!(
        "VM backend \"{backend_name}\" detected but no isolated guest VM is booted; refusing OS downgrade."
    ))
}

/// Run a command inside a verified Lima guest VM instance with scrubbed `clean_env`
/// and working directory set to the staged disposable workspace.
pub fn run_in_vm(
    vm: &VmBackendInfo,
    program: &str,
    args: &[String],
    clean_env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> Result<ExecResult, String> {
    let guest_w = vm.guest_work_dir();
    let mut cmd = Command::new(vm.binary());
    cmd.args([
        "shell",
        "--workdir",
        &guest_w,
        vm.lima_instance(),
        "--",
        "env",
        "-i",
    ]);
    for (k, v) in clean_env {
        cmd.arg(format!("{k}={v}"));
    }
    cmd.arg(program).args(args);
    Ok(run_prepared_command(cmd, None, timeout_ms))
}

/// Copy untrusted report artifacts from guest `/tmp/pdd-vm-<run_id>/r/` back to host `report_dir`
/// before calling `DisposableWorkspace::collect_untrusted_reports`.
pub fn copy_vm_reports_back(vm: &VmBackendInfo, host_report_dir: &Path) {
    let mut cmd = Command::new(vm.binary());
    cmd.args([
        "copy",
        "-r",
        &format!("{}:{}/.", vm.lima_instance(), vm.guest_report_dir()),
        &host_report_dir.display().to_string(),
    ]);
    let _ = run_prepared_command(cmd, None, 10_000);
}

/// Clean up the disposable workspace inside the Lima VM guest safely (`rm -rf -- <guest_root>`).
pub fn cleanup_vm_workspace(vm: &VmBackendInfo) {
    let mut cmd = Command::new(vm.binary());
    cmd.args([
        "shell",
        vm.lima_instance(),
        "--",
        "rm",
        "-rf",
        "--",
        vm.guest_root(),
    ]);
    let _ = run_prepared_command(cmd, None, 5_000);
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn validates_lima_instance_name_and_fails_closed_when_unavailable() {
        assert!(is_valid_lima_instance_name("pdd-sandbox"));
        assert!(is_valid_lima_instance_name("vm_01.local"));
        assert!(!is_valid_lima_instance_name(""));
        assert!(!is_valid_lima_instance_name("-flag"));
        assert!(!is_valid_lima_instance_name("foo:bar"));
        assert!(!is_valid_lima_instance_name("../escape"));
        assert!(!is_valid_lima_instance_name("a b"));

        let dir = tempdir().unwrap();
        let mut env = BTreeMap::new();
        env.insert(
            "PATH".to_string(),
            dir.path().to_string_lossy().into_owned(),
        );
        env.insert("PDD_LIMA_INSTANCE".to_string(), "-evil:flag".to_string());
        let ep = dir.path().join("e.json");
        std::fs::write(&ep, "{}\n").unwrap();
        let err = prepare_vm_backend(dir.path(), dir.path(), &ep, "vmtest1", &env).unwrap_err();
        assert!(err.contains("Invalid PDD_LIMA_INSTANCE"), "{err}");
    }
}
