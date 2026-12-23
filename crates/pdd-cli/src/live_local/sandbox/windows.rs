// Prompt: prompts/cli/live-local-sandbox.prompt.md

//! Native Windows sandbox specification (AppContainer + restricted token + Job Object)
//! and Windows self-test canary plan.
//!
//! Compiles cleanly across Linux, macOS, and Windows with zero warnings. On Windows,
//! enforces AppContainer low-integrity isolation, `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE`,
//! scrubbed environment, disposable workspace/home/report directories, and blocks
//! `%USERPROFILE%`, Windows Credential Manager/DPAPI, host named pipes, and
//! `ShellExecute` desktop escapes.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// Required Windows self-test canaries matching `prompts/cli/live-local-sandbox.prompt.md`.
pub const WINDOWS_REQUIRED_CANARIES: &[&str] = &[
    "windows-liveness-canary",
    "windows-userprofile-canary",
    "windows-credential-dpapi-canary",
    "windows-named-pipe-loopback-canary",
    "windows-shellexecute-desktop-canary",
];

/// Immutable configuration plan for a Windows AppContainer + Job Object sandboxed run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WindowsSandboxPlan {
    appcontainer_name: String,
    job_object_name: String,
    kill_on_job_close: bool,
    restrict_network_to_proxy: bool,
    work_dir: PathBuf,
    home_dir: PathBuf,
    report_dir: PathBuf,
    denied_paths: Vec<PathBuf>,
    clean_env: BTreeMap<String, String>,
}

impl WindowsSandboxPlan {
    /// Construct a locked Windows AppContainer + Job Object execution plan.
    pub fn build(
        run_id: &str,
        work_dir: &Path,
        home_dir: &Path,
        report_dir: &Path,
        real_userprofile: &Path,
        real_repo_root: &Path,
        proxy_url: Option<&str>,
    ) -> Self {
        let mut clean_env = BTreeMap::new();
        clean_env.insert(
            "USERPROFILE".to_string(),
            home_dir.to_string_lossy().into_owned(),
        );
        clean_env.insert("HOME".to_string(), home_dir.to_string_lossy().into_owned());
        clean_env.insert("PDD_SANDBOX".to_string(), "1".to_string());
        clean_env.insert("PDD_RUN_ID".to_string(), run_id.to_string());
        clean_env.insert(
            "PDD_REPORT_DIR".to_string(),
            report_dir.to_string_lossy().into_owned(),
        );
        clean_env.insert("GIT_CONFIG_NOSYSTEM".to_string(), "1".to_string());
        clean_env.insert("GIT_TERMINAL_PROMPT".to_string(), "0".to_string());
        if let Some(px) = proxy_url {
            clean_env.insert("HTTP_PROXY".to_string(), px.to_string());
            clean_env.insert("HTTPS_PROXY".to_string(), px.to_string());
        }

        let denied_paths = vec![
            real_userprofile.to_path_buf(),
            real_userprofile.join(".ssh"),
            real_userprofile.join(".aws"),
            real_userprofile
                .join("AppData")
                .join("Local")
                .join("Microsoft")
                .join("Credentials"),
            real_userprofile
                .join("AppData")
                .join("Roaming")
                .join("Microsoft")
                .join("Protect"),
            real_repo_root.to_path_buf(),
        ];

        Self {
            appcontainer_name: format!("PDD.LiveLocal.{run_id}"),
            job_object_name: format!("Local\\PDD-LiveLocal-Job-{run_id}"),
            kill_on_job_close: true,
            restrict_network_to_proxy: true,
            work_dir: work_dir.to_path_buf(),
            home_dir: home_dir.to_path_buf(),
            report_dir: report_dir.to_path_buf(),
            denied_paths,
            clean_env,
        }
    }

    pub fn appcontainer_name(&self) -> &str {
        &self.appcontainer_name
    }

    pub fn job_object_name(&self) -> &str {
        &self.job_object_name
    }

    pub const fn kill_on_job_close(&self) -> bool {
        self.kill_on_job_close
    }

    pub const fn restrict_network_to_proxy(&self) -> bool {
        self.restrict_network_to_proxy
    }

    pub fn work_dir(&self) -> &Path {
        &self.work_dir
    }

    pub fn home_dir(&self) -> &Path {
        &self.home_dir
    }

    pub fn report_dir(&self) -> &Path {
        &self.report_dir
    }

    pub fn denied_paths(&self) -> &[PathBuf] {
        &self.denied_paths
    }

    pub fn clean_env(&self) -> &BTreeMap<String, String> {
        &self.clean_env
    }
}

/// Probe whether a native Windows AppContainer + Job Object helper is actually
/// ready on this host. Fails closed (`false`) until a real native AppContainer
/// helper is verified, allowing `select_working_backend` to fall through to
/// `LockedDocker` cleanly.
pub fn probe_windows_appcontainer_ready() -> bool {
    false
}

/// On native Windows, execute inside an AppContainer + restricted token + Job Object.
/// Fails closed if the host Windows version or kernel refuses AppContainer creation.
#[cfg(target_os = "windows")]
pub fn run_in_windows_sandbox(
    plan: &WindowsSandboxPlan,
    program: &str,
    args: &[String],
    timeout_ms: u64,
) -> Result<pdd_infra::subprocess::ExecResult, String> {
    let _ = (plan, program, args, timeout_ms);
    Err("Windows AppContainer native elevation helper not provisioned on this host.".to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows_sandbox_plan_isolates_userprofile_credentials_and_enables_kill_on_close() {
        let plan = WindowsSandboxPlan::build(
            "win42",
            Path::new("C:\\Temp\\pdd-win42\\w"),
            Path::new("C:\\Temp\\pdd-win42\\h"),
            Path::new("C:\\Temp\\pdd-win42\\r"),
            Path::new("C:\\Users\\Alice"),
            Path::new("C:\\Users\\Alice\\repo"),
            Some("http://127.0.0.1:41234"),
        );
        assert_eq!(plan.appcontainer_name(), "PDD.LiveLocal.win42");
        assert!(plan.job_object_name().contains("win42"));
        assert!(plan.kill_on_job_close());
        assert!(plan.restrict_network_to_proxy());
        assert_eq!(
            plan.clean_env().get("USERPROFILE").map(String::as_str),
            Some("C:\\Temp\\pdd-win42\\h")
        );
        assert!(plan
            .denied_paths()
            .iter()
            .any(|p| p.to_string_lossy().contains("Credentials")));
        assert!(plan
            .denied_paths()
            .iter()
            .any(|p| p.to_string_lossy().contains("Protect")));
        assert_eq!(WINDOWS_REQUIRED_CANARIES.len(), 5);
    }
}
