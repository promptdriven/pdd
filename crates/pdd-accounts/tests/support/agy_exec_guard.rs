use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsCliResult};
use std::ffi::OsStr;
use std::fs;
use std::io::Write;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Output, Stdio};
use std::sync::RwLock;

/// Serializes executable script writes against subprocess `fork()+exec` across
/// the entire `agy_wrapper` test binary so Linux `execve` never observes a
/// sibling thread's transiently inherited write FD (`ETXTBSY`).
static SCRIPT_EXEC_LOCK: RwLock<()> = RwLock::new(());

pub(super) fn write_executable_script(dir: &Path, name: &str, script: &str) -> PathBuf {
    let _write_guard = SCRIPT_EXEC_LOCK.write().unwrap_or_else(|e| e.into_inner());
    let path = dir.join(name);
    let tmp = dir.join(format!(".{name}.tmp-{}", uuid::Uuid::new_v4().simple()));
    {
        let mut file = fs::File::create(&tmp).unwrap();
        file.write_all(format!("#!/bin/sh\nset -eu\n{script}\n").as_bytes())
            .unwrap();
        file.set_permissions(fs::Permissions::from_mode(0o700))
            .unwrap();
    }
    fs::rename(&tmp, &path).unwrap();
    path
}

pub(super) fn with_exec_read_lock<R>(f: impl FnOnce() -> R) -> R {
    let _read_guard = SCRIPT_EXEC_LOCK.read().unwrap_or_else(|e| e.into_inner());
    f()
}

pub(super) fn run_accounts_cli_guarded(input: &AccountsCliInput<'_>) -> AccountsCliResult {
    with_exec_read_lock(|| run_accounts_cli(input))
}

pub(super) struct GuardedCommand {
    cmd: Command,
    stdin_set: bool,
    stdout_set: bool,
    stderr_set: bool,
}

pub(super) fn guarded_command(program: impl AsRef<OsStr>) -> GuardedCommand {
    GuardedCommand {
        cmd: Command::new(program),
        stdin_set: false,
        stdout_set: false,
        stderr_set: false,
    }
}

impl GuardedCommand {
    pub(super) fn arg(&mut self, arg: impl AsRef<OsStr>) -> &mut Self {
        self.cmd.arg(arg);
        self
    }

    pub(super) fn args<I, S>(&mut self, args: I) -> &mut Self
    where
        I: IntoIterator<Item = S>,
        S: AsRef<OsStr>,
    {
        self.cmd.args(args);
        self
    }

    pub(super) fn env(&mut self, key: impl AsRef<OsStr>, val: impl AsRef<OsStr>) -> &mut Self {
        self.cmd.env(key, val);
        self
    }

    pub(super) fn envs<I, K, V>(&mut self, vars: I) -> &mut Self
    where
        I: IntoIterator<Item = (K, V)>,
        K: AsRef<OsStr>,
        V: AsRef<OsStr>,
    {
        self.cmd.envs(vars);
        self
    }

    pub(super) fn env_clear(&mut self) -> &mut Self {
        self.cmd.env_clear();
        self
    }

    pub(super) fn current_dir(&mut self, dir: impl AsRef<Path>) -> &mut Self {
        self.cmd.current_dir(dir);
        self
    }

    pub(super) fn stdin(&mut self, cfg: impl Into<Stdio>) -> &mut Self {
        self.stdin_set = true;
        self.cmd.stdin(cfg);
        self
    }

    pub(super) fn stdout(&mut self, cfg: impl Into<Stdio>) -> &mut Self {
        self.stdout_set = true;
        self.cmd.stdout(cfg);
        self
    }

    pub(super) fn stderr(&mut self, cfg: impl Into<Stdio>) -> &mut Self {
        self.stderr_set = true;
        self.cmd.stderr(cfg);
        self
    }

    pub(super) unsafe fn pre_exec<F>(&mut self, f: F) -> &mut Self
    where
        F: FnMut() -> std::io::Result<()> + Send + Sync + 'static,
    {
        use std::os::unix::process::CommandExt;
        self.cmd.pre_exec(f);
        self
    }

    pub(super) fn spawn(&mut self) -> std::io::Result<Child> {
        with_exec_read_lock(|| self.cmd.spawn())
    }

    pub(super) fn output(&mut self) -> std::io::Result<Output> {
        if !self.stdin_set {
            self.cmd.stdin(Stdio::null());
        }
        if !self.stdout_set {
            self.cmd.stdout(Stdio::piped());
        }
        if !self.stderr_set {
            self.cmd.stderr(Stdio::piped());
        }
        let child = with_exec_read_lock(|| self.cmd.spawn())?;
        child.wait_with_output()
    }

    pub(super) fn status(&mut self) -> std::io::Result<ExitStatus> {
        let mut child = with_exec_read_lock(|| self.cmd.spawn())?;
        child.wait()
    }
}
