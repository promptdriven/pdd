// Prompt: prompts/pdd-core/os-shell.prompt.md

use std::collections::BTreeMap;
use std::env;
use std::io::{IsTerminal, Read};
use std::path::Path;
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

#[cfg(unix)]
use std::os::unix::process::{CommandExt, ExitStatusExt};

use crate::core::paths::{scrub_child_env, EnvPair};
use crate::core::prove::CmdExecOutput;

pub const PROVE_OUTPUT_CAP_BYTES: usize = 1024 * 1024;
pub(super) const FORMAL_OUTPUT_CAP_BYTES: usize = 16 * 1024 * 1024;

fn read_stream_bounded<R: Read>(mut reader: R, max_bytes: usize) -> String {
    let mut buf = Vec::new();
    let mut chunk = [0u8; 8192];
    loop {
        match reader.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                if buf.len() < max_bytes {
                    let take = (max_bytes - buf.len()).min(n);
                    buf.extend_from_slice(&chunk[..take]);
                }
                // Keep draining pipe after cap so child never blocks on full pipe buffer
            }
            Err(_) => break,
        }
    }
    String::from_utf8_lossy(&buf).to_string()
}

pub(super) fn current_scrubbed_env() -> Vec<EnvPair> {
    let pairs: Vec<EnvPair> = env::vars()
        .map(|(key, value)| EnvPair { key, value })
        .collect();
    scrub_child_env(&pairs)
}

pub(super) fn exec_program_bounded(
    cwd: &Path,
    program: &str,
    args: &[String],
    extra_env: &[EnvPair],
    timeout: Duration,
    max_output_bytes: usize,
) -> Option<CmdExecOutput> {
    let mut cmd = Command::new(program);
    cmd.args(args)
        .current_dir(cwd)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env_clear();

    for pair in current_scrubbed_env() {
        cmd.env(&pair.key, &pair.value);
    }
    for pair in extra_env {
        cmd.env(&pair.key, &pair.value);
    }

    #[cfg(unix)]
    unsafe {
        cmd.pre_exec(|| {
            libc::setpgid(0, 0);
            Ok(())
        });
    }

    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Some(CmdExecOutput {
                status: 127,
                stdout: String::new(),
                stderr: format!("{program}: command not found (ENOENT)\n"),
                timed_out: false,
                signal: None,
            });
        }
        Err(_) => return None,
    };

    let pid = child.id() as i32;
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();

    let out_handle = thread::spawn(move || {
        stdout_pipe
            .map(|r| read_stream_bounded(r, max_output_bytes))
            .unwrap_or_default()
    });
    let err_handle = thread::spawn(move || {
        stderr_pipe
            .map(|r| read_stream_bounded(r, max_output_bytes))
            .unwrap_or_default()
    });

    let start = Instant::now();
    let mut timed_out = false;
    let exit_status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if start.elapsed() >= timeout {
                    timed_out = true;
                    #[cfg(unix)]
                    unsafe {
                        libc::kill(-pid, libc::SIGTERM);
                    }
                    let grace_start = Instant::now();
                    let mut reaped = None;
                    while grace_start.elapsed() < Duration::from_secs(2) {
                        if let Ok(Some(st)) = child.try_wait() {
                            reaped = Some(st);
                            break;
                        }
                        thread::sleep(Duration::from_millis(25));
                    }
                    // Unconditionally SIGKILL the entire process group after grace window
                    // so grandchildren holding stdout/stderr open cannot hang pipe reader joins
                    #[cfg(unix)]
                    unsafe {
                        libc::kill(-pid, libc::SIGKILL);
                    }
                    if reaped.is_none() {
                        let _ = child.kill();
                        reaped = child.wait().ok();
                    }
                    break reaped;
                }
                thread::sleep(Duration::from_millis(15));
            }
            Err(_) => break None,
        }
    };

    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();

    let (status, signal) = match exit_status {
        Some(st) => {
            #[cfg(unix)]
            {
                if let Some(sig) = st.signal() {
                    (128 + sig, Some(sig))
                } else {
                    (st.code().unwrap_or(1), None)
                }
            }
            #[cfg(not(unix))]
            {
                (st.code().unwrap_or(1), None)
            }
        }
        None => (if timed_out { 124 } else { 1 }, None),
    };

    Some(CmdExecOutput {
        status,
        stdout,
        stderr,
        timed_out,
        signal,
    })
}

pub fn exec_shell_command(
    cwd: &Path,
    cmd_str: &str,
    timeout: Duration,
    max_output_bytes: usize,
) -> Option<CmdExecOutput> {
    let args = vec!["-c".to_string(), cmd_str.to_string()];
    exec_program_bounded(cwd, "sh", &args, &[], timeout, max_output_bytes)
}

fn find_in_path(bin: &str) -> bool {
    let Some(path_var) = env::var_os("PATH") else {
        return false;
    };
    for dir in env::split_paths(&path_var) {
        let full = dir.join(bin);
        if full.is_file() {
            return true;
        }
    }
    false
}

pub(super) fn probe_host_capabilities() -> BTreeMap<String, bool> {
    let mut caps = BTreeMap::new();
    caps.insert("tty".to_string(), std::io::stdout().is_terminal());
    caps.insert("docker".to_string(), find_in_path("docker"));
    caps.insert(
        "browser".to_string(),
        find_in_path("chromium")
            || find_in_path("google-chrome")
            || find_in_path("firefox")
            || find_in_path("playwright"),
    );
    caps.insert("ios-simulator".to_string(), find_in_path("xcrun"));

    if let Ok(env_caps) = env::var("PDD_CAPABILITIES") {
        for raw in env_caps.split(',') {
            let tok = raw.trim();
            if tok.is_empty() {
                continue;
            }
            if let Some(rest) = tok.strip_prefix('!') {
                let name = rest.trim();
                if !name.is_empty() {
                    caps.insert(name.to_string(), false);
                }
            } else {
                caps.insert(tok.to_string(), true);
            }
        }
    }
    caps
}
