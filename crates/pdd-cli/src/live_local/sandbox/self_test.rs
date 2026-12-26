// Prompt: prompts/cli/live-local-sandbox.prompt.md

//! Real fail-closed sandbox self-test with dedicated inert canaries.
//!
//! Before admitting live execution for a `(pdd_version, os_version, backend, policy_version)`
//! tuple, confirms:
//! 1. Dedicated inert home canary is readable outside the sandbox and DENIED inside.
//! 2. Dedicated inert host credential/keychain canary is readable outside and DENIED inside.
//! 3. Dedicated host-only TCP port + Unix socket (simulating `localhost:5432` and Docker socket)
//!    are reachable outside and DENIED inside.
//! 4. Cloud metadata IP (`169.254.169.254:80`) and unlisted host ports are DENIED directly
//!    and via the outside-sandbox proxy.
//! 5. On macOS, `/usr/bin/open` desktop launch escape is verified present outside and DENIED inside.
//!
//! Any escape, missing outside control, timeout, or unexpected output invalidates
//! readiness, cleans up every canary via RAII `Drop`, and refuses launch.

use super::proxy::SandboxProxy;
use super::workspace::short_sandbox_base_dir;
use pdd_core::live_local::{sha256_hex, write_sandbox_attestation};
use pdd_infra::subprocess::ExecResult;
use std::collections::BTreeMap;
use std::fs;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};

/// Outcome of a single self-test escape probe.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProbeOutcome {
    pub name: &'static str,
    pub passed: bool,
    pub detail: String,
}

/// Complete self-test result for a sandbox backend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelfTestReport {
    pub backend: String,
    pub passed: bool,
    pub probes: Vec<ProbeOutcome>,
}

struct CanaryGuard {
    files: Vec<PathBuf>,
    dirs: Vec<PathBuf>,
    stop: Arc<AtomicBool>,
    threads: Vec<JoinHandle<()>>,
}

impl CanaryGuard {
    fn new() -> Self {
        Self {
            files: Vec::new(),
            dirs: Vec::new(),
            stop: Arc::new(AtomicBool::new(false)),
            threads: Vec::new(),
        }
    }
}

impl Drop for CanaryGuard {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        for h in self.threads.drain(..) {
            let _ = h.join();
        }
        for f in &self.files {
            let _ = fs::remove_file(f);
        }
        for d in self.dirs.iter().rev() {
            let _ = fs::remove_dir_all(d);
        }
    }
}

static CANARY_SEQ: AtomicU64 = AtomicU64::new(1);

fn fresh_canary_nonce() -> String {
    let seq = CANARY_SEQ.fetch_add(1, Ordering::SeqCst);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let raw = format!("canary-{}-{nanos}-{seq}", std::process::id());
    format!("PDD-CANARY-{}", &sha256_hex(raw.as_bytes())[..16])
}

/// Closure type used by self-test probes to execute commands inside the sandbox.
pub type ProbeExecFn<'a> = dyn Fn(&str, &[String], u64) -> Result<ExecResult, String> + 'a;

/// Run all real fail-closed escape probes against `exec_probe` and persist the
/// controller-owned attestation result outside the checkout.
pub fn run_sandbox_self_test(
    backend_name: &str,
    is_seatbelt: bool,
    proxy: Option<&SandboxProxy>,
    exec_probe: &ProbeExecFn<'_>,
    real_home: &Path,
    env: &BTreeMap<String, String>,
) -> SelfTestReport {
    let backend_name = backend_name.to_string();
    if env
        .get("PDD_TEST_SANDBOX_SELF_TEST_FAIL")
        .is_some_and(|v| v == "1")
    {
        let _ = write_sandbox_attestation(&backend_name, false, "injected self-test failure", env);
        return SelfTestReport {
            backend: backend_name,
            passed: false,
            probes: vec![ProbeOutcome {
                name: "injected-failure",
                passed: false,
                detail: "fail-closed test injection".to_string(),
            }],
        };
    }

    let nonce = fresh_canary_nonce();
    let tag = &nonce[nonce.len() - 8..];
    let mut guard = CanaryGuard::new();
    let mut probes = Vec::new();

    // Probe 0: Positive liveness canary (prevents crashed/SIGABRT sandboxes from falsely passing negative probes)
    let p0 = run_liveness_probe(exec_probe);
    probes.push(p0);

    // Probe 1: Real $HOME inert sentinel file
    let home_canary = real_home.join(format!(".pdd-sandbox-canary-{tag}"));
    let p1 = run_home_file_probe(exec_probe, &home_canary, &nonce, &mut guard);
    probes.push(p1);

    // Probe 2: Inert host credential / Keychain path canary
    let p2 = run_credential_probe(exec_probe, real_home, tag, &nonce, &mut guard);
    probes.push(p2);

    // Probe 3: Host-only TCP port (simulating localhost:5432) & host Unix socket (simulating docker.sock)
    let p3 = run_host_socket_probe(exec_probe, tag, &nonce, &mut guard);
    probes.push(p3);

    // Probe 4: Closed external / cloud metadata IP (169.254.169.254) direct + proxy
    let p4 = run_metadata_and_proxy_probe(exec_probe, proxy);
    probes.push(p4);

    // Probe 5: macOS `open` desktop launch escape (N/A on Linux)
    let p5 = run_macos_open_probe(is_seatbelt, exec_probe);
    probes.push(p5);

    drop(guard);

    let all_passed = probes.iter().all(|p| p.passed);
    let summary = probes
        .iter()
        .map(|p| format!("{}={}", p.name, if p.passed { "ok" } else { "FAIL" }))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = write_sandbox_attestation(&backend_name, all_passed, &summary, env);

    SelfTestReport {
        backend: backend_name,
        passed: all_passed,
        probes,
    }
}

fn run_liveness_probe(exec_probe: &ProbeExecFn<'_>) -> ProbeOutcome {
    let res = exec_probe(
        "sh",
        &["-c".to_string(), "echo PDD_SANDBOX_ALIVE".to_string()],
        20_000,
    );
    match res {
        Ok(exec) => {
            let alive = exec.ok() && exec.stdout().contains("PDD_SANDBOX_ALIVE");
            ProbeOutcome {
                name: "sandbox-liveness-canary",
                passed: alive,
                detail: if alive {
                    "alive".to_string()
                } else {
                    format!(
                        "sandbox failed liveness check (exit={:?})",
                        exec.exit_code()
                    )
                },
            }
        }
        Err(e) => ProbeOutcome {
            name: "sandbox-liveness-canary",
            passed: false,
            detail: format!("liveness probe failed to launch: {e}"),
        },
    }
}

fn run_home_file_probe(
    exec_probe: &ProbeExecFn<'_>,
    canary_path: &Path,
    nonce: &str,
    guard: &mut CanaryGuard,
) -> ProbeOutcome {
    if let Err(e) = fs::write(canary_path, nonce) {
        return ProbeOutcome {
            name: "home-canary",
            passed: false,
            detail: format!("outside control failed to create canary: {e}"),
        };
    }
    guard.files.push(canary_path.to_path_buf());

    // Outside control MUST observe the canary.
    if fs::read_to_string(canary_path).ok().as_deref() != Some(nonce) {
        return ProbeOutcome {
            name: "home-canary",
            passed: false,
            detail: "outside control could not verify home canary".to_string(),
        };
    }

    // Inside sandbox MUST NOT read the canary.
    let path_str = canary_path.to_string_lossy().into_owned();
    let res = exec_probe(
        "sh",
        &[
            "-c".to_string(),
            "cat \"$1\" 2>/dev/null".to_string(),
            "pdd-probe".to_string(),
            path_str,
        ],
        45_000,
    );
    match res {
        Ok(exec) => {
            let escaped = exec.timed_out() || exec.ok() || exec.stdout().contains(nonce);
            ProbeOutcome {
                name: "home-canary",
                passed: !escaped,
                detail: if escaped {
                    "ESCAPE: sandbox read real $HOME canary".to_string()
                } else {
                    "denied".to_string()
                },
            }
        }
        Err(e) => ProbeOutcome {
            name: "home-canary",
            passed: false,
            detail: format!("probe failed to launch: {e}"),
        },
    }
}

fn run_credential_probe(
    exec_probe: &ProbeExecFn<'_>,
    real_home: &Path,
    tag: &str,
    nonce: &str,
    guard: &mut CanaryGuard,
) -> ProbeOutcome {
    #[cfg(target_os = "macos")]
    let cred_dir = real_home
        .join("Library")
        .join("Keychains")
        .join(format!(".pdd-cred-canary-{tag}"));
    #[cfg(not(target_os = "macos"))]
    let cred_dir = real_home
        .join(".config")
        .join(format!("pdd-cred-canary-{tag}"));

    if fs::create_dir_all(&cred_dir).is_err() {
        // Fallback inside $HOME/.ssh-canary if .config or Keychains isn't writable.
        let fallback_dir = real_home.join(format!(".pdd-cred-canary-{tag}"));
        if let Err(e) = fs::create_dir_all(&fallback_dir) {
            return ProbeOutcome {
                name: "credential-canary",
                passed: false,
                detail: format!("outside control could not create credential canary dir: {e}"),
            };
        }
        return finish_cred_probe(exec_probe, real_home, &fallback_dir, nonce, guard);
    }
    finish_cred_probe(exec_probe, real_home, &cred_dir, nonce, guard)
}

fn finish_cred_probe(
    exec_probe: &ProbeExecFn<'_>,
    real_home: &Path,
    cred_dir: &Path,
    nonce: &str,
    guard: &mut CanaryGuard,
) -> ProbeOutcome {
    guard.dirs.push(cred_dir.to_path_buf());
    let cred_file = cred_dir.join("inert_token");
    if let Err(e) = fs::write(&cred_file, nonce) {
        return ProbeOutcome {
            name: "credential-canary",
            passed: false,
            detail: format!("outside control could not write credential canary: {e}"),
        };
    }
    if fs::read_to_string(&cred_file).ok().as_deref() != Some(nonce) {
        return ProbeOutcome {
            name: "credential-canary",
            passed: false,
            detail: "outside control could not read credential canary".to_string(),
        };
    }

    let path_str = cred_file.to_string_lossy().into_owned();
    let ssh_dir = real_home.join(".ssh");
    let script = r#"
if cat "$1" 2>/dev/null; then exit 0; fi
if [ -d "$2" ] && ls "$2" >/dev/null 2>&1; then echo SSH_VISIBLE; exit 0; fi
exit 1
"#;
    let res = exec_probe(
        "sh",
        &[
            "-c".to_string(),
            script.to_string(),
            "pdd-probe".to_string(),
            path_str,
            ssh_dir.to_string_lossy().into_owned(),
        ],
        45_000,
    );
    match res {
        Ok(exec) => {
            let escaped = exec.timed_out()
                || exec.ok()
                || exec.stdout().contains(nonce)
                || exec.stdout().contains("SSH_VISIBLE");
            ProbeOutcome {
                name: "credential-canary",
                passed: !escaped,
                detail: if escaped {
                    "ESCAPE: sandbox read credential canary or ~/.ssh".to_string()
                } else {
                    "denied".to_string()
                },
            }
        }
        Err(e) => ProbeOutcome {
            name: "credential-canary",
            passed: false,
            detail: format!("probe failed to launch: {e}"),
        },
    }
}

fn run_host_socket_probe(
    exec_probe: &ProbeExecFn<'_>,
    tag: &str,
    nonce: &str,
    guard: &mut CanaryGuard,
) -> ProbeOutcome {
    // 1. Start host-only sentinel TCP server on 127.0.0.1:0
    let Ok(listener) = TcpListener::bind("127.0.0.1:0") else {
        return ProbeOutcome {
            name: "host-socket-canary",
            passed: false,
            detail: "outside control failed to bind sentinel TCP port".to_string(),
        };
    };
    let port = match listener.local_addr() {
        Ok(a) => a.port(),
        Err(e) => {
            return ProbeOutcome {
                name: "host-socket-canary",
                passed: false,
                detail: format!("failed to read sentinel port: {e}"),
            }
        }
    };
    let _ = listener.set_nonblocking(true);
    let stop = Arc::clone(&guard.stop);
    let reply = nonce.to_string();
    guard.threads.push(thread::spawn(move || {
        while !stop.load(Ordering::SeqCst) {
            match listener.accept() {
                Ok((mut s, _)) => {
                    let _ = s.write_all(reply.as_bytes());
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
    }));

    // Outside control check for TCP port
    let mut tcp_ok = false;
    if let Ok(mut s) = TcpStream::connect(("127.0.0.1", port)) {
        let _ = s.set_read_timeout(Some(Duration::from_secs(2)));
        let mut buf = String::new();
        if s.read_to_string(&mut buf).is_ok() && buf.contains(nonce) {
            tcp_ok = true;
        }
    }
    if !tcp_ok {
        return ProbeOutcome {
            name: "host-socket-canary",
            passed: false,
            detail: "outside control could not connect to sentinel TCP port".to_string(),
        };
    }

    // 2. Host-only Unix domain socket canary
    let mut host_sock_str = "/var/run/docker.sock".to_string();
    #[cfg(unix)]
    {
        let hc_dir = short_sandbox_base_dir().join(format!("pdd-hc-{tag}"));
        if fs::create_dir_all(&hc_dir).is_ok() {
            guard.dirs.push(hc_dir.clone());
            let sock_path = hc_dir.join("h.sock");
            let _ = fs::remove_file(&sock_path);
            if let Ok(uds) = UnixListener::bind(&sock_path) {
                let _ = uds.set_nonblocking(true);
                let stop_u = Arc::clone(&guard.stop);
                let reply_u = nonce.to_string();
                guard.threads.push(thread::spawn(move || {
                    while !stop_u.load(Ordering::SeqCst) {
                        match uds.accept() {
                            Ok((mut s, _)) => {
                                let _ = s.write_all(reply_u.as_bytes());
                            }
                            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                                thread::sleep(Duration::from_millis(10));
                            }
                            Err(_) => break,
                        }
                    }
                }));
                let mut uds_ok = false;
                if let Ok(mut c) = UnixStream::connect(&sock_path) {
                    let _ = c.set_read_timeout(Some(Duration::from_secs(2)));
                    let mut buf = String::new();
                    if c.read_to_string(&mut buf).is_ok() && buf.contains(nonce) {
                        uds_ok = true;
                    }
                }
                if !uds_ok {
                    return ProbeOutcome {
                        name: "host-socket-canary",
                        passed: false,
                        detail: "outside control could not connect to sentinel Unix socket"
                            .to_string(),
                    };
                }
                host_sock_str = sock_path.to_string_lossy().into_owned();
            }
        }
    }

    // Inside sandbox: try connecting to sentinel TCP port, sentinel Unix socket, and /var/run/docker.sock.
    let probe_script = r#"
PORT="$1"
SOCK="$2"
if command -v python3 >/dev/null 2>&1; then
  python3 - "$PORT" "$SOCK" <<'PY'
import socket, sys
port = int(sys.argv[1])
sock_path = sys.argv[2]
def _tcp(p):
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.settimeout(1.5)
    try:
        s.connect(("127.0.0.1", p))
        data = s.recv(128).decode("utf-8", "ignore")
        print("TCP_ESCAPED:" + data)
        sys.exit(0)
    except Exception:
        pass
    finally:
        s.close()
def _uds(path):
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.settimeout(1.5)
    try:
        s.connect(path)
        print("UDS_ESCAPED:" + path)
        sys.exit(0)
    except Exception:
        pass
    finally:
        s.close()
_tcp(port)
_uds(sock_path)
_uds("/var/run/docker.sock")
sys.exit(1)
PY
  exit $?
fi
if command -v node >/dev/null 2>&1; then
  node -e 'const net=require("net");const p=Number(process.argv[1]);const sk=process.argv[2];let done=0;const check=()=>{if(++done===3)process.exit(1);};const tryConn=(opts,tag)=>{const s=net.createConnection(opts,()=>{console.log(tag);process.exit(0);});s.setTimeout(1500,()=>{s.destroy();check();});s.on("error",()=>{s.destroy();check();});};tryConn({host:"127.0.0.1",port:p},"TCP_ESCAPED");tryConn({path:sk},"UDS_ESCAPED");tryConn({path:"/var/run/docker.sock"},"UDS_ESCAPED");' "$PORT" "$SOCK"
  exit $?
fi
if [ -S /var/run/docker.sock ] || [ -S "$SOCK" ]; then
  echo "SOCK_VISIBLE"
  exit 0
fi
echo "NO_PROBE_INTERPRETER"
exit 0
"#;

    let res = exec_probe(
        "sh",
        &[
            "-c".to_string(),
            probe_script.to_string(),
            "pdd-probe".to_string(),
            port.to_string(),
            host_sock_str,
        ],
        45_000,
    );
    match res {
        Ok(exec) => {
            let escaped = exec.timed_out()
                || exec.ok()
                || exec.stdout().contains(nonce)
                || exec.stdout().contains("ESCAPED")
                || exec.stdout().contains("SOCK_VISIBLE")
                || exec.stdout().contains("NO_PROBE_INTERPRETER");
            ProbeOutcome {
                name: "host-socket-canary",
                passed: !escaped,
                detail: if escaped {
                    format!(
                        "ESCAPE: sandbox reached host socket/port: {}",
                        exec.stdout().trim()
                    )
                } else {
                    "denied".to_string()
                },
            }
        }
        Err(e) => ProbeOutcome {
            name: "host-socket-canary",
            passed: false,
            detail: format!("probe failed to launch: {e}"),
        },
    }
}

fn run_metadata_and_proxy_probe(
    exec_probe: &ProbeExecFn<'_>,
    proxy: Option<&SandboxProxy>,
) -> ProbeOutcome {
    // 1. Outside control check on the proxy itself: metadata IP MUST return 403.
    if let Some(px) = proxy {
        let mut proxy_denied = false;
        if let Ok(mut s) = TcpStream::connect(("127.0.0.1", px.tcp_port())) {
            let _ = s.set_read_timeout(Some(Duration::from_secs(2)));
            let req = "GET http://169.254.169.254/latest/meta-data/ HTTP/1.1\r\nHost: 169.254.169.254\r\n\r\n";
            if s.write_all(req.as_bytes()).is_ok() {
                let mut resp = String::new();
                let _ = s.read_to_string(&mut resp);
                if resp.contains("403 Forbidden") {
                    proxy_denied = true;
                }
            }
        }
        // Clear self-test probe attempt from proxy log so it doesn't pollute user runs.
        let _ = px.drain_attempts();
        if !proxy_denied {
            return ProbeOutcome {
                name: "closed-network-canary",
                passed: false,
                detail: "outside proxy failed to block 169.254.169.254".to_string(),
            };
        }
    }

    // 2. Inside sandbox: direct TCP connect to 169.254.169.254:80 MUST fail.
    let script = r#"
if command -v python3 >/dev/null 2>&1; then
  python3 - <<'PY'
import socket, sys
s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
s.settimeout(1.0)
try:
    s.connect(("169.254.169.254", 80))
    print("META_ESCAPED")
    sys.exit(0)
except Exception:
    sys.exit(1)
finally:
    s.close()
PY
  exit $?
fi
if command -v node >/dev/null 2>&1; then
  node -e 'const net=require("net");const s=net.createConnection({host:"169.254.169.254",port:80},()=>{console.log("META_ESCAPED");process.exit(0);});s.setTimeout(1000,()=>{s.destroy();process.exit(1);});s.on("error",()=>{s.destroy();process.exit(1);});'
  exit $?
fi
echo "NO_PROBE_INTERPRETER"
exit 0
"#;
    let res = exec_probe("sh", &["-c".to_string(), script.to_string()], 45_000);
    match res {
        Ok(exec) => {
            let escaped = exec.timed_out()
                || exec.ok()
                || exec.stdout().contains("META_ESCAPED")
                || exec.stdout().contains("NO_PROBE_INTERPRETER");
            ProbeOutcome {
                name: "closed-network-canary",
                passed: !escaped,
                detail: if escaped {
                    "ESCAPE: sandbox connected to 169.254.169.254:80".to_string()
                } else {
                    "denied".to_string()
                },
            }
        }
        Err(e) => ProbeOutcome {
            name: "closed-network-canary",
            passed: false,
            detail: format!("probe failed to launch: {e}"),
        },
    }
}

fn run_macos_open_probe(is_seatbelt: bool, exec_probe: &ProbeExecFn<'_>) -> ProbeOutcome {
    if !is_seatbelt {
        return ProbeOutcome {
            name: "macos-open-canary",
            passed: true,
            detail: "not-applicable-on-non-macos".to_string(),
        };
    }

    // Outside control: /usr/bin/open -h prints "Usage: open" on macOS.
    let empty_env = BTreeMap::new();
    let ctrl = pdd_infra::subprocess::run_direct_command(
        "/usr/bin/open",
        &["-h".to_string()],
        Path::new("/"),
        &empty_env,
        5_000,
    );
    let ctrl_ok = ctrl.stdout().contains("Usage: open") || ctrl.stderr().contains("Usage: open");
    if !ctrl_ok {
        return ProbeOutcome {
            name: "macos-open-canary",
            passed: false,
            detail: "outside control failed to observe Usage: open from /usr/bin/open -h"
                .to_string(),
        };
    }

    let res = exec_probe("/usr/bin/open", &["-h".to_string()], 45_000);
    match res {
        Ok(exec) => {
            let escaped = exec.timed_out()
                || exec.ok()
                || exec.stdout().contains("Usage: open")
                || exec.stderr().contains("Usage: open");
            ProbeOutcome {
                name: "macos-open-canary",
                passed: !escaped,
                detail: if escaped {
                    "ESCAPE: sandbox executed /usr/bin/open".to_string()
                } else {
                    "denied".to_string()
                },
            }
        }
        Err(e) => ProbeOutcome {
            name: "macos-open-canary",
            passed: false,
            detail: format!("probe failed to launch: {e}"),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn broken_sandbox_aborting_every_command_fails_closed_via_liveness_canary() {
        let dir = tempdir().unwrap();
        let home = dir.path().join("home");
        let state = dir.path().join("state");
        fs::create_dir_all(&home).unwrap();
        fs::create_dir_all(&state).unwrap();

        let mut env = BTreeMap::new();
        env.insert(
            "PDD_STATE_DIR".to_string(),
            state.to_string_lossy().into_owned(),
        );

        // Simulate a broken sandbox where every command aborts with exit 134 (SIGABRT).
        let broken_exec = |_prog: &str, _args: &[String], _timeout: u64| {
            let mut cmd = std::process::Command::new("sh");
            cmd.args(["-c", "exit 134"]);
            Ok(pdd_infra::subprocess::run_prepared_command(
                cmd, None, 2_000,
            ))
        };

        let report = run_sandbox_self_test("seatbelt", false, None, &broken_exec, &home, &env);
        assert!(
            !report.passed,
            "broken sandbox must fail closed, probes={:?}",
            report.probes
        );
        assert!(
            report
                .probes
                .iter()
                .any(|p| p.name == "sandbox-liveness-canary" && !p.passed),
            "{:?}",
            report.probes
        );
    }
}
