// Prompt: prompts/cli/live-local-sandbox.prompt.md

//! Real PDD-managed spawn lifecycle for digest-pinned catalog containers and
//! validated sandbox-internal program spawn specifications.
//!
//! - Digest-pinned catalog containers (`repo@sha256:...`) run labeled with
//!   `pdd.managed=true` and `pdd.run_id=<run_id>`, zero host mounts, zero `--privileged`,
//!   `--cap-drop ALL --security-opt no-new-privileges`, least-privilege capabilities or
//!   non-root user (`--user redis` with zero capabilities for `redis`), and bind published
//!   ports solely on `127.0.0.1:0`.
//! - Readiness waits for real post-initialization protocol acceptance (e.g., two consecutive
//!   post-`initdb` `pg_isready` TCP checks for `postgres`, RESP `PING`/`+PONG` for `redis`,
//!   HTTP `200` on `/api/v1/info` for `mailpit`, HTTP `200` on `/_localstack/health` for
//!   `localstack`), never a transient `docker-proxy` TCP accept.
//! - Repo-local `program` spawns NEVER execute directly on the host! They are
//!   validated as in-copy paths and launched strictly INSIDE the active sandbox
//!   boundary (`Seatbelt` / `bwrap` / `LockedDocker` / `VM`).

use pdd_core::live_local::{
    find_host_tool_outside_repo, lookup_catalog_image, CatalogImage, NeedSpec, SpawnTarget,
    LOCKED_SANDBOX_RUNNER_REFS,
};
use pdd_infra::subprocess::run_direct_command;
use std::collections::BTreeMap;
use std::io::{ErrorKind, Read, Write};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, Shutdown, SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

const CONTAINER_READY_TIMEOUT_MS: u64 = 15_000;
const POSTGRES_READY_TIMEOUT_MS: u64 = 25_000;
const LOCALSTACK_READY_TIMEOUT_MS: u64 = 35_000;
const IMAGE_PULL_TIMEOUT_MS: u64 = 180_000;

/// Validated repo-local program spawn that MUST execute strictly inside the sandbox.
#[derive(Debug, Clone)]
pub struct SandboxedProgramSpawn {
    pub need_id: String,
    pub rel_program: String,
    pub args: Vec<String>,
    pub ports: BTreeMap<String, u16>,
}

/// Active PDD-managed digest-pinned catalog containers owned by a single live run.
pub type SpawnedEndpoints = (BTreeMap<String, u16>, BTreeMap<String, String>);

const MUX_OP_OPEN: u8 = 1;
const MUX_OP_DATA: u8 = 2;
const MUX_OP_CLOSE: u8 = 3;

const STDIO_MUX_PY: &str = r#"import socket, struct, sys, threading
stdin = sys.stdin.buffer
stdout = sys.stdout.buffer
out_lock = threading.Lock()
conns_lock = threading.Lock()
conns = {}

def send_frame(op, cid, payload=b''):
    hdr = struct.pack('>BII', op, cid, len(payload))
    with out_lock:
        try:
            stdout.write(hdr)
            if payload:
                stdout.write(payload)
            stdout.flush()
        except Exception:
            pass

def read_exact(n):
    buf = bytearray()
    while len(buf) < n:
        chunk = stdin.read(n - len(buf))
        if not chunk:
            return None
        buf.extend(chunk)
    return bytes(buf)

def pump(cid, sock):
    try:
        while True:
            data = sock.recv(16384)
            if not data:
                break
            send_frame(2, cid, data)
    except Exception:
        pass
    finally:
        with conns_lock:
            conns.pop(cid, None)
        try:
            sock.close()
        except Exception:
            pass
        send_frame(3, cid, b'')

stdout.write(b'PDDM')
stdout.flush()
try:
    while True:
        hdr = read_exact(9)
        if hdr is None:
            break
        op, cid, length = struct.unpack('>BII', hdr)
        payload = read_exact(length) if length else b''
        if payload is None:
            break
        if op == 1:
            try:
                host, port_s = payload.decode('utf-8').rsplit(':', 1)
                sock = socket.create_connection((host, int(port_s)), timeout=3.0)
                sock.settimeout(None)
                sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
                with conns_lock:
                    conns[cid] = sock
                threading.Thread(target=pump, args=(cid, sock), daemon=True).start()
            except Exception:
                send_frame(3, cid, b'')
        elif op == 2:
            with conns_lock:
                sock = conns.get(cid)
            if sock is not None:
                try:
                    sock.sendall(payload)
                except Exception:
                    with conns_lock:
                        conns.pop(cid, None)
                    try:
                        sock.close()
                    except Exception:
                        pass
                    send_frame(3, cid, b'')
        elif op == 3:
            with conns_lock:
                sock = conns.pop(cid, None)
            if sock is not None:
                try:
                    sock.shutdown(socket.SHUT_RDWR)
                except Exception:
                    pass
                try:
                    sock.close()
                except Exception:
                    pass
finally:
    with conns_lock:
        for sock in list(conns.values()):
            try:
                sock.close()
            except Exception:
                pass
        conns.clear()
"#;

struct StdioMuxBridge {
    container_name: String,
    child: Child,
    writer: Arc<Mutex<Option<ChildStdin>>>,
    conns: Arc<Mutex<BTreeMap<u32, TcpStream>>>,
    next_cid: Arc<AtomicU32>,
    reader_thread: Option<JoinHandle<()>>,
}

impl StdioMuxBridge {
    fn start(
        docker: &Path,
        run_id: &str,
        internal_net: &str,
        env: &BTreeMap<String, String>,
    ) -> Result<Self, String> {
        let mut chosen_ref = LOCKED_SANDBOX_RUNNER_REFS[0].to_string();
        for pinned in LOCKED_SANDBOX_RUNNER_REFS {
            if !pinned.starts_with("python@") && !pinned.starts_with("python:") {
                continue;
            }
            let check = run_direct_command(
                &docker.to_string_lossy(),
                &[
                    "image".to_string(),
                    "inspect".to_string(),
                    (*pinned).to_string(),
                ],
                Path::new("/"),
                env,
                10_000,
            );
            if check.ok() {
                chosen_ref = (*pinned).to_string();
                break;
            }
        }
        ensure_docker_image_present(docker, &chosen_ref, "internal-mux", env)?;
        let cname = spawn_container_name(run_id, "mux");
        let mut cmd = Command::new(docker);
        cmd.args([
            "run",
            "--rm",
            "-i",
            "--name",
            &cname,
            "--label",
            "pdd.managed=true",
            "--label",
            &format!("pdd.run_id={run_id}"),
            "--label",
            "pdd.need=pdd-internal-mux",
            "--network",
            internal_net,
            "--read-only",
            "--cap-drop",
            "ALL",
            "--security-opt",
            "no-new-privileges",
            &chosen_ref,
            "python3",
            "-u",
            "-c",
            STDIO_MUX_PY,
        ]);
        cmd.env_clear();
        for (k, v) in env {
            cmd.env(k, v);
        }
        cmd.stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());

        let mut child = cmd
            .spawn()
            .map_err(|e| format!("Failed to spawn internal network tunnel: {e}"))?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| "Internal network tunnel stdin unavailable".to_string())?;
        let mut stdout = child
            .stdout
            .take()
            .ok_or_else(|| "Internal network tunnel stdout unavailable".to_string())?;
        let stderr = child.stderr.take();

        let (ready_tx, ready_rx) = std::sync::mpsc::channel();
        let ready_handle = thread::spawn(move || {
            let mut magic = [0u8; 4];
            let res = stdout.read_exact(&mut magic).map(|()| (magic, stdout));
            let _ = ready_tx.send(res);
        });

        let stdout = match ready_rx.recv_timeout(Duration::from_secs(30)) {
            Ok(Ok((magic, stdout))) if &magic == b"PDDM" => {
                let _ = ready_handle.join();
                stdout
            }
            Ok(Ok((magic, _))) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = ready_handle.join();
                let _ = run_direct_command(
                    &docker.to_string_lossy(),
                    &["rm".to_string(), "-f".to_string(), cname],
                    Path::new("/"),
                    env,
                    5_000,
                );
                return Err(format!(
                    "Internal network tunnel returned unexpected handshake: {:?}",
                    magic
                ));
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = ready_handle.join();
                let mut err_buf = String::new();
                if let Some(mut se) = stderr {
                    let _ = se.read_to_string(&mut err_buf);
                }
                let _ = run_direct_command(
                    &docker.to_string_lossy(),
                    &["rm".to_string(), "-f".to_string(), cname],
                    Path::new("/"),
                    env,
                    5_000,
                );
                return Err(format!(
                    "Internal network tunnel failed to start: {}",
                    err_buf.trim()
                ));
            }
        };

        if let Some(mut se) = stderr {
            thread::spawn(move || {
                let mut sink = [0u8; 512];
                while matches!(se.read(&mut sink), Ok(n) if n > 0) {}
            });
        }

        let writer = Arc::new(Mutex::new(Some(stdin)));
        let conns: Arc<Mutex<BTreeMap<u32, TcpStream>>> = Arc::new(Mutex::new(BTreeMap::new()));
        let reader_conns = Arc::clone(&conns);
        let reader_thread = thread::spawn(move || {
            let mut stdout = stdout;
            let mut hdr = [0u8; 9];
            while stdout.read_exact(&mut hdr).is_ok() {
                let op = hdr[0];
                let cid = u32::from_be_bytes([hdr[1], hdr[2], hdr[3], hdr[4]]);
                let len = u32::from_be_bytes([hdr[5], hdr[6], hdr[7], hdr[8]]) as usize;
                let mut payload = vec![0u8; len];
                if len > 0 && stdout.read_exact(&mut payload).is_err() {
                    break;
                }
                match op {
                    MUX_OP_DATA => {
                        let stream_opt = reader_conns
                            .lock()
                            .ok()
                            .and_then(|g| g.get(&cid).and_then(|s| s.try_clone().ok()));
                        if let Some(mut s) = stream_opt {
                            if s.write_all(&payload).is_err() {
                                if let Ok(mut g) = reader_conns.lock() {
                                    if let Some(removed) = g.remove(&cid) {
                                        let _ = removed.shutdown(Shutdown::Both);
                                    }
                                }
                            }
                        }
                    }
                    MUX_OP_CLOSE => {
                        if let Ok(mut g) = reader_conns.lock() {
                            if let Some(removed) = g.remove(&cid) {
                                let _ = removed.shutdown(Shutdown::Both);
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Ok(mut g) = reader_conns.lock() {
                for s in g.values() {
                    let _ = s.shutdown(Shutdown::Both);
                }
                g.clear();
            }
        });

        Ok(Self {
            container_name: cname,
            child,
            writer,
            conns,
            next_cid: Arc::new(AtomicU32::new(1)),
            reader_thread: Some(reader_thread),
        })
    }

    fn write_frame(writer: &Mutex<Option<ChildStdin>>, op: u8, cid: u32, payload: &[u8]) -> bool {
        let Ok(mut guard) = writer.lock() else {
            return false;
        };
        let Some(stdin) = guard.as_mut() else {
            return false;
        };
        let mut hdr = [0u8; 9];
        hdr[0] = op;
        hdr[1..5].copy_from_slice(&cid.to_be_bytes());
        hdr[5..9].copy_from_slice(&(payload.len() as u32).to_be_bytes());
        if stdin.write_all(&hdr).is_err() {
            return false;
        }
        if !payload.is_empty() && stdin.write_all(payload).is_err() {
            return false;
        }
        stdin.flush().is_ok()
    }

    fn start_forwarder(
        &self,
        target_ip: &str,
        target_port: u16,
        stop: Arc<AtomicBool>,
    ) -> Result<(u16, JoinHandle<()>), String> {
        let listener = TcpListener::bind("127.0.0.1:0")
            .map_err(|e| format!("Failed to bind mux spawn bridge: {e}"))?;
        let local_port = listener
            .local_addr()
            .map_err(|e| format!("Failed to inspect mux spawn bridge addr: {e}"))?
            .port();
        let _ = listener.set_nonblocking(true);
        let writer = Arc::clone(&self.writer);
        let conns = Arc::clone(&self.conns);
        let next_cid = Arc::clone(&self.next_cid);
        let target = format!("{target_ip}:{target_port}");

        let handle = thread::spawn(move || {
            while !stop.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((mut client, _)) => {
                        let _ = client.set_nonblocking(false);
                        let _ = client.set_nodelay(true);
                        let _ = client.set_read_timeout(Some(Duration::from_millis(500)));
                        let cid = next_cid.fetch_add(1, Ordering::SeqCst);
                        let Ok(cloned) = client.try_clone() else {
                            continue;
                        };
                        if let Ok(mut g) = conns.lock() {
                            g.insert(cid, cloned);
                        }
                        if !Self::write_frame(&writer, MUX_OP_OPEN, cid, target.as_bytes()) {
                            if let Ok(mut g) = conns.lock() {
                                g.remove(&cid);
                            }
                            let _ = client.shutdown(Shutdown::Both);
                            continue;
                        }
                        let c_stop = Arc::clone(&stop);
                        let c_writer = Arc::clone(&writer);
                        let c_conns = Arc::clone(&conns);
                        thread::spawn(move || {
                            let mut buf = [0u8; 16_384];
                            loop {
                                if c_stop.load(Ordering::SeqCst) {
                                    break;
                                }
                                match client.read(&mut buf) {
                                    Ok(0) => break,
                                    Ok(n) => {
                                        if !Self::write_frame(
                                            &c_writer,
                                            MUX_OP_DATA,
                                            cid,
                                            &buf[..n],
                                        ) {
                                            break;
                                        }
                                    }
                                    Err(ref e)
                                        if e.kind() == ErrorKind::WouldBlock
                                            || e.kind() == ErrorKind::TimedOut =>
                                    {
                                        continue;
                                    }
                                    Err(_) => break,
                                }
                            }
                            let _ = Self::write_frame(&c_writer, MUX_OP_CLOSE, cid, &[]);
                            if let Ok(mut g) = c_conns.lock() {
                                g.remove(&cid);
                            }
                            let _ = client.shutdown(Shutdown::Both);
                        });
                    }
                    Err(ref e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });
        Ok((local_port, handle))
    }

    fn stop(&mut self, docker: Option<&Path>, env: &BTreeMap<String, String>) {
        // Kill the child and close client sockets FIRST so any in-flight `write_frame`
        // holding `self.writer` immediately fails with EPIPE instead of deadlocking.
        let _ = self.child.kill();
        if let Ok(mut g) = self.conns.lock() {
            for s in g.values() {
                let _ = s.shutdown(Shutdown::Both);
            }
            g.clear();
        }
        let _ = self.child.wait();
        if let Ok(mut w) = self.writer.lock() {
            w.take();
        }
        if let Some(h) = self.reader_thread.take() {
            let _ = h.join();
        }
        if let Some(d) = docker {
            let _ = run_direct_command(
                &d.to_string_lossy(),
                &[
                    "rm".to_string(),
                    "-f".to_string(),
                    self.container_name.clone(),
                ],
                Path::new("/"),
                env,
                5_000,
            );
        }
    }
}

pub struct SpawnManager {
    run_id: String,
    docker_bin: Option<PathBuf>,
    env: BTreeMap<String, String>,
    containers: Vec<String>,
    internal_network: Option<String>,
    direct_bridge_supported: Option<bool>,
    stdio_mux: Option<StdioMuxBridge>,
    forwarder_stop: Arc<AtomicBool>,
    forwarder_threads: Vec<JoinHandle<()>>,
    endpoints: BTreeMap<String, u16>,
    endpoint_owners: BTreeMap<String, String>,
}

impl SpawnManager {
    pub fn new(run_id: &str, repo_root: &Path, env: &BTreeMap<String, String>) -> Self {
        let docker_bin = find_host_tool_outside_repo("docker", repo_root, env)
            .map(|id| PathBuf::from(id.path()));
        Self {
            run_id: run_id.to_string(),
            docker_bin,
            env: env.clone(),
            containers: Vec::new(),
            internal_network: None,
            direct_bridge_supported: None,
            stdio_mux: None,
            forwarder_stop: Arc::new(AtomicBool::new(false)),
            forwarder_threads: Vec::new(),
            endpoints: BTreeMap::new(),
            endpoint_owners: BTreeMap::new(),
        }
    }

    /// Return the active per-run Docker `--internal` network name.
    pub fn internal_network_name(&self) -> Option<&str> {
        self.internal_network.as_deref()
    }

    /// Start all declared digest-pinned image spawns needed by eligible clauses,
    /// returning `(endpoints, endpoint_owners)` where each endpoint name (e.g. `mailpit_smtp`)
    /// maps explicitly to its private localhost port and canonical owning `need_id` (`mailpit`).
    pub fn start_image_spawns(
        &mut self,
        needed_ids: &[String],
        needs: &BTreeMap<String, NeedSpec>,
    ) -> Result<SpawnedEndpoints, String> {
        for need_id in needed_ids {
            let Some(NeedSpec::Spawn(SpawnTarget::Image { alias })) = needs.get(need_id) else {
                continue;
            };
            self.start_one_catalog_container(need_id, alias)?;
        }
        Ok((self.endpoints.clone(), self.endpoint_owners.clone()))
    }

    /// Validate all declared relative `program` spawns against `work_dir` WITHOUT
    /// executing anything on the host; returns specifications to run strictly inside
    /// the active sandbox boundary.
    pub fn validate_program_spawns(
        needed_ids: &[String],
        needs: &BTreeMap<String, NeedSpec>,
        work_dir: &Path,
    ) -> Result<Vec<SandboxedProgramSpawn>, String> {
        let canon_work =
            std::fs::canonicalize(work_dir).map_err(|e| format!("Invalid work dir: {e}"))?;
        let mut out = Vec::new();
        for need_id in needed_ids {
            let Some(NeedSpec::Spawn(SpawnTarget::Program {
                program,
                args,
                ports,
            })) = needs.get(need_id)
            else {
                continue;
            };
            let candidate = canon_work.join(program);
            let canon_prog = std::fs::canonicalize(&candidate).map_err(|e| {
                format!("Program spawn \"{need_id}\" not found in disposable copy: {e}")
            })?;
            if !canon_prog.starts_with(&canon_work) || !canon_prog.is_file() {
                return Err(format!(
                    "Program spawn \"{need_id}\" escapes disposable copy."
                ));
            }
            for (ep_name, &port) in ports {
                validate_safe_program_spawn_port(need_id, ep_name, port)?;
            }
            let rel_program = canon_prog
                .strip_prefix(&canon_work)
                .map(|p| p.to_string_lossy().replace('\\', "/"))
                .unwrap_or_else(|_| program.clone());
            out.push(SandboxedProgramSpawn {
                need_id: need_id.clone(),
                rel_program,
                args: args.clone(),
                ports: ports.clone(),
            });
        }
        Ok(out)
    }

    /// Check whether Linux host can route directly to Docker `--internal` bridge container IPs.
    /// Returns `false` for Rootless Docker (RootlessKit netns) and Docker Desktop for Linux (VM),
    /// where containers publish strictly to `127.0.0.1:0` while keeping NOSUPERUSER & Redis locks.
    fn supports_direct_internal_bridge(&mut self) -> bool {
        if let Some(cached) = self.direct_bridge_supported {
            return cached;
        }
        let supported = if self
            .env
            .get("PDD_LIVE_LOCAL_FORCE_STDIO_MUX")
            .map(|v| v.trim())
            == Some("1")
        {
            false
        } else if cfg!(target_os = "linux") {
            let Some(docker) = self.docker_bin.as_deref() else {
                self.direct_bridge_supported = Some(false);
                return false;
            };
            let info = run_direct_command(
                &docker.to_string_lossy(),
                &[
                    "info".to_string(),
                    "--format".to_string(),
                    "{{.SecurityOptions}} {{.OperatingSystem}}".to_string(),
                ],
                Path::new("/"),
                &self.env,
                5_000,
            );
            if !info.ok() {
                false
            } else {
                let lower = info.stdout().to_ascii_lowercase();
                !lower.contains("name=rootless") && !lower.contains("docker desktop")
            }
        } else {
            false
        };
        self.direct_bridge_supported = Some(supported);
        supported
    }

    fn ensure_internal_network(&mut self) -> Result<String, String> {
        if let Some(ref existing) = self.internal_network {
            return Ok(existing.clone());
        }
        let docker = self
            .docker_bin
            .as_deref()
            .ok_or_else(|| "Docker binary unavailable for internal spawn network".to_string())?;
        let net_name = spawn_network_name(&self.run_id);
        let res = run_direct_command(
            &docker.to_string_lossy(),
            &[
                "network".to_string(),
                "create".to_string(),
                "--internal".to_string(),
                "--label".to_string(),
                "pdd.managed=true".to_string(),
                "--label".to_string(),
                format!("pdd.run_id={}", self.run_id),
                net_name.clone(),
            ],
            Path::new("/"),
            &self.env,
            15_000,
        );
        if !res.ok() {
            return Err(format!(
                "Failed to create egress-blocked Docker --internal network \"{net_name}\": {}",
                res.stderr().trim()
            ));
        }
        self.internal_network = Some(net_name.clone());
        Ok(net_name)
    }

    fn ensure_stdio_mux(&mut self, internal_net: &str) -> Result<(), String> {
        if self.stdio_mux.is_some() {
            return Ok(());
        }
        let docker = self
            .docker_bin
            .as_deref()
            .ok_or_else(|| "Docker binary unavailable for internal network tunnel".to_string())?;
        let mux = StdioMuxBridge::start(docker, &self.run_id, internal_net, &self.env)?;
        self.stdio_mux = Some(mux);
        Ok(())
    }

    fn start_one_catalog_container(&mut self, need_id: &str, alias: &str) -> Result<(), String> {
        let entry = lookup_catalog_image(alias)
            .ok_or_else(|| format!("Unknown catalog image alias \"{alias}\""))?;
        // ALWAYS attach every catalog container ONLY to a per-run `--internal` network so
        // outbound internet egress is blocked on macOS, Windows, rootless Linux, and Linux.
        let internal_net = self.ensure_internal_network()?;
        let use_direct_bridge = self.supports_direct_internal_bridge();
        if !use_direct_bridge {
            self.ensure_stdio_mux(&internal_net)?;
        }

        let docker = self
            .docker_bin
            .as_deref()
            .ok_or_else(|| format!("Docker binary unavailable for spawn \"{need_id}\""))?
            .to_path_buf();

        let mut chosen_ref = entry.primary_ref();
        let mut found_local = false;
        for pinned in entry.accepted_refs() {
            let check = run_direct_command(
                &docker.to_string_lossy(),
                &["image".to_string(), "inspect".to_string(), pinned.clone()],
                Path::new("/"),
                &self.env,
                10_000,
            );
            if check.ok() {
                chosen_ref = pinned;
                found_local = true;
                break;
            }
        }
        if !found_local {
            ensure_docker_image_present(&docker, &chosen_ref, need_id, &self.env)?;
        }

        let cname = spawn_container_name(&self.run_id, need_id);
        // Track deterministic container name BEFORE invoking `docker run` so teardown/Drop
        // always sweeps it even if `docker run` times out mid-create.
        self.containers.push(cname.clone());
        let mut args = build_catalog_container_run_args(
            &self.run_id,
            need_id,
            alias,
            entry,
            &chosen_ref,
            &internal_net,
        );
        args.insert(1, cname.clone());
        args.insert(1, "--name".to_string());

        let res = run_direct_command(
            &docker.to_string_lossy(),
            &args,
            Path::new("/"),
            &self.env,
            45_000,
        );
        if !res.ok() {
            let _ = run_direct_command(
                &docker.to_string_lossy(),
                &["rm".to_string(), "-f".to_string(), cname],
                Path::new("/"),
                &self.env,
                10_000,
            );
            let detail = if res.timed_out() {
                "docker run timed out".to_string()
            } else {
                res.stderr().trim().to_string()
            };
            return Err(format!(
                "Failed to start digest-pinned spawn \"{need_id}\" ({alias}): {detail}"
            ));
        }
        let cid = res.stdout().trim().to_string();
        if cid.is_empty() {
            return Err(format!(
                "Docker returned empty container ID for \"{need_id}\""
            ));
        }
        self.containers.push(cid.clone());

        let ip_res = run_direct_command(
            &docker.to_string_lossy(),
            &[
                "inspect".to_string(),
                "-f".to_string(),
                "{{range .NetworkSettings.Networks}}{{.IPAddress}}{{end}}".to_string(),
                cid.clone(),
            ],
            Path::new("/"),
            &self.env,
            10_000,
        );
        let container_ip = ip_res.stdout().trim().to_string();
        if !ip_res.ok() || container_ip.is_empty() {
            return Err(format!(
                "Failed to resolve internal IP for catalog container \"{need_id}\""
            ));
        }

        let mut ready_host_port = None;
        for port in entry.ports() {
            let mapped = if use_direct_bridge {
                self.start_loopback_forwarder(&container_ip, port.port())?
            } else {
                self.start_stdio_mux_forwarder(&container_ip, port.port())?
            };

            let ep_key = if entry.ports().len() == 1 {
                need_id.to_string()
            } else {
                format!("{need_id}_{}", port.name())
            };
            self.endpoint_owners
                .insert(ep_key.clone(), need_id.to_string());
            self.endpoints.insert(ep_key, mapped);
            if port.port() == entry.readiness_port() {
                ready_host_port = Some(mapped);
            }
        }

        if let Some(hp) = ready_host_port {
            wait_for_catalog_container_ready(&docker, &cid, need_id, alias, hp, &self.env)?;
        }
        if alias == "postgres" {
            provision_postgres_non_superuser_role(&docker, &cid, need_id, &self.env)?;
        }
        Ok(())
    }

    fn start_loopback_forwarder(
        &mut self,
        target_ip: &str,
        target_port: u16,
    ) -> Result<u16, String> {
        let listener = TcpListener::bind("127.0.0.1:0")
            .map_err(|e| format!("Failed to bind local spawn bridge: {e}"))?;
        let local_port = listener
            .local_addr()
            .map_err(|e| format!("Failed to inspect local spawn bridge addr: {e}"))?
            .port();
        let _ = listener.set_nonblocking(true);
        let stop = Arc::clone(&self.forwarder_stop);
        let target = format!("{target_ip}:{target_port}");
        let handle = thread::spawn(move || {
            while !stop.load(Ordering::SeqCst) {
                match listener.accept() {
                    Ok((client, _)) => {
                        let _ = client.set_nonblocking(false);
                        let target_addr = target.clone();
                        let conn_stop = Arc::clone(&stop);
                        thread::spawn(move || {
                            let Ok(upstream) = TcpStream::connect(&target_addr) else {
                                return;
                            };
                            let _ = client.set_nodelay(true);
                            let _ = upstream.set_nodelay(true);
                            let _ = client.set_read_timeout(Some(Duration::from_millis(500)));
                            let _ = upstream.set_read_timeout(Some(Duration::from_millis(500)));
                            let (Ok(mut c_in), Ok(mut u_out)) =
                                (client.try_clone(), upstream.try_clone())
                            else {
                                return;
                            };
                            let stop1 = Arc::clone(&conn_stop);
                            let t1 = thread::spawn(move || {
                                copy_stream_until_stop(&mut c_in, &mut u_out, &stop1);
                                let _ = u_out.shutdown(Shutdown::Write);
                            });
                            let mut u_in = upstream;
                            let mut c_out = client;
                            copy_stream_until_stop(&mut u_in, &mut c_out, &conn_stop);
                            let _ = c_out.shutdown(Shutdown::Write);
                            let _ = t1.join();
                        });
                    }
                    Err(ref e) if e.kind() == ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(10));
                    }
                    Err(_) => break,
                }
            }
        });
        self.forwarder_threads.push(handle);
        Ok(local_port)
    }

    fn start_stdio_mux_forwarder(
        &mut self,
        target_ip: &str,
        target_port: u16,
    ) -> Result<u16, String> {
        let mux = self
            .stdio_mux
            .as_ref()
            .ok_or_else(|| "Internal network tunnel is not running".to_string())?;
        let (local_port, handle) =
            mux.start_forwarder(target_ip, target_port, Arc::clone(&self.forwarder_stop))?;
        self.forwarder_threads.push(handle);
        Ok(local_port)
    }

    pub fn child_pids(&self) -> Vec<u32> {
        Vec::new()
    }

    /// Force-remove every spawned container, internal tunnel, and per-run `--internal` network.
    pub fn teardown(&mut self) -> bool {
        self.forwarder_stop.store(true, Ordering::SeqCst);
        if let Some(mut mux) = self.stdio_mux.take() {
            mux.stop(self.docker_bin.as_deref(), &self.env);
        }
        for h in self.forwarder_threads.drain(..) {
            let _ = h.join();
        }
        let mut ok = true;
        if let Some(docker) = self.docker_bin.as_deref() {
            let mut cids: Vec<String> = std::mem::take(&mut self.containers);
            let listed = run_direct_command(
                &docker.to_string_lossy(),
                &[
                    "ps".to_string(),
                    "-aq".to_string(),
                    "--filter".to_string(),
                    "label=pdd.managed=true".to_string(),
                    "--filter".to_string(),
                    format!("label=pdd.run_id={}", self.run_id),
                ],
                Path::new("/"),
                &self.env,
                15_000,
            );
            if listed.ok() {
                for line in listed.stdout().lines() {
                    let id = line.trim();
                    if !id.is_empty()
                        && !cids.iter().any(|c| c.starts_with(id) || id.starts_with(c))
                    {
                        cids.push(id.to_string());
                    }
                }
            }
            for cid in cids {
                let rm = run_direct_command(
                    &docker.to_string_lossy(),
                    &["rm".to_string(), "-f".to_string(), cid],
                    Path::new("/"),
                    &self.env,
                    10_000,
                );
                if !rm.ok() {
                    let stderr = rm.stderr().to_ascii_lowercase();
                    if !stderr.contains("no such container")
                        && !stderr.contains("already in progress")
                    {
                        ok = false;
                    }
                }
            }

            // Remove per-run egress-blocked Docker `--internal` network (if created).
            let mut nets: Vec<String> = Vec::new();
            if let Some(n) = self.internal_network.take() {
                nets.push(n);
            }
            let listed_nets = run_direct_command(
                &docker.to_string_lossy(),
                &[
                    "network".to_string(),
                    "ls".to_string(),
                    "-q".to_string(),
                    "--filter".to_string(),
                    "label=pdd.managed=true".to_string(),
                    "--filter".to_string(),
                    format!("label=pdd.run_id={}", self.run_id),
                ],
                Path::new("/"),
                &self.env,
                10_000,
            );
            if listed_nets.ok() {
                for line in listed_nets.stdout().lines() {
                    let nid = line.trim();
                    if !nid.is_empty() && !nets.iter().any(|n| n == nid) {
                        nets.push(nid.to_string());
                    }
                }
            }
            for net in nets {
                let rm = run_direct_command(
                    &docker.to_string_lossy(),
                    &["network".to_string(), "rm".to_string(), net],
                    Path::new("/"),
                    &self.env,
                    10_000,
                );
                if !rm.ok() {
                    let stderr = rm.stderr().to_ascii_lowercase();
                    if !stderr.contains("no such network") && !stderr.contains("not found") {
                        ok = false;
                    }
                }
            }
        }
        ok
    }
}

impl Drop for SpawnManager {
    fn drop(&mut self) {
        let _ = self.teardown();
    }
}

/// Well-known host daemon/database/debugger ports that a repo-local `program` spawn may
/// NEVER claim (prevents localhost pivot to host Homebrew Postgres/Redis/Ollama/Docker on Seatbelt).
pub(crate) const FORBIDDEN_PROGRAM_SPAWN_PORTS: &[u16] = &[
    22, 2375, 2376, 3306, 5432, 5433, 5900, 6379, 9222, 9229, 11434, 27017,
];

pub(crate) fn is_forbidden_program_spawn_port(port: u16) -> bool {
    port < 1024 || FORBIDDEN_PROGRAM_SPAWN_PORTS.contains(&port)
}

fn validate_safe_program_spawn_port(need_id: &str, ep_name: &str, port: u16) -> Result<(), String> {
    if is_forbidden_program_spawn_port(port) {
        return Err(format!(
            "Program spawn \"{need_id}\" endpoint \"{ep_name}\" port {port} is a reserved host service port."
        ));
    }
    // Verify NO host process is already listening on 127.0.0.1:<port> or [::1]:<port>
    // (critical on macOS Seatbelt where sandbox shares the host loopback namespace).
    let v4 = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), port);
    if TcpStream::connect_timeout(&v4, Duration::from_millis(50)).is_ok() {
        return Err(format!(
            "Program spawn \"{need_id}\" port {port} is already occupied on host loopback."
        ));
    }
    let v6 = SocketAddr::new(IpAddr::V6(Ipv6Addr::LOCALHOST), port);
    if TcpStream::connect_timeout(&v6, Duration::from_millis(50)).is_ok() {
        return Err(format!(
            "Program spawn \"{need_id}\" port {port} is already occupied on host IPv6 loopback."
        ));
    }
    match TcpListener::bind(v4) {
        Ok(probe) => drop(probe),
        Err(_) => {
            return Err(format!(
                "Program spawn \"{need_id}\" port {port} is already bound on host loopback."
            ));
        }
    }
    Ok(())
}

fn ensure_docker_image_present(
    docker: &Path,
    image_ref: &str,
    label: &str,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let inspect = run_direct_command(
        &docker.to_string_lossy(),
        &[
            "image".to_string(),
            "inspect".to_string(),
            image_ref.to_string(),
        ],
        Path::new("/"),
        env,
        10_000,
    );
    if inspect.ok() {
        return Ok(());
    }
    let pull = run_direct_command(
        &docker.to_string_lossy(),
        &["pull".to_string(), image_ref.to_string()],
        Path::new("/"),
        env,
        IMAGE_PULL_TIMEOUT_MS,
    );
    if !pull.ok() {
        return Err(format!(
            "Failed to pull digest-pinned image for \"{label}\" ({image_ref}): {}",
            if pull.timed_out() {
                "docker pull timed out".to_string()
            } else {
                pull.stderr().trim().to_string()
            }
        ));
    }
    Ok(())
}

/// Send an 8-byte PostgreSQL SSLRequest packet through the forwarded `127.0.0.1:<host_port>`
/// and verify Postgres replies with `'N'` or `'S'` — proving the forwarding path actually
/// reaches Postgres inside the `--internal` container (not just local listener accept).
fn probe_postgres_forwarded_ssl_request(host_port: u16) -> bool {
    let Ok(mut stream) = TcpStream::connect(("127.0.0.1", host_port)) else {
        return false;
    };
    let _ = stream.set_read_timeout(Some(Duration::from_millis(1_500)));
    let _ = stream.set_write_timeout(Some(Duration::from_millis(1_500)));
    const SSL_REQUEST: [u8; 8] = [0, 0, 0, 8, 4, 210, 22, 47];
    if stream.write_all(&SSL_REQUEST).is_err() {
        return false;
    }
    let mut reply = [0u8; 1];
    matches!(stream.read(&mut reply), Ok(1) if reply[0] == b'N' || reply[0] == b'S')
}

fn copy_stream_until_stop(reader: &mut TcpStream, writer: &mut TcpStream, stop: &AtomicBool) {
    let mut buf = [0u8; 16_384];
    loop {
        if stop.load(Ordering::SeqCst) {
            break;
        }
        match reader.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                if writer.write_all(&buf[..n]).is_err() {
                    break;
                }
            }
            Err(ref e) if e.kind() == ErrorKind::WouldBlock || e.kind() == ErrorKind::TimedOut => {
                continue;
            }
            Err(_) => break,
        }
    }
}

static SPAWN_CONTAINER_SEQ: AtomicU64 = AtomicU64::new(1);

fn spawn_container_name(run_id: &str, need_id: &str) -> String {
    let safe_run: String = run_id
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .take(12)
        .collect();
    let safe_need: String = need_id
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .take(12)
        .collect();
    let seq = SPAWN_CONTAINER_SEQ.fetch_add(1, Ordering::Relaxed);
    format!(
        "pdd-spn-{}-{}-{}-{seq}",
        if safe_run.is_empty() {
            "run"
        } else {
            &safe_run
        },
        if safe_need.is_empty() {
            "svc"
        } else {
            &safe_need
        },
        std::process::id()
    )
}

fn spawn_network_name(run_id: &str) -> String {
    let safe_run: String = run_id
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .take(12)
        .collect();
    let seq = SPAWN_CONTAINER_SEQ.fetch_add(1, Ordering::Relaxed);
    format!(
        "pdd-int-{}-{}-{seq}",
        if safe_run.is_empty() {
            "run"
        } else {
            &safe_run
        },
        std::process::id()
    )
}

fn generate_ephemeral_bootstrap_password() -> String {
    #[cfg(unix)]
    {
        if let Ok(mut f) = std::fs::File::open("/dev/urandom") {
            let mut buf = [0u8; 16];
            if f.read_exact(&mut buf).is_ok() {
                let mut hex = String::with_capacity(32);
                for b in buf {
                    hex.push_str(&format!("{b:02x}"));
                }
                return hex;
            }
        }
    }
    format!(
        "pddboot-{}-{}",
        std::process::id(),
        SPAWN_CONTAINER_SEQ.fetch_add(1, Ordering::Relaxed)
    )
}

/// Create the non-superuser `pdd` role owning `pdd_test` inside the spawned Postgres container
/// so sandboxed/bridged checks CANNOT run `COPY ... TO PROGRAM`, `pg_read_file`, or `lo_import`.
fn provision_postgres_non_superuser_role(
    docker: &Path,
    cid: &str,
    need_id: &str,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let sql = "DO $$ BEGIN IF NOT EXISTS (SELECT 1 FROM pg_roles WHERE rolname = 'pdd') THEN CREATE ROLE pdd LOGIN PASSWORD 'pdd_local' NOSUPERUSER NOCREATEDB NOCREATEROLE NOINHERIT; END IF; END $$; ALTER DATABASE pdd_test OWNER TO pdd; GRANT ALL ON SCHEMA public TO pdd;";
    let res = run_direct_command(
        &docker.to_string_lossy(),
        &[
            "exec".to_string(),
            cid.to_string(),
            "psql".to_string(),
            "-U".to_string(),
            "pdd_bootstrap".to_string(),
            "-d".to_string(),
            "pdd_test".to_string(),
            "-v".to_string(),
            "ON_ERROR_STOP=1".to_string(),
            "-c".to_string(),
            sql.to_string(),
        ],
        Path::new("/"),
        env,
        10_000,
    );
    if !res.ok() {
        return Err(format!(
            "Failed to provision non-superuser Postgres role for \"{need_id}\": {}",
            res.stderr().trim()
        ));
    }
    Ok(())
}

/// Build least-privilege `docker run` arguments for one digest-pinned catalog service.
pub(crate) fn build_catalog_container_run_args(
    run_id: &str,
    need_id: &str,
    alias: &str,
    entry: &CatalogImage,
    chosen_ref: &str,
    internal_network: &str,
) -> Vec<String> {
    let mut args = vec![
        "run".to_string(),
        "-d".to_string(),
        "--rm".to_string(),
        "--label".to_string(),
        "pdd.managed=true".to_string(),
        "--label".to_string(),
        format!("pdd.run_id={run_id}"),
        "--label".to_string(),
        format!("pdd.need={need_id}"),
        "--cap-drop".to_string(),
        "ALL".to_string(),
        "--security-opt".to_string(),
        "no-new-privileges".to_string(),
        "--network".to_string(),
        internal_network.to_string(),
    ];

    match alias {
        "postgres" => {
            // Official postgres entrypoint runs initdb and drops from root to postgres user.
            for cap in ["CHOWN", "SETUID", "SETGID", "DAC_OVERRIDE", "FOWNER"] {
                args.push("--cap-add".to_string());
                args.push(cap.to_string());
            }
        }
        "redis" => {
            // Run directly as non-root `redis` user so zero Linux capabilities are needed.
            args.push("--user".to_string());
            args.push("redis".to_string());
        }
        _ => {}
    }

    if alias == "postgres" {
        // Boot Postgres with an internal-only superuser (`pdd_bootstrap`) and random password
        // NEVER exposed to the sandbox; `provision_postgres_non_superuser_role` then creates
        // the `NOSUPERUSER` `pdd` role so `COPY ... TO PROGRAM` is always denied.
        args.push("-e".to_string());
        args.push("POSTGRES_USER=pdd_bootstrap".to_string());
        args.push("-e".to_string());
        args.push(format!(
            "POSTGRES_PASSWORD={}",
            generate_ephemeral_bootstrap_password()
        ));
        args.push("-e".to_string());
        args.push("POSTGRES_DB=pdd_test".to_string());
    } else {
        for kv in entry.env() {
            args.push("-e".to_string());
            args.push(format!("{}={}", kv.key(), kv.value()));
        }
    }

    args.push(chosen_ref.to_string());
    if alias == "redis" {
        // Disable outbound-replication, module-loading, and filesystem/config escape commands.
        args.push("redis-server".to_string());
        for disabled in [
            "REPLICAOF",
            "SLAVEOF",
            "CONFIG",
            "MODULE",
            "DEBUG",
            "MIGRATE",
            "SAVE",
            "BGSAVE",
        ] {
            args.push("--rename-command".to_string());
            args.push(disabled.to_string());
            args.push(String::new());
        }
    }
    args
}

fn check_container_running(
    docker: &Path,
    cid: &str,
    env: &BTreeMap<String, String>,
) -> Option<bool> {
    let res = run_direct_command(
        &docker.to_string_lossy(),
        &[
            "inspect".to_string(),
            "-f".to_string(),
            "{{.State.Running}}".to_string(),
            cid.to_string(),
        ],
        Path::new("/"),
        env,
        5_000,
    );
    if res.timed_out() {
        // Under heavy Docker daemon load, treat an inspect timeout as inconclusive
        // rather than falsely declaring the container exited.
        return None;
    }
    if !res.ok() {
        return Some(false);
    }
    Some(res.stdout().trim() == "true")
}

fn read_container_tail_logs(docker: &Path, cid: &str, env: &BTreeMap<String, String>) -> String {
    let res = run_direct_command(
        &docker.to_string_lossy(),
        &[
            "logs".to_string(),
            "--tail".to_string(),
            "8".to_string(),
            cid.to_string(),
        ],
        Path::new("/"),
        env,
        2_000,
    );
    let combined = format!("{} {}", res.stderr().trim(), res.stdout().trim());
    combined.trim().chars().take(240).collect()
}

fn probe_postgres_tcp_ready(docker: &Path, cid: &str, env: &BTreeMap<String, String>) -> bool {
    // Check TCP 127.0.0.1:5432 inside the container (initdb's temporary server only binds Unix
    // sockets with listen_addresses='', so TCP readiness only succeeds after initdb finishes).
    let res = run_direct_command(
        &docker.to_string_lossy(),
        &[
            "exec".to_string(),
            cid.to_string(),
            "pg_isready".to_string(),
            "-h".to_string(),
            "127.0.0.1".to_string(),
            "-p".to_string(),
            "5432".to_string(),
            "-U".to_string(),
            "pdd_bootstrap".to_string(),
            "-d".to_string(),
            "pdd_test".to_string(),
        ],
        Path::new("/"),
        env,
        3_000,
    );
    res.ok()
}

fn probe_redis_ping(port: u16) -> bool {
    let Ok(mut stream) = TcpStream::connect(("127.0.0.1", port)) else {
        return false;
    };
    let _ = stream.set_read_timeout(Some(Duration::from_millis(800)));
    let _ = stream.set_write_timeout(Some(Duration::from_millis(800)));
    if stream.write_all(b"PING\r\n").is_err() {
        return false;
    }
    let mut buf = [0u8; 32];
    match stream.read(&mut buf) {
        Ok(n) if n >= 5 => buf[..n].starts_with(b"+PONG"),
        _ => false,
    }
}

fn probe_http_200(port: u16, path: &str) -> bool {
    let Ok(mut stream) = TcpStream::connect(("127.0.0.1", port)) else {
        return false;
    };
    let _ = stream.set_read_timeout(Some(Duration::from_millis(1_000)));
    let _ = stream.set_write_timeout(Some(Duration::from_millis(1_000)));
    let req = format!("GET {path} HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n");
    if stream.write_all(req.as_bytes()).is_err() {
        return false;
    }
    let mut buf = [0u8; 64];
    match stream.read(&mut buf) {
        Ok(n) if n >= 12 => {
            let head = &buf[..n];
            head.starts_with(b"HTTP/1.1 200") || head.starts_with(b"HTTP/1.0 200")
        }
        _ => false,
    }
}

fn wait_for_catalog_container_ready(
    docker: &Path,
    cid: &str,
    need_id: &str,
    alias: &str,
    host_port: u16,
    env: &BTreeMap<String, String>,
) -> Result<(), String> {
    let timeout_ms = match alias {
        "postgres" => POSTGRES_READY_TIMEOUT_MS,
        "localstack" => LOCALSTACK_READY_TIMEOUT_MS,
        _ => CONTAINER_READY_TIMEOUT_MS,
    };
    let deadline = Instant::now() + Duration::from_millis(timeout_ms);
    let mut consecutive_ok: u8 = 0;
    let required_consecutive: u8 = if alias == "postgres" { 2 } else { 1 };

    while Instant::now() < deadline {
        if check_container_running(docker, cid, env) == Some(false) {
            let tail = read_container_tail_logs(docker, cid, env);
            return Err(format!(
                "Spawn \"{need_id}\" ({alias}) exited before becoming ready: {tail}"
            ));
        }

        let probe_ok = match alias {
            "postgres" => {
                probe_postgres_tcp_ready(docker, cid, env)
                    && probe_postgres_forwarded_ssl_request(host_port)
            }
            "redis" => probe_redis_ping(host_port),
            "mailpit" => probe_http_200(host_port, "/api/v1/info"),
            "localstack" => probe_http_200(host_port, "/_localstack/health"),
            _ => TcpStream::connect(("127.0.0.1", host_port)).is_ok(),
        };

        if probe_ok {
            consecutive_ok += 1;
            if consecutive_ok >= required_consecutive {
                return Ok(());
            }
            thread::sleep(Duration::from_millis(250));
        } else {
            consecutive_ok = 0;
            thread::sleep(Duration::from_millis(200));
        }
    }

    let tail = read_container_tail_logs(docker, cid, env);
    Err(format!(
        "Spawn \"{need_id}\" ({alias}) did not pass readiness check on 127.0.0.1:{host_port}{}",
        if tail.is_empty() {
            String::new()
        } else {
            format!(" ({tail})")
        }
    ))
}

/// Shell-quote a single argument safely for POSIX `/bin/sh` inside the sandbox.
pub fn shell_quote(s: &str) -> String {
    format!("'{}'", s.replace('\'', "'\\''"))
}

/// Build a self-contained POSIX `/bin/sh` wrapper script that starts all declared
/// sandbox-internal `program` spawns, waits for their declared loopback ports,
/// executes `check_cmd`, and cleanly terminates all spawn children on exit/trap.
pub fn wrap_check_with_sandboxed_program_spawns(
    spawns: &[SandboxedProgramSpawn],
    check_cmd: &str,
) -> String {
    if spawns.is_empty() {
        return check_cmd.to_string();
    }
    let mut script = String::new();
    script.push_str("PDD_SPAWN_PIDS=\"\"\n");
    script.push_str("pdd_cleanup_spawns() {\n");
    script
        .push_str("  for _p in $PDD_SPAWN_PIDS; do kill -TERM \"$_p\" 2>/dev/null || true; done\n");
    script.push_str("  sleep 0.05 2>/dev/null || true\n");
    script
        .push_str("  for _p in $PDD_SPAWN_PIDS; do kill -KILL \"$_p\" 2>/dev/null || true; done\n");
    script.push_str("  wait 2>/dev/null || true\n");
    script.push_str("}\n");
    script.push_str("trap pdd_cleanup_spawns EXIT INT TERM\n");
    script.push_str("export NO_PROXY=\"127.0.0.1,localhost,::1${NO_PROXY:+,$NO_PROXY}\"\n");
    script.push_str("export no_proxy=\"$NO_PROXY\"\n");

    for sp in spawns {
        let rel = if sp.rel_program.starts_with("./") {
            sp.rel_program.clone()
        } else {
            format!("./{}", sp.rel_program)
        };
        let mut launch = shell_quote(&rel);
        for arg in &sp.args {
            launch.push(' ');
            launch.push_str(&shell_quote(arg));
        }
        script.push_str(&format!("{launch} </dev/null >/dev/null 2>&1 &\n"));
        script.push_str("PDD_SPAWN_PIDS=\"$PDD_SPAWN_PIDS $!\"\n");
        for (ep_name, &port) in &sp.ports {
            let env_key = format!(
                "PDD_SPAWN_{}_{}",
                sp.need_id.to_ascii_uppercase().replace('-', "_"),
                ep_name.to_ascii_uppercase().replace('-', "_")
            );
            script.push_str(&format!("export {env_key}=\"127.0.0.1:{port}\"\n"));
            // Wait up to 5s inside the sandbox for the program spawn to bind its private loopback port.
            script.push_str(&format!(
                "if command -v python3 >/dev/null 2>&1; then python3 -c 'import socket,time; d=time.time()+5\nwhile time.time()<d:\n try:\n  s=socket.create_connection((\"127.0.0.1\",{port}),0.2); s.close(); break\n except Exception: time.sleep(0.05)'; else sleep 0.3; fi\n"
            ));
        }
    }
    script.push_str("(\n");
    script.push_str(check_cmd);
    script.push_str("\n)\n");
    script.push_str("PDD_CHECK_RC=$?\n");
    script.push_str("exit \"$PDD_CHECK_RC\"\n");
    script
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn catalog_run_args_enforce_least_privilege_for_all_four_images() {
        let pg = lookup_catalog_image("postgres").unwrap();
        let pg_args = build_catalog_container_run_args(
            "r1",
            "postgres",
            "postgres",
            pg,
            &pg.primary_ref(),
            "pdd-int-r1",
        );
        assert!(pg_args.windows(2).any(|w| w == ["--cap-drop", "ALL"]));
        assert!(pg_args.windows(2).any(|w| w == ["--cap-add", "SETUID"]));
        assert!(pg_args.windows(2).any(|w| w == ["--network", "pdd-int-r1"]));
        assert!(!pg_args.iter().any(|a| a == "-p"));
        assert!(pg_args.iter().any(|a| a == "POSTGRES_USER=pdd_bootstrap"));

        let rd = lookup_catalog_image("redis").unwrap();
        let rd_args = build_catalog_container_run_args(
            "r1",
            "redis",
            "redis",
            rd,
            &rd.primary_ref(),
            "pdd-int-r1",
        );
        assert!(rd_args.windows(2).any(|w| w == ["--cap-drop", "ALL"]));
        assert!(rd_args.windows(2).any(|w| w == ["--user", "redis"]));
        assert!(rd_args.windows(2).any(|w| w == ["--network", "pdd-int-r1"]));
        assert!(!rd_args.iter().any(|a| a == "--cap-add"));
        assert!(!rd_args.iter().any(|a| a == "-p"));
        assert!(rd_args
            .windows(2)
            .any(|w| w == ["--rename-command", "REPLICAOF"]));

        let mp = lookup_catalog_image("mailpit").unwrap();
        let mp_args = build_catalog_container_run_args(
            "r1",
            "mailpit",
            "mailpit",
            mp,
            &mp.primary_ref(),
            "pdd-int-r1",
        );
        assert!(mp_args.windows(2).any(|w| w == ["--cap-drop", "ALL"]));
        assert!(mp_args.windows(2).any(|w| w == ["--network", "pdd-int-r1"]));
        assert!(!mp_args.iter().any(|a| a == "--cap-add"));
        assert!(!mp_args.iter().any(|a| a == "-p"));

        let ls = lookup_catalog_image("localstack").unwrap();
        let ls_args = build_catalog_container_run_args(
            "r1",
            "localstack",
            "localstack",
            ls,
            &ls.primary_ref(),
            "pdd-int-r1",
        );
        assert!(ls_args.windows(2).any(|w| w == ["--cap-drop", "ALL"]));
        assert!(!ls_args.iter().any(|a| a == "--cap-add"));
    }

    #[test]
    fn wraps_program_spawns_strictly_inside_sandbox_script() {
        let mut ports = BTreeMap::new();
        ports.insert("http".to_string(), 18080);
        let sp = SandboxedProgramSpawn {
            need_id: "relay".to_string(),
            rel_program: "scripts/relay.py".to_string(),
            args: vec!["--port".to_string(), "18080".to_string()],
            ports,
        };
        let wrapped = wrap_check_with_sandboxed_program_spawns(&[sp], "echo ok");
        assert!(wrapped.contains("'./scripts/relay.py' '--port' '18080'"));
        assert!(wrapped.contains("export PDD_SPAWN_RELAY_HTTP=\"127.0.0.1:18080\""));
        assert!(wrapped.contains("trap pdd_cleanup_spawns EXIT INT TERM"));
    }

    #[test]
    fn program_spawn_port_validation_blocks_host_daemons_and_occupied_ports() {
        for forbidden in [22u16, 80, 2375, 5432, 6379, 11434] {
            assert!(
                validate_safe_program_spawn_port("svc", "db", forbidden).is_err(),
                "port {forbidden} must be rejected"
            );
        }
        // An actively occupied host loopback port MUST be refused!
        let occupied = TcpListener::bind("127.0.0.1:0").unwrap();
        let occ_port = occupied.local_addr().unwrap().port();
        assert!(
            validate_safe_program_spawn_port("svc", "http", occ_port).is_err(),
            "occupied host port {occ_port} must be rejected"
        );
        drop(occupied);
        // Probe a fresh un-connected ephemeral port (avoiding TCP TIME_WAIT on `occ_port`).
        let fresh = TcpListener::bind("127.0.0.1:0").unwrap();
        let free_port = fresh.local_addr().unwrap().port();
        drop(fresh);
        assert!(
            validate_safe_program_spawn_port("svc", "http", free_port).is_ok(),
            "free ephemeral port {free_port} must be accepted"
        );
    }
}
