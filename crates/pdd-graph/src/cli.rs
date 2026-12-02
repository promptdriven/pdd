use crate::dag::{project_issue_graph, DependencySnapshot, ProjectedGraph};
use crate::github::deps::{read_dependency_snapshot, NativeDependencyPorts};
use crate::view::{render_issue_graph, RenderGraphInput, CLIENT_VIEW_JS};
use pdd_infra::fs_safe::write_atomic_private;
use pdd_infra::github::{github_origin_repository, is_valid_repo_name};
use pdd_infra::subprocess::{current_env_map, run_direct_command};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io::{BufRead, BufReader, ErrorKind, Write};
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};

fn safe_warning_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^(?:Observation unavailable: (?:issue|authority|comments|blockedBy|blocking|timeline|context|execution) |Impact discovery unavailable: )https://github\.com/[a-z0-9_.-]+/[a-z0-9_.-]+/issues/[1-9][0-9]*$")
            .expect("valid regex")
    })
}

fn default_cache_file(repository: &str, env: &BTreeMap<String, String>) -> PathBuf {
    let home = env
        .get("HOME")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("."));
    let mut path = home.join(".cache").join("pdd").join("graph");
    for seg in repository.split('/') {
        path = path.join(seg);
    }
    PathBuf::from(format!("{}.json", path.to_string_lossy()))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CachedGraphData {
    pub graph: ProjectedGraph,
    #[serde(default, rename = "lastSync")]
    pub last_sync: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GraphViewState {
    pub graph: Option<ProjectedGraph>,
    pub sync: String,
    #[serde(rename = "lastSync")]
    pub last_sync: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
}

pub struct ViewerOpenResult {
    pub opened: bool,
    pub url: String,
}

pub trait GraphCliPorts {
    fn resolve_repository(&self, cwd: &Path) -> Result<String, String>;
    fn read_cache(&self, repository: &str) -> Option<String>;
    fn write_cache(&self, repository: &str, json: &str) -> Result<(), String>;
    fn read_snapshot(&self, cwd: &Path, repository: &str) -> Result<DependencySnapshot, String>;
    fn schedule_refresh(&self, _cwd: &Path, _repository: &str) -> Result<(), String> {
        Ok(())
    }
    fn is_headless(&self) -> bool;
    fn open_viewer(
        &self,
        cwd: &Path,
        repository: &str,
        issue: &str,
        graph_json: &str,
    ) -> Result<ViewerOpenResult, String>;
}

pub struct NativeGraphCliPorts {
    env: BTreeMap<String, String>,
}

impl Default for NativeGraphCliPorts {
    fn default() -> Self {
        Self::new(current_env_map())
    }
}

impl NativeGraphCliPorts {
    pub fn new(env: BTreeMap<String, String>) -> Self {
        Self { env }
    }
}

impl GraphCliPorts for NativeGraphCliPorts {
    fn resolve_repository(&self, cwd: &Path) -> Result<String, String> {
        let res = run_direct_command(
            "git",
            &[
                "remote".to_string(),
                "get-url".to_string(),
                "origin".to_string(),
            ],
            cwd,
            &self.env,
            10_000,
        );
        if !res.ok() {
            return Err("invalid-repository".to_string());
        }
        github_origin_repository(res.stdout().trim())
            .ok_or_else(|| "invalid-repository".to_string())
    }

    fn read_cache(&self, repository: &str) -> Option<String> {
        let f = default_cache_file(repository, &self.env);
        fs::read_to_string(f).ok()
    }

    fn write_cache(&self, repository: &str, json: &str) -> Result<(), String> {
        let f = default_cache_file(repository, &self.env);
        write_atomic_private(&f, json.as_bytes(), 0o700, 0o600)
    }

    fn read_snapshot(&self, cwd: &Path, repository: &str) -> Result<DependencySnapshot, String> {
        let dep_ports = NativeDependencyPorts::new(cwd, self.env.clone());
        Ok(read_dependency_snapshot(cwd, Some(repository), &dep_ports)?.snapshot)
    }

    fn is_headless(&self) -> bool {
        #[cfg(target_os = "macos")]
        {
            false
        }
        #[cfg(not(target_os = "macos"))]
        {
            !self
                .env
                .get("DISPLAY")
                .is_some_and(|v| !v.trim().is_empty())
                && !self
                    .env
                    .get("WAYLAND_DISPLAY")
                    .is_some_and(|v| !v.trim().is_empty())
        }
    }

    fn open_viewer(
        &self,
        cwd: &Path,
        repository: &str,
        issue: &str,
        _graph_json: &str,
    ) -> Result<ViewerOpenResult, String> {
        let idle_ms = self
            .env
            .get("PDD_GRAPH_VIEWER_IDLE_MS")
            .and_then(|v| v.trim().parse::<u64>().ok())
            .map(|ms| ms.clamp(100, 3_600_000))
            .unwrap_or(30_000);
        let initial_ms = self
            .env
            .get("PDD_GRAPH_VIEWER_INITIAL_MS")
            .and_then(|v| v.trim().parse::<u64>().ok())
            .map(|ms| ms.clamp(100, 3_600_000))
            .unwrap_or(30_000);
        let max_requests = self
            .env
            .get("PDD_GRAPH_VIEWER_MAX_REQUESTS")
            .and_then(|v| v.trim().parse::<usize>().ok())
            .filter(|&n| n > 0);
        let opts = ViewerServerOptions {
            idle_timeout: Duration::from_millis(idle_ms),
            initial_timeout: Duration::from_millis(initial_ms),
            max_requests,
            stop_signal: None,
        };
        let (url, handle, _stop) = start_loopback_viewer_server_with_options(
            cwd.to_path_buf(),
            repository.to_string(),
            issue.to_string(),
            self.env.clone(),
            opts,
        )?;
        let _ = std::io::stderr().write_all(format!("Serving graph viewer at {url}\n").as_bytes());
        let no_launch = self
            .env
            .get("PDD_GRAPH_VIEWER_NO_LAUNCH")
            .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
        let opened = if no_launch {
            false
        } else {
            #[cfg(target_os = "macos")]
            let mut cmd = {
                let mut c = Command::new("open");
                c.arg(&url);
                c
            };
            #[cfg(target_os = "windows")]
            let mut cmd = {
                let mut c = Command::new("rundll32");
                c.args(["url.dll,FileProtocolHandler", &url]);
                c
            };
            #[cfg(all(not(target_os = "macos"), not(target_os = "windows")))]
            let mut cmd = {
                let mut c = Command::new("xdg-open");
                c.arg(&url);
                c
            };
            cmd.stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .spawn()
                .is_ok()
        };
        // Keep the loopback HTTP server alive so the launched browser can fetch `/`, `/view.mjs`,
        // `/data`, and `/refresh` instead of immediately tearing down the socket on process exit.
        let _ = handle.join();
        Ok(ViewerOpenResult { opened, url })
    }
}

fn resolve_graph_repo(
    cwd: &Path,
    repository_opt: Option<&str>,
    ports: &dyn GraphCliPorts,
) -> Result<String, String> {
    let candidate = match repository_opt {
        Some(r) if !r.is_empty() => r.to_string(),
        _ => ports
            .resolve_repository(cwd)
            .map_err(|_| "invalid-repository".to_string())?,
    };
    if !is_valid_repo_name(&candidate) {
        return Err("invalid-repository".to_string());
    }
    Ok(candidate.to_ascii_lowercase())
}

fn read_saved_graph(repository: &str, ports: &dyn GraphCliPorts) -> Option<CachedGraphData> {
    let raw = ports.read_cache(repository)?;
    let data: CachedGraphData = serde_json::from_str(&raw).ok()?;
    (data.graph.repository.to_ascii_lowercase() == repository).then_some(data)
}

pub fn read_issue_graph(
    cwd: &Path,
    repository_opt: Option<&str>,
    ports: &dyn GraphCliPorts,
) -> Result<GraphViewState, String> {
    let repository = resolve_graph_repo(cwd, repository_opt, ports)?;
    let data = read_saved_graph(&repository, ports);
    let _ = ports.schedule_refresh(cwd, &repository);
    Ok(match data {
        Some(d) => GraphViewState {
            graph: Some(d.graph),
            sync: "refreshing".to_string(),
            last_sync: d.last_sync,
            warnings: Vec::new(),
        },
        None => GraphViewState {
            graph: None,
            sync: "empty".to_string(),
            last_sync: String::new(),
            warnings: Vec::new(),
        },
    })
}

pub fn refresh_issue_graph(
    cwd: &Path,
    repository_opt: Option<&str>,
    ports: &dyn GraphCliPorts,
) -> Result<GraphViewState, String> {
    let repository = resolve_graph_repo(cwd, repository_opt, ports)?;
    let old = read_saved_graph(&repository, ports);
    let snap = match ports.read_snapshot(cwd, &repository) {
        Ok(s) if s.repository.to_ascii_lowercase() == repository => s,
        _ => {
            return Ok(GraphViewState {
                graph: old.as_ref().map(|o| o.graph.clone()),
                sync: if old.is_some() { "offline" } else { "empty" }.to_string(),
                last_sync: old.map(|o| o.last_sync).unwrap_or_default(),
                warnings: Vec::new(),
            });
        }
    };
    if !snap.complete {
        let mut warnings = Vec::new();
        let mut seen = HashSet::new();
        let projected = project_issue_graph(&snap).ok();
        if let Some(ref proj) = projected {
            let re = safe_warning_re();
            for node in &proj.nodes {
                for r in &node.reasons {
                    if (re.is_match(r)
                        || r == "Open issue index unavailable"
                        || r == "Observation coverage unavailable")
                        && seen.insert(r.clone())
                    {
                        warnings.push(r.clone());
                    }
                }
            }
        }
        let has_graph = old.is_some() || projected.is_some();
        return Ok(GraphViewState {
            graph: old.as_ref().map(|o| o.graph.clone()).or(projected),
            sync: if has_graph { "offline" } else { "empty" }.to_string(),
            last_sync: old.map(|o| o.last_sync).unwrap_or_default(),
            warnings,
        });
    }
    let Ok(graph) = project_issue_graph(&snap) else {
        return Ok(GraphViewState {
            graph: old.as_ref().map(|o| o.graph.clone()),
            sync: if old.is_some() { "offline" } else { "empty" }.to_string(),
            last_sync: old.map(|o| o.last_sync).unwrap_or_default(),
            warnings: Vec::new(),
        });
    };
    let last_sync = snap.captured_at.clone();
    let cached = CachedGraphData {
        graph: graph.clone(),
        last_sync: last_sync.clone(),
    };
    if let Ok(encoded) = serde_json::to_string(&cached) {
        let _ = ports.write_cache(&repository, &encoded);
    }
    Ok(GraphViewState {
        graph: Some(graph),
        sync: "current".to_string(),
        last_sync,
        warnings: Vec::new(),
    })
}

fn format_summary(repository: &str, issue: Option<&str>, view: &GraphViewState) -> String {
    let Some(ref g) = view.graph else {
        let warn_str: String = view
            .warnings
            .iter()
            .map(|w| format!("Warning: {w}\n"))
            .collect();
        return format!("Repository: {repository}\nNo saved graph. Refresh requested.\n{warn_str}");
    };
    let current_n = g
        .nodes
        .iter()
        .filter(|n| n.review_state == "current")
        .count();
    let waiting_n = g
        .nodes
        .iter()
        .filter(|n| n.dependency_state == "waiting")
        .count();
    let running_n = g
        .nodes
        .iter()
        .filter(|n| n.execution_state == "running")
        .count();
    let mut lines = vec![
        format!("Repository: {repository}"),
        format!(
            "Captured: {}; last successful sync: {}; {}",
            g.captured_at, view.last_sync, view.sync
        ),
        format!(
            "Review: {current_n} current; dependencies: {waiting_n} waiting; execution: {running_n} running."
        ),
    ];
    for w in &view.warnings {
        lines.push(format!("Warning: {w}"));
    }

    let mut chain: HashSet<String> = HashSet::new();
    if let Some(iss) = issue.filter(|s| !s.is_empty()) {
        chain.insert(format!("https://github.com/{repository}/issues/{iss}"));
        let mut changed = true;
        while changed {
            changed = false;
            for e in &g.edges {
                if chain.contains(&e.dependent) && chain.insert(e.blocker.clone()) {
                    changed = true;
                }
            }
        }
    }
    let selected: Vec<_> = if issue.is_some_and(|s| !s.is_empty()) {
        g.nodes.iter().filter(|n| chain.contains(&n.key)).collect()
    } else {
        g.nodes.iter().collect()
    };

    for n in &selected {
        let elig = if n.eligible {
            " (no recorded open blocker)"
        } else {
            ""
        };
        lines.push(format!(
            "{} {}: {}; {}; {}{elig}",
            n.key, n.title, n.dependency_state, n.review_state, n.execution_state
        ));
        for r in &n.reasons {
            lines.push(format!("  {r}"));
        }
        for b in &n.blockers {
            lines.push(format!("  Blocker: {b}"));
        }
        for e in g.edges.iter().filter(|e| e.dependent == n.key) {
            lines.push(format!(
                "  {}: {} {}",
                e.blocker,
                e.reason,
                e.evidence.join(" ")
            ));
        }
        for f in &n.facts {
            lines.push(format!("  {}: {} {}", f.kind, f.text, f.source));
        }
    }
    if issue.is_some_and(|s| !s.is_empty()) && selected.is_empty() {
        lines.push("Selected issue is absent or unknown.".to_string());
    }
    format!("{}\n", lines.join("\n"))
}

pub struct RunGraphInput<'a> {
    pub cwd: &'a Path,
    pub repository: Option<&'a str>,
    pub issue: Option<&'a str>,
    pub open: bool,
}

#[derive(Debug, Clone)]
pub struct RunGraphResult {
    pub exit_code: i32,
    pub message: String,
    pub handoff: String,
    pub opened: bool,
    pub view: GraphViewState,
}

pub fn run_issue_graph(input: &RunGraphInput<'_>, ports: &dyn GraphCliPorts) -> RunGraphResult {
    let empty = GraphViewState {
        graph: None,
        sync: "empty".to_string(),
        last_sync: String::new(),
        warnings: Vec::new(),
    };
    let step = (|| -> Result<RunGraphResult, String> {
        let repository = resolve_graph_repo(input.cwd, input.repository, ports)?;
        if let Some(iss) = input.issue.filter(|s| !s.is_empty()) {
            if iss.starts_with('0') || !iss.chars().all(|c| c.is_ascii_digit()) {
                return Err("Issue must be a positive number.".to_string());
            }
        }
        let cached = read_saved_graph(&repository, ports);
        let view = if !input.open && cached.is_none() {
            refresh_issue_graph(input.cwd, Some(&repository), ports)?
        } else {
            read_issue_graph(input.cwd, Some(&repository), ports)?
        };
        let mut message = format_summary(&repository, input.issue, &view);
        let mut handoff = String::new();
        let mut opened = false;
        if input.open {
            if ports.is_headless() {
                let iss_flag = input
                    .issue
                    .filter(|s| !s.is_empty())
                    .map(|i| format!(" --issue {i}"))
                    .unwrap_or_default();
                handoff = format!("pdd graph --open --repo {repository}{iss_flag}");
                message.push_str(&format!(
                    "On your laptop, run: {handoff}\nThe laptop reads GitHub; unpublished VM facts may be missing.\n"
                ));
            } else {
                let graph_json =
                    serde_json::to_string(&view.graph).unwrap_or_else(|_| "null".to_string());
                let res = ports.open_viewer(
                    input.cwd,
                    &repository,
                    input.issue.unwrap_or(""),
                    &graph_json,
                )?;
                opened = res.opened;
                if opened {
                    message.push_str(&format!("Viewer launcher invoked: {}\n", res.url));
                } else {
                    message.push_str(&format!("Viewer prepared but not opened: {}\n", res.url));
                }
            }
        }
        Ok(RunGraphResult {
            exit_code: 0,
            message,
            handoff,
            opened,
            view,
        })
    })();

    match step {
        Ok(r) => r,
        Err(err) => RunGraphResult {
            exit_code: 1,
            message: format!(
                "Graph unavailable: {err}. Name a repository with --repo OWNER/REPO or open a chat in one.\n"
            ),
            handoff: String::new(),
            opened: false,
            view: empty,
        },
    }
}

#[derive(Debug, Clone)]
pub struct ViewerServerOptions {
    pub idle_timeout: Duration,
    pub initial_timeout: Duration,
    pub max_requests: Option<usize>,
    pub stop_signal: Option<Arc<AtomicBool>>,
}

impl Default for ViewerServerOptions {
    fn default() -> Self {
        Self {
            idle_timeout: Duration::from_secs(30),
            initial_timeout: Duration::from_secs(30),
            max_requests: None,
            stop_signal: None,
        }
    }
}

pub fn start_loopback_viewer_server(
    cwd: PathBuf,
    repository: String,
    issue: String,
    env: BTreeMap<String, String>,
) -> Result<(String, std::thread::JoinHandle<()>), String> {
    let opts = ViewerServerOptions {
        idle_timeout: Duration::from_secs(300),
        initial_timeout: Duration::from_secs(300),
        max_requests: None,
        stop_signal: None,
    };
    let (url, handle, _stop) =
        start_loopback_viewer_server_with_options(cwd, repository, issue, env, opts)?;
    Ok((url, handle))
}

pub fn start_loopback_viewer_server_with_options(
    cwd: PathBuf,
    repository: String,
    issue: String,
    env: BTreeMap<String, String>,
    options: ViewerServerOptions,
) -> Result<(String, std::thread::JoinHandle<()>, Arc<AtomicBool>), String> {
    let listener = TcpListener::bind("127.0.0.1:0").map_err(|e| e.to_string())?;
    listener.set_nonblocking(true).map_err(|e| e.to_string())?;
    let port = listener.local_addr().map_err(|e| e.to_string())?.port();
    let expected_host = format!("127.0.0.1:{port}");
    let url = format!("http://{expected_host}/");

    let ports = NativeGraphCliPorts::new(env.clone());
    let initial = read_issue_graph(&cwd, Some(&repository), &ports).unwrap_or(GraphViewState {
        graph: None,
        sync: "empty".to_string(),
        last_sync: String::new(),
        warnings: Vec::new(),
    });
    let state = Arc::new(Mutex::new(initial));
    let stop_flag = options
        .stop_signal
        .unwrap_or_else(|| Arc::new(AtomicBool::new(false)));
    let thread_stop = Arc::clone(&stop_flag);

    let bg_state = Arc::clone(&state);
    let bg_cwd = cwd.clone();
    let bg_repo = repository.clone();
    let bg_env = env.clone();
    std::thread::spawn(move || {
        let p = NativeGraphCliPorts::new(bg_env);
        if let Ok(fresh) = refresh_issue_graph(&bg_cwd, Some(&bg_repo), &p) {
            if let Ok(mut guard) = bg_state.lock() {
                *guard = fresh;
            }
        }
    });

    let handle = std::thread::spawn(move || {
        let started = Instant::now();
        let mut last_activity = Instant::now();
        let mut served_any = false;
        let mut served_count = 0usize;
        loop {
            if thread_stop.load(Ordering::Relaxed) {
                break;
            }
            if options.max_requests.is_some_and(|max| served_count >= max) {
                break;
            }
            if !served_any && started.elapsed() >= options.initial_timeout {
                break;
            }
            if served_any && last_activity.elapsed() >= options.idle_timeout {
                break;
            }
            let stream = match listener.accept() {
                Ok((s, _)) => s,
                Err(e) if e.kind() == ErrorKind::WouldBlock => {
                    std::thread::sleep(Duration::from_millis(20));
                    continue;
                }
                Err(_) => break,
            };
            let _ = stream.set_nonblocking(false);
            let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
            let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
            let mut reader = BufReader::new(stream.try_clone().unwrap_or(stream));
            let mut request_line = String::new();
            if reader.read_line(&mut request_line).is_err() {
                continue;
            }
            served_any = true;
            served_count += 1;
            last_activity = Instant::now();
            let parts: Vec<&str> = request_line.split_whitespace().collect();
            let method = parts.first().copied().unwrap_or("");
            let path = parts.get(1).copied().unwrap_or("");
            let mut host = String::new();
            let mut origin = String::new();
            loop {
                let mut hline = String::new();
                if reader.read_line(&mut hline).unwrap_or(0) == 0
                    || hline == "\r\n"
                    || hline == "\n"
                {
                    break;
                }
                if let Some((k, v)) = hline.split_once(':') {
                    if k.eq_ignore_ascii_case("host") {
                        host = v.trim().to_string();
                    } else if k.eq_ignore_ascii_case("origin") {
                        origin = v.trim().to_string();
                    }
                }
            }
            let mut writer = reader.into_inner();
            let expected_origin = format!("http://{expected_host}");
            if host != expected_host
                || (!origin.is_empty() && origin != expected_origin)
                || method != "GET"
            {
                let _ = writer.write_all(
                    b"HTTP/1.1 403 Forbidden\r\nX-Content-Type-Options: nosniff\r\nCache-Control: no-store\r\nContent-Length: 0\r\n\r\n",
                );
                continue;
            }
            if path == "/data" || path == "/refresh" {
                if path == "/refresh" {
                    let p = NativeGraphCliPorts::new(env.clone());
                    if let Ok(fresh) = refresh_issue_graph(&cwd, Some(&repository), &p) {
                        if let Ok(mut guard) = state.lock() {
                            *guard = fresh;
                        }
                    }
                }
                let body = state
                    .lock()
                    .ok()
                    .and_then(|g| serde_json::to_string(&*g).ok())
                    .unwrap_or_else(|| "{}".to_string());
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nX-Content-Type-Options: nosniff\r\nCache-Control: no-store\r\nContent-Length: {}\r\n\r\n{body}",
                    body.len()
                );
                let _ = writer.write_all(resp.as_bytes());
                continue;
            }
            if path == "/view.mjs" {
                let resp = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: text/javascript\r\nX-Content-Type-Options: nosniff\r\nCache-Control: no-store\r\nContent-Length: {}\r\n\r\n{CLIENT_VIEW_JS}",
                    CLIENT_VIEW_JS.len()
                );
                let _ = writer.write_all(resp.as_bytes());
                continue;
            }
            if path != "/" {
                let _ = writer.write_all(
                    b"HTTP/1.1 404 Not Found\r\nX-Content-Type-Options: nosniff\r\nCache-Control: no-store\r\nContent-Length: 0\r\n\r\n",
                );
                continue;
            }
            let view = state
                .lock()
                .ok()
                .map(|g| g.clone())
                .unwrap_or(GraphViewState {
                    graph: None,
                    sync: "empty".to_string(),
                    last_sync: String::new(),
                    warnings: Vec::new(),
                });
            let selected = if issue.is_empty() {
                String::new()
            } else {
                format!("https://github.com/{repository}/issues/{issue}")
            };
            let rendered = render_issue_graph(&RenderGraphInput {
                graph: view.graph.as_ref(),
                repository: &repository,
                query: "",
                filter: "all",
                selected: &selected,
                sync: &view.sync,
                last_sync: &view.last_sync,
                warnings: &view.warnings,
            });
            let state_json = serde_json::json!({
                "graph": view.graph,
                "sync": view.sync,
                "lastSync": view.last_sync,
                "warnings": view.warnings,
                "repository": repository,
                "selected": selected,
            })
            .to_string()
            .replace('<', "\\u003c");
            let page = format!(
                r#"<!doctype html><html><head><meta charset="utf-8"><title>PDD dependency graph</title></head><body>{}<script type="application/json" id="graph-state">{state_json}</script><script type="module" src="/view.mjs"></script></body></html>"#,
                rendered.html
            );
            let resp = format!(
                "HTTP/1.1 200 OK\r\nContent-Type: text/html; charset=utf-8\r\nX-Content-Type-Options: nosniff\r\nCache-Control: no-store\r\nContent-Length: {}\r\n\r\n{page}",
                page.len()
            );
            let _ = writer.write_all(resp.as_bytes());
        }
    });

    Ok((url, handle, stop_flag))
}
