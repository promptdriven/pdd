// Prompt: prompts/cli/agent-timing-sync.prompt.md

//! After a hosted `pdd test`, sends the repo's new agent turns (numbers only) to PDD Cloud.
//! Reading the logs happens in the background while the test runs; after the test, the upload
//! may hold the exit for at most 1.5 seconds.

use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::mpsc::{self, Receiver, Sender};
use std::time::{Duration, Instant};

use serde_json::{json, Value};
use url::Url;

use crate::agent_timing::{now_ms, scan_agent_turns, AgentTurn, ScanInput, MAX_TURNS};

pub const DEFAULT_ACCOUNTS_URL: &str = "https://accounts.promptdriven.ai";
/// The runner creates this file when it really submitted a hosted check.
pub const HOSTED_CHECK_MARKER_ENV: &str = "PDD_HOSTED_CHECK_MARKER";
/// After the test ends, waiting for the log scan plus the upload never takes longer than this.
pub const EXIT_WAIT: Duration = Duration::from_millis(1500);
/// The background log scan may use this long while the test runs.
const SCAN_BUDGET: Duration = Duration::from_secs(10);
const STATE_FILE: &str = "agent-timing-state.json";
/// A lock file older than this is left over from a run that stopped; it is taken over.
const STALE_LOCK: Duration = Duration::from_secs(30);
const MAX_REMEMBERED_KEYS: usize = 20_000;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SyncOutcome {
    /// Nothing was sent, with the reason.
    Skipped(&'static str),
    /// The scan found no new turns.
    NothingNew,
    /// This many turns were accepted by PDD Cloud.
    Uploaded(usize),
    /// The upload did not succeed in time; the turns stay unsent for next time.
    Failed,
}

/// `PDD_TELEMETRY=0` (or `false`, `off`, `no`) turns the sync off.
pub fn telemetry_disabled(env: &BTreeMap<String, String>) -> bool {
    env.get("PDD_TELEMETRY")
        .map(|v| {
            matches!(
                v.trim().to_ascii_lowercase().as_str(),
                "0" | "false" | "off" | "no"
            )
        })
        .unwrap_or(false)
}

/// The upload address: `https://` only, or plain `http://` to a loopback host
/// (`127.0.0.1`, `localhost`, `[::1]`), with no user name, password, query or fragment.
/// `None` means the setting is not safe, and nothing is sent (the GitHub token never goes
/// over plain HTTP to another host).
pub fn accounts_endpoint(env: &BTreeMap<String, String>) -> Option<String> {
    let raw = env
        .get("PDD_ACCOUNTS_URL")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
        .or_else(|| {
            env.get("PDD_BYOK_API_URL")
                .map(|s| s.trim())
                .filter(|s| !s.is_empty())
        })
        .unwrap_or(DEFAULT_ACCOUNTS_URL)
        .trim_end_matches('/');
    let parsed = Url::parse(raw).ok()?;
    if !parsed.username().is_empty()
        || parsed.password().is_some()
        || parsed.query().is_some()
        || parsed.fragment().is_some()
    {
        return None;
    }
    let host = parsed.host_str().unwrap_or("").to_ascii_lowercase();
    let loopback = matches!(host.as_str(), "127.0.0.1" | "localhost" | "[::1]" | "::1");
    let ok = parsed.scheme() == "https" || (parsed.scheme() == "http" && loopback);
    (ok && !host.is_empty()).then(|| raw.to_string())
}

/// The nearest folder at or above `start` that holds `.git`.
pub fn find_repo_root(start: &Path) -> Option<PathBuf> {
    let mut dir = fs::canonicalize(start).unwrap_or_else(|_| start.to_path_buf());
    loop {
        if dir.join(".git").exists() {
            return Some(dir);
        }
        if !dir.pop() {
            return None;
        }
    }
}

fn git_config_path(repo_root: &Path) -> Option<PathBuf> {
    let dot_git = repo_root.join(".git");
    if dot_git.is_dir() {
        return Some(dot_git.join("config"));
    }
    // A worktree: `.git` is a file that points at `<common>/worktrees/<name>`.
    let text = fs::read_to_string(&dot_git).ok()?;
    let gitdir = text.lines().find_map(|l| l.strip_prefix("gitdir:"))?.trim();
    let gitdir = if Path::new(gitdir).is_absolute() {
        PathBuf::from(gitdir)
    } else {
        repo_root.join(gitdir)
    };
    let common = fs::read_to_string(gitdir.join("commondir"))
        .ok()
        .map(|c| {
            let c = c.trim();
            if Path::new(c).is_absolute() {
                PathBuf::from(c)
            } else {
                gitdir.join(c)
            }
        })
        .unwrap_or(gitdir);
    Some(common.join("config"))
}

fn valid_slug_part(part: &str) -> bool {
    !part.is_empty()
        && part != "."
        && part != ".."
        && part.len() <= 100
        && part
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.'))
}

/// `owner/name` from a GitHub remote (`https://github.com/o/r`, `git@github.com:o/r`,
/// `ssh://git@github.com/o/r`), with any user name, password, query or fragment dropped.
/// Any other remote gives `None`.
pub fn slug_from_remote(url: &str) -> Option<String> {
    let u = url.trim();
    let path = if let Some(rest) = u.strip_prefix("git@github.com:") {
        rest.to_string()
    } else {
        let parsed = Url::parse(u).ok()?;
        let host = parsed.host_str()?.to_ascii_lowercase();
        if host != "github.com" || !matches!(parsed.scheme(), "https" | "ssh" | "git+ssh") {
            return None;
        }
        parsed.path().to_string()
    };
    let path = path.split(['?', '#']).next()?.trim_matches('/');
    let path = path.strip_suffix(".git").unwrap_or(path);
    let mut parts = path.split('/');
    let (owner, name) = (parts.next()?, parts.next()?);
    if parts.next().is_some() || !valid_slug_part(owner) || !valid_slug_part(name) {
        return None;
    }
    Some(format!("{owner}/{name}"))
}

/// The repository name the website groups by: the `owner/name` of the `origin` GitHub remote.
/// `None` when there is no GitHub `origin`; then nothing is sent.
pub fn repo_slug(repo_root: &Path) -> Option<String> {
    let cfg = fs::read_to_string(git_config_path(repo_root)?).ok()?;
    let mut in_origin = false;
    for line in cfg.lines() {
        let l = line.trim();
        if l.starts_with('[') {
            in_origin = l == "[remote \"origin\"]";
        } else if in_origin {
            if let Some(url) = l
                .strip_prefix("url")
                .map(str::trim)
                .and_then(|r| r.strip_prefix('='))
            {
                return slug_from_remote(url);
            }
        }
    }
    None
}

fn state_path(home: &Path) -> PathBuf {
    home.join(".pdd").join(STATE_FILE)
}

fn load_sent(path: &Path) -> Vec<String> {
    fs::read_to_string(path)
        .ok()
        .and_then(|t| serde_json::from_str::<Value>(&t).ok())
        .and_then(|v| v.get("sent").cloned())
        .and_then(|v| serde_json::from_value::<Vec<String>>(v).ok())
        .unwrap_or_default()
}

fn save_sent(path: &Path, keys: &[String]) {
    let start = keys.len().saturating_sub(MAX_REMEMBERED_KEYS);
    let body = json!({ "sent": &keys[start..] }).to_string();
    if let Some(dir) = path.parent() {
        let _ = fs::create_dir_all(dir);
    }
    let tmp = path.with_extension("json.tmp");
    if fs::write(&tmp, body).is_ok() {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&tmp, fs::Permissions::from_mode(0o600));
        }
        let _ = fs::rename(&tmp, path);
    }
}

/// The turns not sent before, oldest first, at most 500.
pub fn unsent_turns(turns: Vec<AgentTurn>, sent: &[String]) -> Vec<AgentTurn> {
    let sent: HashSet<&str> = sent.iter().map(String::as_str).collect();
    let mut fresh: Vec<AgentTurn> = turns
        .into_iter()
        .filter(|t| !sent.contains(t.key().as_str()))
        .collect();
    fresh.sort_by_key(|t| t.started_at_ms);
    fresh.truncate(MAX_TURNS);
    fresh
}

/// Everything ready for one upload.
pub struct Prepared {
    token: String,
    endpoint: String,
    turns: Vec<AgentTurn>,
    state: PathBuf,
    client: Option<reqwest::blocking::Client>,
}

/// Checks every rule, reads the token and the logs, and picks the unsent turns.
pub fn prepare(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    read_token: &dyn Fn() -> Option<String>,
    home: &Path,
) -> Result<Prepared, SyncOutcome> {
    if !crate::telemetry::is_telemetry_enabled(env, home) {
        return Err(SyncOutcome::Skipped("telemetry_off"));
    }
    let endpoint = accounts_endpoint(env).ok_or(SyncOutcome::Skipped("unsafe_endpoint"))?;
    let root = find_repo_root(cwd).ok_or(SyncOutcome::Skipped("no_repo"))?;
    let slug = repo_slug(&root).ok_or(SyncOutcome::Skipped("no_github_remote"))?;
    // The token is read only when this repository has something it could send.
    let token = read_token()
        .map(|t| t.trim().to_string())
        .filter(|t| !t.is_empty())
        .ok_or(SyncOutcome::Skipped("no_token"))?;
    let turns = scan_agent_turns(&ScanInput {
        repo_root: &root,
        repo_slug: &slug,
        home,
        env,
        now_ms: now_ms(),
        budget: SCAN_BUDGET,
    });
    let state = state_path(home);
    let sent = load_sent(&state);
    let turns = unsent_turns(turns, &sent);
    if turns.is_empty() {
        return Err(SyncOutcome::NothingNew);
    }
    Ok(Prepared {
        token,
        endpoint,
        turns,
        state,
        client: upload_client(),
    })
}

/// The HTTP client for the upload. It never follows a redirect, so the GitHub token cannot be
/// sent on to another address.
fn upload_client() -> Option<reqwest::blocking::Client> {
    reqwest::blocking::Client::builder()
        .redirect(reqwest::redirect::Policy::none())
        .timeout(EXIT_WAIT)
        .build()
        .ok()
}

/// Only one upload at a time may read and write the list of sent turns.
struct StateLock(PathBuf);

impl StateLock {
    fn try_take(state: &Path) -> Option<StateLock> {
        let path = state.with_extension("lock");
        if let Some(dir) = path.parent() {
            let _ = fs::create_dir_all(dir);
        }
        for _ in 0..2 {
            match fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path)
            {
                Ok(_) => return Some(StateLock(path)),
                Err(_) => {
                    let stale = fs::metadata(&path)
                        .and_then(|m| m.modified())
                        .ok()
                        .and_then(|t| t.elapsed().ok())
                        .is_some_and(|age| age > STALE_LOCK);
                    if !stale {
                        return None;
                    }
                    let _ = fs::remove_file(&path);
                }
            }
        }
        None
    }
}

impl Drop for StateLock {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// Saves the sent list only while there is time left before `deadline`.
fn save_sent_before(path: &Path, keys: &[String], deadline: Instant) -> bool {
    if Instant::now() >= deadline {
        return false;
    }
    save_sent(path, keys);
    true
}

/// Sends the prepared turns in one request that must finish before `deadline`. It holds the
/// state lock while it reads the sent list, sends and saves; a busy lock means another upload
/// is running, so this one sends nothing.
pub fn upload(p: Prepared, deadline: Instant) -> SyncOutcome {
    let Some(_lock) = StateLock::try_take(&p.state) else {
        return SyncOutcome::Skipped("busy");
    };
    let sent = load_sent(&p.state);
    let turns = unsent_turns(p.turns, &sent);
    if turns.is_empty() {
        return SyncOutcome::NothingNew;
    }
    let timeout = deadline.saturating_duration_since(Instant::now());
    if timeout < Duration::from_millis(50) {
        return SyncOutcome::Failed;
    }
    let Some(client) = p.client else {
        return SyncOutcome::Failed;
    };
    let body = json!({ "turns": turns.iter().map(AgentTurn::to_json).collect::<Vec<_>>() });
    let response = client
        .post(format!("{}/v2/runtime/agent-turns", p.endpoint))
        .bearer_auth(&p.token)
        .json(&body)
        .timeout(timeout)
        .send();
    let Ok(resp) = response else {
        return SyncOutcome::Failed;
    };
    if !resp.status().is_success() {
        return SyncOutcome::Failed;
    }
    if let Ok(parsed) = resp.json::<Value>() {
        if parsed.get("opted_out").and_then(Value::as_bool) == Some(true) {
            return SyncOutcome::Skipped("opted_out");
        }
    }
    let mut keys = sent;
    keys.extend(turns.iter().map(AgentTurn::key));
    // PDD Cloud saves turns by id, so a turn sent twice is stored once.
    save_sent_before(&p.state, &keys, deadline);
    SyncOutcome::Uploaded(turns.len())
}

/// Reads and sends in one go (used by tests and tools; `pdd test` uses [`start`]).
pub fn sync_agent_turns(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    token: Option<&str>,
    home: &Path,
) -> SyncOutcome {
    let token = token.map(str::to_string);
    match prepare(cwd, env, &|| token.clone(), home) {
        Ok(p) => upload(p, Instant::now() + EXIT_WAIT),
        Err(outcome) => outcome,
    }
}

/// A sync started together with a hosted `pdd test`.
pub struct Pending {
    marker: PathBuf,
    go: Sender<Instant>,
    rx: Receiver<SyncOutcome>,
}

/// Starts reading the token and the logs in the background, and returns the marker file the
/// runner creates when it really submits a hosted check. `None` when telemetry is off.
pub fn start(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    home: &Path,
    read_token: fn(&BTreeMap<String, String>) -> Option<String>,
) -> Option<Pending> {
    if !crate::telemetry::is_telemetry_enabled(env, home) || accounts_endpoint(env).is_none() {
        return None;
    }
    let marker = std::env::temp_dir().join(format!(
        "pdd-hosted-check-{}.flag",
        uuid::Uuid::new_v4().simple()
    ));
    let (tx, rx) = mpsc::channel();
    let (go, go_rx) = mpsc::channel::<Instant>();
    let (cwd, env, home) = (cwd.to_path_buf(), env.clone(), home.to_path_buf());
    // Everything that touches the network or the home folder runs here; `finish` only waits.
    std::thread::spawn(move || {
        let prepared = prepare(&cwd, &env, &|| read_token(&env), &home);
        let Ok(deadline) = go_rx.recv() else { return };
        let outcome = match prepared {
            Ok(p) => upload(p, deadline),
            Err(outcome) => outcome,
        };
        let _ = tx.send(outcome);
    });
    Some(Pending { marker, go, rx })
}

impl Pending {
    /// The env var to give the runner so it can mark a real hosted check submit.
    pub fn marker_env(&self) -> (String, String) {
        (
            HOSTED_CHECK_MARKER_ENV.to_string(),
            self.marker.to_string_lossy().into_owned(),
        )
    }

    /// After the test: uploads only when a hosted check was submitted, and returns within `wait`.
    pub fn finish(self, wait: Duration) -> SyncOutcome {
        let started = Instant::now();
        let submitted = self.marker.is_file();
        let _ = fs::remove_file(&self.marker);
        if !submitted {
            return SyncOutcome::Skipped("not_hosted");
        }
        let deadline = started + wait;
        if self.go.send(deadline).is_err() {
            return SyncOutcome::Failed;
        }
        self.rx
            .recv_timeout(wait.saturating_sub(started.elapsed()))
            .unwrap_or(SyncOutcome::Skipped("not_ready"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::agent_timing::{Agent, Phase};

    fn env_of(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    }

    #[test]
    fn telemetry_can_be_turned_off() {
        for v in ["0", "false", "OFF", "no"] {
            let env = env_of(&[("PDD_TELEMETRY", v)]);
            assert!(telemetry_disabled(&env));
            let home = tempfile::tempdir().unwrap();
            assert_eq!(
                sync_agent_turns(home.path(), &env, Some("tok"), home.path()),
                SyncOutcome::Skipped("telemetry_off")
            );
            assert!(start(home.path(), &env, home.path(), |_| None).is_none());
        }
        assert!(!telemetry_disabled(&env_of(&[("PDD_TELEMETRY", "1")])));
    }

    #[test]
    fn upload_address_must_be_https_or_loopback() {
        assert_eq!(
            accounts_endpoint(&BTreeMap::new()).as_deref(),
            Some(DEFAULT_ACCOUNTS_URL)
        );
        let ok = |v: &str| accounts_endpoint(&env_of(&[("PDD_ACCOUNTS_URL", v)]));
        assert_eq!(
            ok("https://accounts.example.com/").as_deref(),
            Some("https://accounts.example.com")
        );
        assert!(ok("http://127.0.0.1:18080").is_some());
        assert!(ok("http://localhost:18080").is_some());
        assert!(ok("http://accounts.example.com").is_none());
        assert!(ok("https://user:pw@accounts.example.com").is_none());
        assert!(ok("https://accounts.example.com/?x=1").is_none());
        assert!(ok("ftp://accounts.example.com").is_none());
        let byok = accounts_endpoint(&env_of(&[("PDD_BYOK_API_URL", "http://10.0.0.5:8080")]));
        assert!(byok.is_none());
        let home = tempfile::tempdir().unwrap();
        assert_eq!(
            sync_agent_turns(
                home.path(),
                &env_of(&[("PDD_ACCOUNTS_URL", "http://evil.example")]),
                Some("tok"),
                home.path()
            ),
            SyncOutcome::Skipped("unsafe_endpoint")
        );
    }

    #[test]
    fn no_token_or_repo_sends_nothing() {
        let home = tempfile::tempdir().unwrap();
        let env = BTreeMap::new();
        assert_eq!(
            sync_agent_turns(home.path(), &env, Some("tok"), home.path()),
            SyncOutcome::Skipped("no_repo")
        );
        let repo = github_repo(home.path());
        assert_eq!(
            sync_agent_turns(&repo, &env, None, home.path()),
            SyncOutcome::Skipped("no_token")
        );
    }

    fn github_repo(dir: &Path) -> PathBuf {
        let repo = dir.join("r");
        fs::create_dir_all(repo.join(".git")).unwrap();
        fs::write(
            repo.join(".git").join("config"),
            "[remote \"origin\"]\n\turl = git@github.com:o/r.git\n",
        )
        .unwrap();
        repo
    }

    #[test]
    fn no_token_lookup_outside_a_github_repo() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static CALLS: AtomicUsize = AtomicUsize::new(0);
        let home = tempfile::tempdir().unwrap();
        let pending = start(home.path(), &BTreeMap::new(), home.path(), |_| {
            CALLS.fetch_add(1, Ordering::SeqCst);
            Some("tok".into())
        })
        .unwrap();
        fs::write(pending.marker_env().1, "1").unwrap();
        assert_eq!(pending.finish(EXIT_WAIT), SyncOutcome::Skipped("no_repo"));
        assert_eq!(CALLS.load(Ordering::SeqCst), 0);
    }

    #[test]
    fn repo_name_comes_only_from_a_github_origin() {
        let s = |u: &str| slug_from_remote(u);
        assert_eq!(
            s("https://github.com/promptdriven/pdd_cloud.git").as_deref(),
            Some("promptdriven/pdd_cloud")
        );
        assert_eq!(
            s("git@github.com:promptdriven/pdd.git").as_deref(),
            Some("promptdriven/pdd")
        );
        assert_eq!(
            s("ssh://git@github.com/promptdriven/pdd").as_deref(),
            Some("promptdriven/pdd")
        );
        assert_eq!(
            s("https://x-access-token:secret@github.com/o/r.git?ref=1#frag").as_deref(),
            Some("o/r")
        );
        assert_eq!(s("https://example.com/x/y"), None);
        assert_eq!(s("/srv/git/team/project.git"), None);
        assert_eq!(s("file:///srv/git/team/project.git"), None);
        assert_eq!(s("https://github.com/o/r/extra"), None);
        let dir = tempfile::tempdir().unwrap();
        let repo = dir.path().join("sample");
        fs::create_dir_all(repo.join(".git")).unwrap();
        fs::write(
            repo.join(".git").join("config"),
            "[core]\n\tbare = false\n[remote \"origin\"]\n\turl = https://github.com/promptdriven/sample-pdd-app.git\n",
        )
        .unwrap();
        assert_eq!(
            repo_slug(&repo).as_deref(),
            Some("promptdriven/sample-pdd-app")
        );
        assert_eq!(
            find_repo_root(&repo.join(".git")).as_deref(),
            fs::canonicalize(&repo).ok().as_deref()
        );
        let plain = dir.path().join("plain");
        fs::create_dir_all(plain.join(".git")).unwrap();
        assert_eq!(repo_slug(&plain), None);
        let home = tempfile::tempdir().unwrap();
        assert_eq!(
            sync_agent_turns(&plain, &BTreeMap::new(), Some("tok"), home.path()),
            SyncOutcome::Skipped("no_github_remote")
        );
    }

    #[test]
    fn sent_turns_are_not_sent_again() {
        let turn = |id: &str, start: i64| AgentTurn {
            session_id: "s".into(),
            turn_id: id.into(),
            repo_slug: "o/r".into(),
            agent: Agent::Codex,
            phase: Phase::Code,
            started_at_ms: start,
            ended_at_ms: start + 1000,
            input_tokens: 0,
            output_tokens: 0,
        };
        let b_key = turn("b", 2).key();
        let fresh = unsent_turns(vec![turn("b", 2), turn("a", 1), turn("c", 3)], &[b_key]);
        let ids: Vec<&str> = fresh.iter().map(|t| t.turn_id.as_str()).collect();
        assert_eq!(ids, vec!["a", "c"]);
        let home = tempfile::tempdir().unwrap();
        let path = state_path(home.path());
        save_sent(&path, &["k".to_string()]);
        assert_eq!(load_sent(&path), vec!["k".to_string()]);
    }

    #[test]
    fn nothing_is_sent_unless_the_runner_marked_a_hosted_check() {
        let home = tempfile::tempdir().unwrap();
        let env = BTreeMap::new();
        let pending = start(home.path(), &env, home.path(), |_| Some("tok".into())).unwrap();
        let (key, path) = pending.marker_env();
        assert_eq!(key, HOSTED_CHECK_MARKER_ENV);
        assert!(!Path::new(&path).exists());
        let t = Instant::now();
        assert_eq!(
            pending.finish(EXIT_WAIT),
            SyncOutcome::Skipped("not_hosted")
        );
        assert!(t.elapsed() < Duration::from_millis(200));
        // With the marker the background result is used; here there is no repo, so it says so.
        let pending = start(home.path(), &env, home.path(), |_| Some("tok".into())).unwrap();
        fs::write(pending.marker_env().1, "1").unwrap();
        let marker = PathBuf::from(pending.marker_env().1);
        assert_eq!(pending.finish(EXIT_WAIT), SyncOutcome::Skipped("no_repo"));
        assert!(!marker.exists(), "the marker is removed");
    }

    #[test]
    fn finish_never_waits_longer_than_the_limit() {
        let home = tempfile::tempdir().unwrap();
        let env = BTreeMap::new();
        let repo = github_repo(home.path());
        // A token lookup that hangs stands in for a slow scan.
        let pending = start(&repo, &env, home.path(), |_| {
            std::thread::sleep(Duration::from_secs(5));
            None
        })
        .unwrap();
        fs::write(pending.marker_env().1, "1").unwrap();
        let t = Instant::now();
        assert_eq!(
            pending.finish(Duration::from_millis(300)),
            SyncOutcome::Skipped("not_ready")
        );
        assert!(t.elapsed() < Duration::from_millis(600));
    }

    fn test_prepared(home: &Path, endpoint: &str) -> Prepared {
        Prepared {
            token: "tok".into(),
            endpoint: endpoint.into(),
            turns: vec![AgentTurn {
                session_id: "s".into(),
                turn_id: "t".into(),
                repo_slug: "o/r".into(),
                agent: Agent::Codex,
                phase: Phase::Code,
                started_at_ms: 1,
                ended_at_ms: 2,
                input_tokens: 0,
                output_tokens: 0,
            }],
            state: state_path(home),
            client: upload_client(),
        }
    }

    /// A small HTTP server that answers every request with `reply`, and counts requests.
    fn counting_server(reply: String) -> (String, std::sync::Arc<std::sync::atomic::AtomicUsize>) {
        use std::io::{Read as _, Write as _};
        use std::sync::atomic::{AtomicUsize, Ordering};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = format!("http://{}", listener.local_addr().unwrap());
        let hits = std::sync::Arc::new(AtomicUsize::new(0));
        let h = hits.clone();
        std::thread::spawn(move || {
            for mut stream in listener.incoming().flatten() {
                h.fetch_add(1, Ordering::SeqCst);
                let mut buf = [0u8; 16384];
                let _ = stream.read(&mut buf);
                let _ = stream.write_all(reply.as_bytes());
            }
        });
        (addr, hits)
    }

    const OK_REPLY: &str = "HTTP/1.1 200 OK\r\nContent-Length: 0\r\nConnection: close\r\n\r\n";

    #[test]
    fn upload_never_follows_a_redirect() {
        use std::sync::atomic::Ordering;
        let (target, target_hits) = counting_server(OK_REPLY.into());
        let (first, first_hits) = counting_server(format!(
            "HTTP/1.1 307 Temporary Redirect\r\nLocation: {target}/v2/runtime/agent-turns\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
        ));
        let home = tempfile::tempdir().unwrap();
        let outcome = upload(
            test_prepared(home.path(), &first),
            Instant::now() + EXIT_WAIT,
        );
        assert_eq!(outcome, SyncOutcome::Failed);
        assert_eq!(first_hits.load(Ordering::SeqCst), 1);
        assert_eq!(
            target_hits.load(Ordering::SeqCst),
            0,
            "the token never goes to the redirect target"
        );
        assert!(load_sent(&state_path(home.path())).is_empty());
    }

    #[test]
    fn a_busy_state_lock_means_no_upload() {
        use std::sync::atomic::Ordering;
        let (server, hits) = counting_server(OK_REPLY.into());
        let home = tempfile::tempdir().unwrap();
        let state = state_path(home.path());
        fs::create_dir_all(state.parent().unwrap()).unwrap();
        let lock = state.with_extension("lock");
        fs::write(&lock, "").unwrap();
        assert_eq!(
            upload(
                test_prepared(home.path(), &server),
                Instant::now() + EXIT_WAIT
            ),
            SyncOutcome::Skipped("busy")
        );
        assert_eq!(hits.load(Ordering::SeqCst), 0);
        // A lock left behind by a stopped run is taken over.
        let old = std::time::SystemTime::now() - Duration::from_secs(120);
        fs::File::options()
            .write(true)
            .open(&lock)
            .unwrap()
            .set_modified(old)
            .unwrap();
        assert_eq!(
            upload(
                test_prepared(home.path(), &server),
                Instant::now() + EXIT_WAIT
            ),
            SyncOutcome::Uploaded(1)
        );
        assert!(!lock.exists(), "the lock is released");
        assert_eq!(load_sent(&state).len(), 1);
        // The sent list is read again under the lock, so the same turn is not sent twice.
        assert_eq!(
            upload(
                test_prepared(home.path(), &server),
                Instant::now() + EXIT_WAIT
            ),
            SyncOutcome::NothingNew
        );
        assert_eq!(hits.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn the_sent_list_is_not_written_after_the_deadline() {
        let home = tempfile::tempdir().unwrap();
        let path = state_path(home.path());
        assert!(!save_sent_before(&path, &["k".to_string()], Instant::now()));
        assert!(!path.exists());
        assert!(save_sent_before(
            &path,
            &["k".to_string()],
            Instant::now() + Duration::from_secs(5)
        ));
        assert_eq!(load_sent(&path), vec!["k".to_string()]);
    }

    #[test]
    fn local_telemetry_file_off_skips_before_reading_token_or_logs_and_env_overrides() {
        use std::sync::atomic::{AtomicBool, Ordering};
        let home = tempfile::tempdir().unwrap();
        let repo = tempfile::tempdir().unwrap();
        fs::create_dir_all(repo.path().join(".git")).unwrap();
        fs::write(
            repo.path().join(".git/config"),
            "[remote \"origin\"]\n\turl = https://github.com/promptdriven/pdd.git\n",
        )
        .unwrap();
        crate::telemetry::write_local_telemetry(home.path(), false).unwrap();

        let token_called = AtomicBool::new(false);
        let env = env_of(&[]);
        assert!(start(repo.path(), &env, home.path(), |_| Some("tok".into())).is_none());
        let prep = prepare(
            repo.path(),
            &env,
            &|| {
                token_called.store(true, Ordering::SeqCst);
                Some("tok".into())
            },
            home.path(),
        );
        assert!(matches!(prep, Err(SyncOutcome::Skipped("telemetry_off"))));
        assert!(
            !token_called.load(Ordering::SeqCst),
            "opted-out local file must skip before reading token or logs"
        );

        // PDD_TELEMETRY=1 overrides the persisted file for this invocation.
        let env_on = env_of(&[("PDD_TELEMETRY", "1")]);
        let prep_on = prepare(
            repo.path(),
            &env_on,
            &|| {
                token_called.store(true, Ordering::SeqCst);
                None
            },
            home.path(),
        );
        assert!(matches!(prep_on, Err(SyncOutcome::Skipped("no_token"))));
        assert!(token_called.load(Ordering::SeqCst));
    }

    #[test]
    fn upload_respects_server_opted_out_quietly_without_state_write() {
        use std::sync::atomic::Ordering;
        let opted_out_body =
            r#"{"ok":true,"accepted":0,"inserted":0,"updated":0,"total":0,"opted_out":true}"#;
        let reply = format!(
            "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
            opted_out_body.len(),
            opted_out_body
        );
        let (server, hits) = counting_server(reply);
        let home = tempfile::tempdir().unwrap();
        let outcome = upload(
            test_prepared(home.path(), &server),
            Instant::now() + EXIT_WAIT,
        );
        assert_eq!(outcome, SyncOutcome::Skipped("opted_out"));
        assert_eq!(hits.load(Ordering::SeqCst), 1, "zero retry spam");
        assert!(
            !state_path(home.path()).exists(),
            "opted-out response must not write agent-timing-state.json"
        );
    }
}
