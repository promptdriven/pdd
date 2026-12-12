// Prompt: prompts/cli/agent-timing-sync.prompt.md

//! After a hosted `pdd test`, sends the repo's new agent turns (numbers only) to PDD Cloud.

use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use serde_json::{json, Value};

use crate::agent_timing::{now_ms, scan_agent_turns, AgentTurn, ScanInput};

const DEFAULT_ACCOUNTS_URL: &str = "https://accounts.promptdriven.ai";
const STATE_FILE: &str = "agent-timing-state.json";
const MAX_REMEMBERED_KEYS: usize = 20_000;
/// Reading logs stops after this long; the upload has its own short timeout.
const SCAN_BUDGET: Duration = Duration::from_secs(3);
const UPLOAD_TIMEOUT: Duration = Duration::from_secs(4);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SyncOutcome {
    /// Nothing was read or sent (turned off, no token, or no repo).
    Skipped(&'static str),
    /// The scan found no new turns.
    NothingNew,
    /// This many turns were accepted by PDD Cloud.
    Uploaded(usize),
    /// The upload did not succeed; the turns stay unsent for next time.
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

/// `owner/name` from a GitHub remote address.
pub fn slug_from_remote(url: &str) -> Option<String> {
    let u = url.trim().trim_end_matches('/').trim_end_matches(".git");
    let rest = u
        .strip_prefix("git@github.com:")
        .or_else(|| u.split_once("github.com/").map(|(_, r)| r))?;
    let mut parts = rest.split('/');
    let owner = parts.next()?.trim();
    let name = parts.next()?.trim();
    (!owner.is_empty() && !name.is_empty()).then(|| format!("{owner}/{name}"))
}

/// The repo name the website groups by: the `origin` GitHub `owner/name`, else the folder name.
pub fn repo_slug(repo_root: &Path) -> String {
    let from_remote = git_config_path(repo_root)
        .and_then(|p| fs::read_to_string(p).ok())
        .and_then(|cfg| {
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
        });
    from_remote.unwrap_or_else(|| {
        repo_root
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| "local".to_string())
    })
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
    fresh.truncate(crate::agent_timing::MAX_TURNS);
    fresh
}

/// Sends the repo's new agent turns. Best effort: it never fails the caller and gives up
/// after a few seconds.
pub fn sync_agent_turns(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    token: Option<&str>,
    home: &Path,
) -> SyncOutcome {
    if telemetry_disabled(env) {
        return SyncOutcome::Skipped("telemetry_off");
    }
    let Some(token) = token.map(str::trim).filter(|t| !t.is_empty()) else {
        return SyncOutcome::Skipped("no_token");
    };
    let Some(root) = find_repo_root(cwd) else {
        return SyncOutcome::Skipped("no_repo");
    };
    let slug = repo_slug(&root);
    let turns = scan_agent_turns(&ScanInput {
        repo_root: &root,
        repo_slug: &slug,
        home,
        env,
        now_ms: now_ms(),
        budget: SCAN_BUDGET,
    });
    let path = state_path(home);
    let mut sent = load_sent(&path);
    let fresh = unsent_turns(turns, &sent);
    if fresh.is_empty() {
        return SyncOutcome::NothingNew;
    }
    let base = env
        .get("PDD_ACCOUNTS_URL")
        .or_else(|| env.get("PDD_BYOK_API_URL"))
        .map(|s| s.trim().trim_end_matches('/').to_string())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| DEFAULT_ACCOUNTS_URL.to_string());
    let body = json!({ "turns": fresh.iter().map(AgentTurn::to_json).collect::<Vec<_>>() });
    let client = match reqwest::blocking::Client::builder()
        .timeout(UPLOAD_TIMEOUT)
        .build()
    {
        Ok(c) => c,
        Err(_) => return SyncOutcome::Failed,
    };
    let ok = client
        .post(format!("{base}/v2/runtime/agent-turns"))
        .bearer_auth(token)
        .json(&body)
        .send()
        .map(|r| r.status().is_success())
        .unwrap_or(false);
    if !ok {
        return SyncOutcome::Failed;
    }
    sent.extend(fresh.iter().map(AgentTurn::key));
    save_sent(&path, &sent);
    SyncOutcome::Uploaded(fresh.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::agent_timing::{Agent, Phase};

    #[test]
    fn telemetry_can_be_turned_off() {
        let mut env = BTreeMap::new();
        assert!(!telemetry_disabled(&env));
        for v in ["0", "false", "OFF", "no"] {
            env.insert("PDD_TELEMETRY".to_string(), v.to_string());
            assert!(telemetry_disabled(&env));
            let home = tempfile::tempdir().unwrap();
            assert_eq!(
                sync_agent_turns(home.path(), &env, Some("tok"), home.path()),
                SyncOutcome::Skipped("telemetry_off")
            );
        }
        env.insert("PDD_TELEMETRY".to_string(), "1".to_string());
        assert!(!telemetry_disabled(&env));
    }

    #[test]
    fn no_token_or_repo_sends_nothing() {
        let home = tempfile::tempdir().unwrap();
        let env = BTreeMap::new();
        assert_eq!(
            sync_agent_turns(home.path(), &env, None, home.path()),
            SyncOutcome::Skipped("no_token")
        );
        assert_eq!(
            sync_agent_turns(home.path(), &env, Some("tok"), home.path()),
            SyncOutcome::Skipped("no_repo")
        );
    }

    #[test]
    fn repo_name_comes_from_origin_remote() {
        assert_eq!(
            slug_from_remote("https://github.com/promptdriven/pdd_cloud.git").as_deref(),
            Some("promptdriven/pdd_cloud")
        );
        assert_eq!(
            slug_from_remote("git@github.com:promptdriven/pdd.git").as_deref(),
            Some("promptdriven/pdd")
        );
        assert_eq!(slug_from_remote("https://example.com/x/y"), None);
        let dir = tempfile::tempdir().unwrap();
        let repo = dir.path().join("sample");
        fs::create_dir_all(repo.join(".git")).unwrap();
        fs::write(
            repo.join(".git").join("config"),
            "[core]\n\tbare = false\n[remote \"origin\"]\n\turl = https://github.com/promptdriven/sample-pdd-app.git\n",
        )
        .unwrap();
        assert_eq!(repo_slug(&repo), "promptdriven/sample-pdd-app");
        assert_eq!(
            find_repo_root(&repo.join(".git")).as_deref(),
            fs::canonicalize(&repo).ok().as_deref()
        );
        let plain = dir.path().join("plain");
        fs::create_dir_all(plain.join(".git")).unwrap();
        assert_eq!(repo_slug(&plain), "plain");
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
        let fresh = unsent_turns(
            vec![turn("b", 2), turn("a", 1), turn("c", 3)],
            &["s::b".to_string()],
        );
        let ids: Vec<&str> = fresh.iter().map(|t| t.turn_id.as_str()).collect();
        assert_eq!(ids, vec!["a", "c"]);
        let home = tempfile::tempdir().unwrap();
        let path = state_path(home.path());
        save_sent(&path, &["s::a".to_string()]);
        assert_eq!(load_sent(&path), vec!["s::a".to_string()]);
    }
}
