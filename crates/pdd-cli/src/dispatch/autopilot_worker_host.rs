// Prompt: prompts/cli/autopilot-worker-host.prompt.md

use super::autopilot_gates::read_worker_environment;
use super::autopilot_preflight::worker_preflight;
use super::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use pdd_infra::git::{git_exec, git_root};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde::Deserialize;
use serde_json::json;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
#[cfg(unix)]
use std::sync::OnceLock;

fn git_value(root: &Path, args: &[&str]) -> Option<String> {
    let out = git_exec(root, args);
    out.ok()
        .then(|| out.stdout_utf8().trim_end_matches(['\r', '\n']).to_string())
}

fn common_git_dir(path: &Path) -> Option<PathBuf> {
    let git_dir = git_value(
        path,
        &["rev-parse", "--path-format=absolute", "--git-common-dir"],
    )?;
    Path::new(&git_dir).canonicalize().ok()
}

fn can_reclaim(path: &Path, repo_git_dir: &Path, listed_head: &str, listed_branch: &str) -> bool {
    if common_git_dir(path).as_deref() != Some(repo_git_dir)
        || git_value(path, &["symbolic-ref", "-q", "HEAD"]).as_deref() != Some(listed_branch)
        || git_value(path, &["rev-parse", "--verify", "HEAD"]).as_deref() != Some(listed_head)
    {
        return false;
    }
    let Some(branch) = listed_branch.strip_prefix("refs/heads/") else {
        return false;
    };
    let remote = format!("refs/remotes/origin/{branch}");
    if git_value(path, &["show-ref", "--verify", "--hash", &remote]).as_deref() != Some(listed_head)
    {
        return false;
    }
    git_value(
        path,
        &[
            "status",
            "--porcelain",
            "--untracked-files=all",
            "--ignore-submodules=none",
        ],
    )
    .is_some_and(|status| status.is_empty())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Retirement {
    path: String,
    branch: String,
    head_sha: String,
}

impl Retirement {
    fn parse(raw: &str) -> Result<Self, ()> {
        let record: Self = serde_json::from_str(raw).map_err(|_| ())?;
        if record.path.is_empty()
            || record.branch.is_empty()
            || !matches!(record.head_sha.len(), 40 | 64)
            || !record.head_sha.bytes().all(|byte| byte.is_ascii_hexdigit())
        {
            return Err(());
        }
        Ok(record)
    }
}

fn reclaim_retired(root: &Path, cwd: &Path, supplied: &[Retirement]) -> Vec<String> {
    if supplied.is_empty() {
        return Vec::new();
    }
    let Some(repo_git_dir) = common_git_dir(root) else {
        return Vec::new();
    };
    let Ok(current_checkout) = root.canonicalize() else {
        return Vec::new();
    };
    let supplied: BTreeMap<PathBuf, &Retirement> = supplied
        .iter()
        .filter_map(|record| {
            cwd.join(&record.path)
                .canonicalize()
                .ok()
                .map(|canonical| (canonical, record))
        })
        .collect();
    let list = git_exec(root, &["worktree", "list", "--porcelain", "-z"]);
    if !list.ok() {
        return Vec::new();
    }

    let mut reclaimed = Vec::new();
    // Git lists the main worktree first. Never consider it for retirement.
    for entry in list.stdout_utf8().split("\0\0").skip(1) {
        let mut fields = entry.split('\0');
        let Some(path) = fields
            .next()
            .and_then(|field| field.strip_prefix("worktree "))
        else {
            continue;
        };
        let Ok(canonical) = Path::new(path).canonicalize() else {
            continue;
        };
        let Some(requested) = supplied.get(&canonical) else {
            continue;
        };
        if canonical == current_checkout {
            continue;
        }

        let Some(head) = fields.next().and_then(|field| field.strip_prefix("HEAD ")) else {
            continue;
        };
        let Some(branch) = fields
            .next()
            .and_then(|field| field.strip_prefix("branch "))
        else {
            continue;
        };
        if branch.strip_prefix("refs/heads/") != Some(requested.branch.as_str())
            || head != requested.head_sha
            || fields.any(|field| field == "locked" || field.starts_with("locked "))
        {
            continue;
        }
        // Normal Git removal also refuses a checkout that became dirty or locked.
        if can_reclaim(&canonical, &repo_git_dir, head, branch)
            && git_exec(root, &["worktree", "remove", "--", path]).ok()
        {
            reclaimed.push(requested.path.clone());
        }
    }
    reclaimed
}

#[cfg(unix)]
fn available_bytes(directory: &Path) -> Option<u64> {
    static DF_COLUMNS: OnceLock<regex::Regex> = OnceLock::new();

    let output = Command::new("df")
        .args(["-Pk"])
        .arg(directory)
        .env("LC_ALL", "C")
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    // Match the block counts and capacity before the mount point. Both names can contain spaces.
    let columns = DF_COLUMNS.get_or_init(|| {
        regex::Regex::new(r"^.+?[ \t]+[0-9]+[ \t]+[0-9]+[ \t]+([0-9]+)[ \t]+[0-9]+%[ \t]+/")
            .expect("POSIX df columns expression")
    });
    let stdout = String::from_utf8_lossy(&output.stdout);
    columns
        .captures(stdout.lines().nth(1)?)?
        .get(1)?
        .as_str()
        .parse::<u64>()
        .ok()?
        .checked_mul(1024)
}

#[cfg(windows)]
fn available_bytes(directory: &Path) -> Option<u64> {
    let output = Command::new("powershell.exe")
        .args([
            "-NoProfile",
            "-NonInteractive",
            "-Command",
            "[IO.DriveInfo]::new([IO.Path]::GetPathRoot($env:PDD_AUTOPILOT_DISK_PATH)).AvailableFreeSpace",
        ])
        .env("PDD_AUTOPILOT_DISK_PATH", directory)
        .output()
        .ok()?;
    output
        .status
        .success()
        .then(|| String::from_utf8_lossy(&output.stdout).trim().parse().ok())
        .flatten()
}

#[cfg(not(any(unix, windows)))]
fn available_bytes(_directory: &Path) -> Option<u64> {
    None
}

fn load_average() -> Option<f64> {
    #[cfg(target_os = "linux")]
    return std::fs::read_to_string("/proc/loadavg")
        .ok()?
        .split_whitespace()
        .next()?
        .parse()
        .ok();

    #[cfg(any(
        target_os = "macos",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "openbsd"
    ))]
    {
        let output = Command::new("sysctl")
            .args(["-n", "vm.loadavg"])
            .output()
            .ok()?;
        if !output.status.success() {
            return None;
        }
        return String::from_utf8_lossy(&output.stdout)
            .split_ascii_whitespace()
            .find_map(|field| field.parse().ok());
    }

    #[cfg(not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "openbsd"
    )))]
    None
}

fn refuse(as_json: bool, code: &str, reason: &str, exit: i32) -> i32 {
    if as_json {
        let report = json!({ "ok": false, "code": code, "message": reason });
        let _ = write_stdout_epipe_safe(&format!("{report}\n"));
    } else {
        let _ = write_stderr_safe(&format!("Autopilot preflight: {reason}\n"));
    }
    exit
}

pub(super) fn run_preflight(plan: &ParsedPlan, opts: &RunCliOptions<'_>) -> i32 {
    let as_json = plan.options.contains_key("--json");
    let dry_run = plan.options.contains_key("--dry-run");
    let child = plan.operands.split_first();
    let Some(directory) = plan
        .options
        .get("--worktree-dir")
        .and_then(OptionValue::as_str)
    else {
        return refuse(as_json, "invalid_arguments", "Pass --worktree-dir PATH.", 2);
    };
    if dry_run && child.is_some() {
        return refuse(
            as_json,
            "invalid_arguments",
            "A dry run cannot launch a command.",
            2,
        );
    }
    let Some(root) = git_root(opts.cwd) else {
        return refuse(as_json, "not_git_repo", "Run inside a Git repository.", 1);
    };
    let env = match read_worker_environment(&root) {
        Ok(env) => env,
        Err(reason) => return refuse(as_json, "policy_unavailable", &reason, 1),
    };
    let records = plan
        .options
        .get("--reclaim")
        .and_then(OptionValue::as_list)
        .unwrap_or_default()
        .iter()
        .map(|raw| Retirement::parse(raw))
        .collect::<Result<Vec<_>, _>>();
    let Ok(records) = records else {
        return refuse(
            as_json,
            "invalid_arguments",
            "Pass each --reclaim as a JSON record with path, branch, and full head_sha.",
            2,
        );
    };
    let destination = opts.cwd.join(directory);
    let reclaimed = if dry_run {
        Vec::new()
    } else {
        reclaim_retired(&root, opts.cwd, &records)
    };
    let free_bytes = destination
        .is_dir()
        .then(|| available_bytes(&destination))
        .flatten();
    let cpu_count = std::thread::available_parallelism().map_or(1, usize::from);
    let report = worker_preflight(reclaimed, free_bytes, load_average(), cpu_count);

    if as_json && (child.is_none() || !report.ok) {
        let mut payload = json!(report);
        payload["env"] = json!(env);
        let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
    } else if !report.ok {
        let _ = write_stderr_safe(&format!(
            "Autopilot preflight: {}. Worker launch paused.\n",
            report.code
        ));
    } else if child.is_none() {
        let _ = write_stdout_epipe_safe(&format!(
            "Autopilot preflight ready: {} bytes available, {} worktrees reclaimed.\n",
            report.free_bytes.unwrap_or_default(),
            report.reclaimed.len()
        ));
    }
    if report.concurrency_limit.is_some() && (!as_json || child.is_some()) {
        let _ =
            write_stderr_safe("Autopilot preflight: high load. Limit concurrency to one worker.\n");
    }
    if !report.ok {
        return 1;
    }
    if let Some((command, args)) = child {
        return match Command::new(command)
            .args(args)
            .envs(env)
            .current_dir(opts.cwd)
            .status()
        {
            Ok(status) => status.code().unwrap_or(1),
            Err(err) => refuse(false, "spawn_failed", &err.to_string(), 1),
        };
    }
    0
}
