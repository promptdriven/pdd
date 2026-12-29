// Prompt: prompts/cli/autopilot-worker-host.prompt.md

use super::gates::read_worker_environment;
use super::preflight::worker_preflight;
use crate::dispatch::RunCliOptions;
use crate::parser::{OptionValue, ParsedPlan};
use chrono::Utc;
use pdd_infra::git::{git_exec, git_root};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde::Deserialize;
use serde_json::json;
use std::collections::BTreeMap;
use std::fs::{self, File, TryLockError};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
#[cfg(unix)]
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant};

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

    let mut cmd = Command::new("df");
    cmd.args(["-Pk"]).arg(directory).env("LC_ALL", "C");
    for key in pdd_accounts::core::types::HERDR_PANE_ENV_KEYS {
        cmd.env_remove(key);
    }
    let output = cmd.output().ok()?;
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
    let mut cmd = Command::new("powershell.exe");
    cmd.args([
        "-NoProfile",
        "-NonInteractive",
        "-Command",
        "[IO.DriveInfo]::new([IO.Path]::GetPathRoot($env:PDD_AUTOPILOT_DISK_PATH)).AvailableFreeSpace",
    ])
    .env("PDD_AUTOPILOT_DISK_PATH", directory);
    for key in pdd_accounts::core::types::HERDR_PANE_ENV_KEYS {
        cmd.env_remove(key);
    }
    let output = cmd.output().ok()?;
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
        let mut cmd = Command::new("sysctl");
        cmd.args(["-n", "vm.loadavg"]);
        for key in pdd_accounts::core::types::HERDR_PANE_ENV_KEYS {
            cmd.env_remove(key);
        }
        let output = cmd.output().ok()?;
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
        write_stderr_safe(&format!("Autopilot preflight: {reason}\n"));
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
    let exit_record_early = plan
        .options
        .get("--exit-record")
        .and_then(OptionValue::as_str);
    let env = match read_worker_environment(&root) {
        Ok(env) => env,
        Err(reason) => {
            if let Some(exit_raw) = exit_record_early {
                let raw_p = Path::new(exit_raw);
                let exit_path = if raw_p.is_absolute() {
                    raw_p.to_path_buf()
                } else {
                    opts.cwd.join(raw_p)
                };
                if let Some(parent) = exit_path.parent() {
                    let _ = fs::create_dir_all(parent);
                }
                let payload = json!({
                    "exit_code": 1,
                    "timed_out": false,
                    "preflight_blocked": true,
                    "code": "policy_unavailable",
                });
                let _ = fs::write(&exit_path, format!("{payload}\n"));
            }
            return refuse(as_json, "policy_unavailable", &reason, 1);
        }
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
        write_stderr_safe(&format!(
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
        write_stderr_safe("Autopilot preflight: high load. Limit concurrency to one worker.\n");
    }
    let lease_file_opt = plan
        .options
        .get("--lease-file")
        .and_then(OptionValue::as_str);
    let exit_record_opt = plan
        .options
        .get("--exit-record")
        .and_then(OptionValue::as_str);
    if !report.ok {
        if let Some(exit_raw) = exit_record_opt {
            let raw_p = Path::new(exit_raw);
            let exit_path = if raw_p.is_absolute() {
                raw_p.to_path_buf()
            } else {
                opts.cwd.join(raw_p)
            };
            if let Some(parent) = exit_path.parent() {
                let _ = fs::create_dir_all(parent);
            }
            let payload = json!({
                "exit_code": 1,
                "timed_out": false,
                "preflight_blocked": true,
                "code": report.code,
            });
            let _ = fs::write(&exit_path, format!("{payload}\n"));
        }
        return 1;
    }
    let deadline_seconds: Option<u64> = match plan
        .options
        .get("--deadline-seconds")
        .and_then(OptionValue::as_str)
    {
        Some(raw) => match raw.parse::<u64>() {
            Ok(n) if n >= 1 => Some(n),
            _ => {
                return refuse(
                    as_json,
                    "invalid_arguments",
                    "--deadline-seconds must be a positive integer.",
                    2,
                );
            }
        },
        None => None,
    };

    if let Some((command, args)) = child {
        let _lease_guard = match lease_file_opt {
            Some(lease_raw) => {
                let lease_path = opts.cwd.join(lease_raw);
                if let Some(parent) = lease_path.parent() {
                    let _ = fs::create_dir_all(parent);
                }
                let file = match File::options()
                    .read(true)
                    .write(true)
                    .create(true)
                    .truncate(false)
                    .open(&lease_path)
                {
                    Ok(f) => f,
                    Err(err) => {
                        return refuse(
                            as_json,
                            "lease_open_failed",
                            &format!("Could not open lease lock {}: {err}", lease_path.display()),
                            1,
                        );
                    }
                };
                match file.try_lock() {
                    Ok(()) => Some(file),
                    Err(TryLockError::WouldBlock) => {
                        return refuse(
                            as_json,
                            "lease_locked",
                            &format!(
                                "Lease {} is already held by a live worker.",
                                lease_path.display()
                            ),
                            1,
                        );
                    }
                    Err(TryLockError::Error(err)) => {
                        return refuse(
                            as_json,
                            "lease_lock_failed",
                            &format!("Could not lock lease {}: {err}", lease_path.display()),
                            1,
                        );
                    }
                }
            }
            None => None,
        };

        let worker_env = overlay_worker_env_for_platform(opts.env, &env, cfg!(windows));
        let mut cmd = Command::new(command);
        cmd.args(args)
            .env_clear()
            .envs(&worker_env)
            .current_dir(opts.cwd);
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            // SAFETY: setpgid(0, 0) is async-signal-safe and isolates child into its own process group.
            unsafe {
                cmd.pre_exec(|| {
                    if libc::setpgid(0, 0) != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                    Ok(())
                });
            }
        }

        let mut child_proc = match cmd.spawn() {
            Ok(c) => c,
            Err(err) => return refuse(false, "spawn_failed", &err.to_string(), 1),
        };

        let mut timed_out = false;
        let mut killed_by_signal = false;
        let exit_code = if let Some(secs) = deadline_seconds {
            let deadline = Instant::now() + Duration::from_secs(secs);
            loop {
                match child_proc.try_wait() {
                    Ok(Some(status)) => match status.code() {
                        Some(code) => break code,
                        None => {
                            killed_by_signal = true;
                            break 137;
                        }
                    },
                    Ok(None) => {
                        if Instant::now() >= deadline {
                            timed_out = true;
                            terminate_process_group(&mut child_proc);
                            break 124;
                        }
                        thread::sleep(Duration::from_millis(50));
                    }
                    Err(_) => break 1,
                }
            }
        } else {
            match child_proc.wait() {
                Ok(status) => match status.code() {
                    Some(code) => code,
                    None => {
                        killed_by_signal = true;
                        137
                    }
                },
                Err(_) => 1,
            }
        };

        if !killed_by_signal {
            if let Some(exit_raw) = exit_record_opt {
                let exit_path = opts.cwd.join(exit_raw);
                let _ = write_exit_record_atomic(&exit_path, exit_code, timed_out);
            }
        }
        if let Some(guard) = _lease_guard {
            let _ = guard.unlock();
        }
        return exit_code;
    }
    0
}

fn terminate_process_group(child: &mut std::process::Child) {
    #[cfg(unix)]
    {
        let pid = child.id() as libc::pid_t;
        // SAFETY: sending signals to child's own process group (-pid).
        unsafe {
            let _ = libc::kill(-pid, libc::SIGTERM);
        }
        let grace = Instant::now() + Duration::from_secs(2);
        while Instant::now() < grace {
            if matches!(child.try_wait(), Ok(Some(_))) {
                return;
            }
            thread::sleep(Duration::from_millis(50));
        }
        unsafe {
            let _ = libc::kill(-pid, libc::SIGKILL);
        }
        let _ = child.wait();
    }
    #[cfg(not(unix))]
    {
        let _ = child.kill();
        let _ = child.wait();
    }
}

fn overlay_worker_env_for_platform(
    base_env: &BTreeMap<String, String>,
    workflow_env: &BTreeMap<String, String>,
    is_windows: bool,
) -> BTreeMap<String, String> {
    let mut worker_env = base_env.clone();
    for (k, v) in workflow_env {
        if is_windows {
            worker_env.retain(|existing, _| !existing.eq_ignore_ascii_case(k));
        }
        worker_env.insert(k.clone(), v.clone());
    }
    pdd_accounts::wrappers::session::remove_herdr_pane_env_for_platform(
        &mut worker_env,
        is_windows,
    );
    worker_env
}

fn write_exit_record_atomic(path: &Path, exit_code: i32, timed_out: bool) -> std::io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp = path.with_extension(format!("tmp.{}", std::process::id()));
    let payload = json!({
        "schema": "pdd.autopilot.exit.v1",
        "exit_code": exit_code,
        "timed_out": timed_out,
        "finished_at": Utc::now().to_rfc3339(),
    });
    let mut f = File::create(&tmp)?;
    f.write_all(format!("{payload}\n").as_bytes())?;
    f.sync_all()?;
    fs::rename(&tmp, path)?;
    Ok(())
}

#[cfg(all(test, unix))]
mod worker_herdr_isolation_tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn worker_host_strips_inherited_herdr_pdd_wrapper_before_spawning_child() {
        let tmp = tempdir().unwrap();
        let out_file = tmp.path().join("seen_wrapper.txt");
        let exit_record = tmp.path().join("exit.json");
        let worktree = tmp.path().join("wt");
        fs::create_dir_all(&worktree).unwrap();
        for git_args in [
            &["init", "-q", "-b", "main"][..],
            &["config", "user.email", "test@example.test"][..],
            &["config", "user.name", "Test"][..],
            &["commit", "--allow-empty", "-q", "-m", "init"][..],
            &["update-ref", "refs/remotes/origin/main", "HEAD"][..],
            &[
                "symbolic-ref",
                "refs/remotes/origin/HEAD",
                "refs/remotes/origin/main",
            ][..],
        ] {
            let st = Command::new("git")
                .args(git_args)
                .current_dir(tmp.path())
                .status()
                .unwrap();
            assert!(st.success(), "git {git_args:?} failed");
        }

        let mut env = BTreeMap::new();
        env.insert(
            "PATH".to_string(),
            std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
        );
        env.insert("HERDR_PDD_WRAPPER".to_string(), "codex".to_string());
        env.insert("HERDR_PDD_WRAPPER_PID".to_string(), "9999".to_string());
        env.insert("HERDR_ENV".to_string(), "1".to_string());
        env.insert("HERDR_PANE_ID".to_string(), "pane-parent".to_string());
        env.insert(
            "HERDR_SOCKET_PATH".to_string(),
            "/tmp/herdr.sock".to_string(),
        );
        env.insert("PDD_WATCH_ACTION".to_string(), "build".to_string());
        env.insert("PDD_WATCH_ISSUE".to_string(), "42".to_string());
        env.insert("UNRELATED_PARENT_VAR".to_string(), "keep-me".to_string());

        let mut options = BTreeMap::new();
        options.insert(
            "--worktree-dir".to_string(),
            OptionValue::Text(worktree.to_string_lossy().into_owned()),
        );
        options.insert(
            "--exit-record".to_string(),
            OptionValue::Text(exit_record.to_string_lossy().into_owned()),
        );
        let plan = ParsedPlan {
            command_id: "autopilot-preflight".to_string(),
            local: String::new(),
            operands: vec![
                "sh".to_string(),
                "-c".to_string(),
                format!(
                    "printf '%s|%s|%s|%s|%s|%s|%s|%s' \"${{HERDR_PDD_WRAPPER:-}}\" \"${{HERDR_PDD_WRAPPER_PID:-}}\" \"${{HERDR_ENV:-}}\" \"${{HERDR_PANE_ID:-}}\" \"${{HERDR_SOCKET_PATH:-}}\" \"${{PDD_WATCH_ACTION:-}}\" \"${{PDD_WATCH_ISSUE:-}}\" \"${{UNRELATED_PARENT_VAR:-}}\" > '{}'",
                    out_file.display()
                ),
            ],
            options,
            help_prefix: Vec::new(),
            topic: None,
            show_all: false,
        };
        let opts = RunCliOptions {
            cwd: tmp.path(),
            package_root: Some(tmp.path()),
            current_bin: Some(Path::new("pdd")),
            env: &env,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stderr_is_tty: false,
        };
        let code = run_preflight(&plan, &opts);
        assert_eq!(code, 0);
        assert_eq!(
            fs::read_to_string(&out_file).unwrap(),
            "|||||build|42|keep-me",
            "detached autopilot worker must strip all five Herdr pane env vars while preserving watcher and parent env vars"
        );
    }

    #[test]
    fn windows_workflow_env_override_replaces_case_colliding_parent_key_and_strips_herdr_ci() {
        let base = BTreeMap::from([
            ("Path".to_string(), "C:\\Windows".to_string()),
            ("Herdr_Env".to_string(), "1".to_string()),
            ("herdr_pane_id".to_string(), "pane-1".to_string()),
            ("HERDR_SOCKET_PATH".to_string(), "/tmp/sock".to_string()),
            ("Herdr_Pdd_Wrapper".to_string(), "claude".to_string()),
            ("Herdr_Pdd_Wrapper_Pid".to_string(), "4242".to_string()),
            ("KEEP".to_string(), "yes".to_string()),
        ]);
        let workflow = BTreeMap::from([
            ("PATH".to_string(), "C:\\WorkflowBin".to_string()),
            ("HERDR_PANE_ID".to_string(), "pane-override".to_string()),
            ("HERDR_PDD_WRAPPER_PID".to_string(), "7777".to_string()),
        ]);
        let merged = overlay_worker_env_for_platform(&base, &workflow, true);
        assert_eq!(
            merged,
            BTreeMap::from([
                ("KEEP".to_string(), "yes".to_string()),
                ("PATH".to_string(), "C:\\WorkflowBin".to_string()),
            ])
        );
    }
}
