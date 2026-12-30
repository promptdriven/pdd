// Prompt: prompts/cli/herdr-resume-socket.prompt.md

use super::herdr::Pane;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{self, Read};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

const HOOK: &str = "--pdd-herdr-session-start";
const HOOK_CALLER_PID_ENV: &str = "PDD_HERDR_HOOK_CALLER_PID";
const HOOK_ANCESTORS_ENV: &str = "PDD_HERDR_HOOK_ANCESTORS";
const WRAPPER_PID_ENV: &str = "HERDR_PDD_WRAPPER_PID";
const DELAY: Duration = Duration::from_millis(500);

pub(super) fn report_resume(env: &BTreeMap<String, String>, agent: &str, id: &str) {
    let Some(pane) = Pane::from_env(env) else {
        return;
    };
    let Some(line) = request(&pane, agent, id) else {
        return;
    };
    let socket = pane.socket.to_owned();
    let _ = std::thread::Builder::new().spawn(move || send(&socket, &line));
}

fn request(pane: &Pane<'_>, agent: &str, id: &str) -> Option<String> {
    let argv = pane.resume_argv(agent, id)?;
    let seq = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .ok()?
        .as_nanos() as u64;
    let source = format!("pdd:{agent}");
    let message = json!({
        "id": format!("{source}:{seq}"), "method": "pane.report_agent_session",
        "params": {"pane_id": pane.id, "agent":agent, "source":source, "seq":seq, "resume_argv":argv}
    });
    Some(format!("{message}\n"))
}

#[cfg(unix)]
fn send(socket: &str, line: &str) {
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::net::UnixStream;

    fn attempt(socket: &str, line: &str) -> io::Result<bool> {
        let mut stream = UnixStream::connect(socket)?;
        stream.set_read_timeout(Some(DELAY))?;
        stream.set_write_timeout(Some(DELAY))?;
        stream.write_all(line.as_bytes())?;
        let mut reply = String::new();
        BufReader::new(stream.take(64 * 1024)).read_line(&mut reply)?;
        let value: Value = serde_json::from_str(&reply)?;
        Ok(value.pointer("/error/code").and_then(Value::as_str) == Some("resume_not_accepted"))
    }

    for n in 0..6 {
        if !matches!(attempt(socket, line), Ok(true)) || n == 5 {
            break;
        }
        std::thread::sleep(DELAY);
    }
}

#[cfg(not(unix))]
fn send(_: &str, _: &str) {}

// The provider runs this private command with the event on stdin. Keep stdin
// open on fd 3 because a background shell command otherwise reads /dev/null.
// Walk up to 8 hops synchronously before backgrounding using pure POSIX parameter
// expansion on Linux `/proc` (no `ps` dependency, no shell word-splitting, works in
// sh/dash/bash/zsh) with POSIX `ps` fallback on non-Linux Unix.
fn hook_command(agent: &str) -> Option<String> {
    let exe = std::env::current_exe().ok()?;
    let path = exe.to_str()?.replace('\'', "'\\''");
    let subcommand = if exe.file_stem()?.to_str()? == format!("pdd-{agent}") {
        String::new()
    } else {
        format!(" {agent}")
    };
    Some(format!(
        "exec 3<&0; {}'{path}'{subcommand} {HOOK} <&3 >/dev/null 2>&1 &",
        hook_walk_preamble()
    ))
}

pub(super) fn append_hook(settings: &mut Value, agent: &str) -> Option<()> {
    let command = hook_command(agent)?;
    let hooks = settings
        .as_object_mut()?
        .entry("hooks")
        .or_insert_with(|| json!({}));
    let starts = hooks
        .as_object_mut()?
        .entry("SessionStart")
        .or_insert_with(|| json!([]));
    starts
        .as_array_mut()?
        .push(json!({"hooks":[{"type":"command","command":command}]}));
    Some(())
}

/// Recognizes ONLY standalone PDD-generated Herdr `SessionStart` hook commands so custom
/// user or diagnostic commands that merely mention `--pdd-herdr-session-start` are never
/// overwritten in the runtime overlay.
fn hook_walk_preamble() -> String {
    format!(
        "_a=''; if [ -n \"${{{WRAPPER_PID_ENV}:-}}\" ]; then _p=\"$PPID\"; _i=0; while [ \"$_i\" -lt 8 ] && [ -n \"$_p\" ] && [ \"$_p\" != '0' ] && [ \"$_p\" != '1' ]; do _pp=''; _cm=''; if [ -r \"/proc/$_p/stat\" ] && IFS= read -r _s < \"/proc/$_p/stat\" 2>/dev/null; then case \"$_s\" in *') '*) _r=${{_s##*) }}; _r=${{_r#* }}; _pp=${{_r%% *}} ;; esac; IFS= read -r _cm < \"/proc/$_p/comm\" 2>/dev/null || _cm=''; else _pp=$(ps -o ppid= -p \"$_p\" 2>/dev/null | tr -d ' \\t\\r\\n'); _cm=$(ps -o comm= -p \"$_p\" 2>/dev/null); fi; _cm=${{_cm%%|*}}; _a=\"${{_a:+${{_a}}|}}${{_p}}:${{_cm}}\"; if [ \"$_pp\" = \"${{{WRAPPER_PID_ENV}:-}}\" ]; then _a=\"${{_a}}|${{_pp}}:@wrapper\"; break; fi; [ -z \"$_pp\" ] || [ \"$_pp\" = \"$_p\" ] && break; _p=\"$_pp\"; _i=$((_i+1)); done; fi; {HOOK_CALLER_PID_ENV}=\"$PPID\" {HOOK_ANCESTORS_ENV}=\"$_a\" "
    )
}

fn is_standalone_pdd_invocation(prefix: &str) -> bool {
    let trimmed = prefix.trim();
    if trimmed.is_empty()
        || trimmed.contains("&&")
        || trimmed.contains("||")
        || trimmed.contains(';')
        || trimmed.contains('|')
        || trimmed.contains('\n')
    {
        return false;
    }
    let mut tokens = trimmed.split_whitespace();
    let Some(exe_tok) = tokens.next() else {
        return false;
    };
    let cleaned = exe_tok.trim_matches('\'').trim_matches('"');
    let stem = std::path::Path::new(cleaned)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    if !(stem == "pdd" || stem.starts_with("pdd-")) {
        return false;
    }
    match tokens.next() {
        None => true,
        Some("codex" | "claude" | "agy") => tokens.next().is_none(),
        Some(_) => false,
    }
}

pub(super) fn is_standalone_pdd_herdr_hook(cmd: &str) -> bool {
    let trimmed = cmd.trim();
    if !trimmed.contains(HOOK) || trimmed.contains('\n') {
        return false;
    }
    if let Some(after_exec) = trimmed.strip_prefix("exec 3<&0;") {
        let suffix = format!("{HOOK} <&3 >/dev/null 2>&1 &");
        let Some(body) = after_exec.trim_start().strip_suffix(&suffix) else {
            return false;
        };
        let preamble = hook_walk_preamble();
        if let Some(invocation) = body.strip_prefix(&preamble) {
            return is_standalone_pdd_invocation(invocation);
        }
        return is_standalone_pdd_invocation(body);
    }
    // Legacy direct-backgrounded PDD hook form: `'<pdd-path>' [agent] --pdd-herdr-session-start ... &`
    let Some((prefix, suffix)) = trimmed.split_once(HOOK) else {
        return false;
    };
    let suffix_ok = suffix.trim() == "&" || suffix.trim() == "<&3 >/dev/null 2>&1 &";
    if !suffix_ok {
        return false;
    }
    is_standalone_pdd_invocation(prefix)
}

/// Upgrades any existing standalone PDD Herdr `SessionStart` hook entries in-memory inside the
/// private runtime overlay so older personal hooks always enforce the current ancestry
/// check without modifying personal `hooks.json` or touching custom user commands.
/// Returns the first upgraded group index.
pub(super) fn upgrade_existing_herdr_hooks(settings: &mut Value, agent: &str) -> Option<usize> {
    let command = hook_command(agent)?;
    let groups = settings
        .get_mut("hooks")?
        .get_mut("SessionStart")?
        .as_array_mut()?;
    let mut first_index = None;
    for (idx, group) in groups.iter_mut().enumerate() {
        let Some(items) = group.get_mut("hooks").and_then(Value::as_array_mut) else {
            continue;
        };
        for item in items.iter_mut() {
            let is_herdr = item
                .get("command")
                .and_then(Value::as_str)
                .is_some_and(is_standalone_pdd_herdr_hook);
            if is_herdr {
                if let Some(obj) = item.as_object_mut() {
                    obj.insert("command".to_string(), Value::String(command.clone()));
                    if first_index.is_none() {
                        first_index = Some(idx);
                    }
                }
            }
        }
    }
    first_index
}

#[cfg(unix)]
fn comm_basename(raw: &str) -> String {
    let trimmed = raw.trim().trim_start_matches('-');
    std::path::Path::new(trimmed)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(trimmed)
        .to_ascii_lowercase()
}

#[cfg(unix)]
fn is_shell_comm(base: &str) -> bool {
    matches!(
        base,
        "sh" | "dash" | "bash" | "zsh" | "fish" | "ksh" | "csh" | "tcsh" | "pwsh"
    )
}

#[cfg(unix)]
fn is_runtime_shim_comm(base: &str) -> bool {
    matches!(base, "node" | "nodejs" | "bun" | "deno")
}

#[cfg(unix)]
fn owner_latch_path(
    env: &BTreeMap<String, String>,
    wrapper_pid: u32,
) -> Option<std::path::PathBuf> {
    let codex_home = super::session::get_env_key(env, "CODEX_HOME")
        .map(str::trim)
        .filter(|s| !s.is_empty())?;
    let pids_dir = std::path::Path::new(codex_home).join("pids");
    let meta = std::fs::symlink_metadata(&pids_dir).ok()?;
    if meta.file_type().is_symlink() || !meta.file_type().is_dir() {
        return None;
    }
    Some(pids_dir.join(format!("{wrapper_pid}.herdr-owner")))
}

#[cfg(unix)]
fn read_owner_latch(path: &std::path::Path) -> Option<u32> {
    let meta = std::fs::symlink_metadata(path).ok()?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() || meta.len() > 64 {
        return None;
    }
    std::fs::read_to_string(path)
        .ok()?
        .trim()
        .parse::<u32>()
        .ok()
}

#[cfg(unix)]
fn claim_owner_latch(path: &std::path::Path, caller_pid: u32) -> bool {
    use std::fs::OpenOptions;
    use std::io::Write;
    use std::os::unix::fs::OpenOptionsExt;

    let Some(parent) = path.parent() else {
        return false;
    };
    // Serialize latch claim and stale-owner recovery across concurrent hook processes using an
    // advisory flock on the `pids/` directory itself (no extra lock file left in `pids/`).
    let Ok(dir_lock) = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(parent)
    else {
        return false;
    };
    if dir_lock.lock().is_err() {
        return false;
    }
    struct DirLockGuard(std::fs::File);
    impl Drop for DirLockGuard {
        fn drop(&mut self) {
            let _ = self.0.unlock();
        }
    }
    let _dir_lock = DirLockGuard(dir_lock);
    let tmp = parent.join(format!(
        ".herdr-owner-{caller_pid}-{}.tmp",
        uuid::Uuid::new_v4().simple()
    ));
    let write_res = (|| -> io::Result<()> {
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(libc::O_NOFOLLOW)
            .open(&tmp)?;
        f.write_all(format!("{caller_pid}\n").as_bytes())?;
        f.flush()
    })();
    if write_res.is_err() {
        let _ = std::fs::remove_file(&tmp);
        return false;
    }

    let mut claimed = false;
    for _ in 0..2 {
        match std::fs::hard_link(&tmp, path) {
            Ok(()) => {
                claimed = true;
                break;
            }
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
                if let Some(existing) = read_owner_latch(path) {
                    if existing == caller_pid {
                        claimed = true;
                        break;
                    }
                    if super::session::default_is_pid_alive(existing) {
                        break;
                    }
                    let _ = std::fs::remove_file(path);
                    continue;
                }
                break;
            }
            Err(_) => break,
        }
    }
    let _ = std::fs::remove_file(&tmp);
    claimed
}

#[cfg(unix)]
fn hook_ancestry_structurally_valid(
    entries: &[(u32, &str)],
    caller_pid: u32,
    wrapper_pid: u32,
    agent: &str,
) -> bool {
    if entries.len() < 2
        || entries[0].0 != caller_pid
        || entries.last() != Some(&(wrapper_pid, "@wrapper"))
    {
        return false;
    }
    let intermediates = &entries[1..entries.len() - 1];
    if intermediates.is_empty() {
        return true;
    }
    let caller_base = comm_basename(entries[0].1);
    let agent_lower = agent.to_ascii_lowercase();
    let last_idx = intermediates.len() - 1;
    let inter_bases: Vec<String> = intermediates
        .iter()
        .map(|(_, c)| comm_basename(c))
        .collect();
    for (idx, base) in inter_bases.iter().enumerate() {
        if base.is_empty() {
            return false;
        }
        // A shell below depth 1 (`wrapper -> agent -> sh -> nested`) is never a launcher shim,
        // whereas depth 1 (`idx == last_idx`, immediate child of wrapper) may be a wrapper script.
        if idx < last_idx && is_shell_comm(base) {
            return false;
        }
        // Allow Volta-style symlink shims (`wrapper -> codex(volta-shim) -> node -> codex`) ONLY
        // at depth 1 (`idx == last_idx`) when every intermediate strictly beneath it is a JS
        // runtime shim (`node`/`nodejs`/`bun`/`deno`).
        let is_volta_shim_at_depth1 = idx == last_idx
            && !inter_bases[..idx].is_empty()
            && inter_bases[..idx]
                .iter()
                .all(|below| is_runtime_shim_comm(below));
        if is_volta_shim_at_depth1 {
            continue;
        }
        if !caller_base.is_empty() && base == &caller_base {
            return false;
        }
        if base.contains(&agent_lower) {
            // Allow an explicit non-exec launcher wrapper/shim at depth 1 (immediate child of
            // wrapper, e.g., `codex-wrapper`, `codex-shim`, or Linux 15-byte truncated
            // `codex-wrapper.s`), while rejecting `codex` / nested agents.
            let is_explicit_wrapper_at_depth1 =
                idx == last_idx && (base.contains("wrapper") || base.contains("shim"));
            if !is_explicit_wrapper_at_depth1 {
                return false;
            }
        }
    }
    true
}

#[cfg(unix)]
fn hook_caller_authorized(env: &BTreeMap<String, String>, agent: &str) -> bool {
    let Some(raw_wrapper_pid) = super::session::get_env_key(env, WRAPPER_PID_ENV) else {
        return true;
    };
    let Ok(wrapper_pid) = raw_wrapper_pid.trim().parse::<u32>() else {
        return false;
    };
    if wrapper_pid == 0 {
        return false;
    }
    let Some(caller_pid) = env
        .get(HOOK_CALLER_PID_ENV)
        .and_then(|v| v.trim().parse::<u32>().ok())
        .filter(|&p| p > 0)
    else {
        return false;
    };
    let Some(raw_ancestors) = env.get(HOOK_ANCESTORS_ENV).map(String::as_str) else {
        return false;
    };
    let mut entries: Vec<(u32, &str)> = Vec::new();
    for part in raw_ancestors.split('|') {
        let Some((pid_str, comm)) = part.split_once(':') else {
            return false;
        };
        let Ok(pid) = pid_str.trim().parse::<u32>() else {
            return false;
        };
        entries.push((pid, comm));
    }
    if entries.len() < 2
        || entries[0].0 != caller_pid
        || entries.last() != Some(&(wrapper_pid, "@wrapper"))
    {
        return false;
    }

    let latch_path = if agent == "codex" {
        let Some(path) = owner_latch_path(env, wrapper_pid) else {
            return false;
        };
        Some(path)
    } else {
        None
    };
    if let Some(ref path) = latch_path {
        if let Some(existing_owner) = read_owner_latch(path) {
            if existing_owner == caller_pid {
                return true;
            }
            if super::session::default_is_pid_alive(existing_owner) {
                return false;
            }
        }
    }

    if !hook_ancestry_structurally_valid(&entries, caller_pid, wrapper_pid, agent) {
        return false;
    }

    if let Some(ref path) = latch_path {
        return claim_owner_latch(path, caller_pid);
    }
    true
}

#[cfg(not(unix))]
fn hook_caller_authorized(_env: &BTreeMap<String, String>, _agent: &str) -> bool {
    true
}

pub(super) fn handle_hook(args: &[String], env: &BTreeMap<String, String>, agent: &str) -> bool {
    if args != [HOOK] {
        return false;
    }
    if super::session::get_env_key(env, "HERDR_PDD_WRAPPER") != Some(agent) {
        return true;
    }
    if !hook_caller_authorized(env, agent) {
        return true;
    }
    if let Some(pane) = Pane::from_env(env) {
        if let Ok(event) = serde_json::from_reader::<_, Value>(io::stdin().take(1024 * 1024)) {
            if let Some(line) = event["session_id"]
                .as_str()
                .and_then(|id| request(&pane, agent, id))
            {
                send(pane.socket, &line);
            }
        }
    }
    true
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::net::UnixListener;
    use std::time::Instant;

    const PENDING: &str = r#"{"error":{"code":"resume_not_accepted"}}"#;

    fn exchanges(replies: &[&str]) -> Vec<String> {
        let dir = tempfile::tempdir().unwrap();
        let socket = dir.path().join("pane.sock");
        let listener = UnixListener::bind(&socket).unwrap();
        listener.set_nonblocking(true).unwrap();
        let pane = Pane {
            socket: socket.to_str().unwrap(),
            id: "pane-1",
        };
        let line = request(&pane, "claude", "claude-42").unwrap();
        let start = Instant::now();
        let client = std::thread::spawn(move || send(socket.to_str().unwrap(), &line));
        let mut lines = Vec::new();
        while !client.is_finished() {
            assert!(start.elapsed() < Duration::from_secs(8));
            match listener.accept() {
                Ok((mut stream, _)) => {
                    stream
                        .set_read_timeout(Some(Duration::from_secs(1)))
                        .unwrap();
                    let mut line = String::new();
                    BufReader::new(&stream).read_line(&mut line).unwrap();
                    assert!(line.ends_with('\n'));
                    assert!(start.elapsed() >= Duration::from_millis(500) * lines.len() as u32);
                    writeln!(stream, "{}", replies[lines.len()]).unwrap();
                    lines.push(line);
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    std::thread::sleep(Duration::from_millis(5))
                }
                Err(e) => panic!("{e}"),
            }
        }
        client.join().unwrap();
        assert_eq!(lines.len(), replies.len());
        lines
    }

    #[test]
    fn wire_format_and_detection_retry_keep_one_sequence() {
        let lines = exchanges(&[PENDING, r#"{"result":{}}"#]);
        assert_eq!(lines[0], lines[1]);
        let message: Value = serde_json::from_str(&lines[0]).unwrap();
        let seq = message["params"]["seq"].as_u64().unwrap();
        assert!(seq > 1_000_000_000_000_000_000);
        assert_eq!(
            message,
            json!({
                "id": format!("pdd:claude:{seq}"), "method":"pane.report_agent_session",
                "params":{"pane_id":"pane-1","source":"pdd:claude","agent":"claude","seq":seq,
                    "resume_argv":["pdd","claude","--resume","claude-42"]}
            })
        );
    }

    #[test]
    fn stops_after_six_rejections() {
        exchanges(&[PENDING; 6]);
    }

    #[test]
    fn missing_socket_invalid_reply_and_other_errors_end_silently() {
        let dir = tempfile::tempdir().unwrap();
        send(dir.path().join("absent").to_str().unwrap(), "{}\n");
        for reply in [
            "invalid",
            r#"{"error":{"code":"other","message":"resume_not_accepted"}}"#,
            r#"{"result":"resume_not_accepted"}"#,
        ] {
            exchanges(&[reply]);
        }
    }

    #[test]
    fn append_hook_walks_ancestry_for_shims_wrappers_and_blocks_nested_children() {
        let mut settings = json!({});
        append_hook(&mut settings, "codex").unwrap();
        let cmd = settings["hooks"]["SessionStart"][0]["hooks"][0]["command"]
            .as_str()
            .unwrap();
        assert!(
            cmd.contains(HOOK_CALLER_PID_ENV)
                && cmd.contains(HOOK_ANCESTORS_ENV)
                && cmd.contains("/proc/$_p/stat")
                && cmd.contains("ps -o ppid="),
            "hook command must snapshot bounded ancestry via /proc with ps fallback: {cmd}"
        );

        let latch_root = tempfile::tempdir().unwrap();
        let latch_seq = std::cell::Cell::new(0u32);
        let mk = |caller: &str, ancestors: &str| {
            let n = latch_seq.get();
            latch_seq.set(n + 1);
            let codex_home = latch_root.path().join(format!("case-{n}"));
            std::fs::create_dir_all(codex_home.join("pids")).unwrap();
            BTreeMap::from([
                (
                    "CODEX_HOME".to_string(),
                    codex_home.to_string_lossy().into_owned(),
                ),
                (WRAPPER_PID_ENV.to_string(), "100".to_string()),
                (HOOK_CALLER_PID_ENV.to_string(), caller.to_string()),
                (HOOK_ANCESTORS_ENV.to_string(), ancestors.to_string()),
            ])
        };

        // 1. Direct child of wrapper (`wrapper -> codex`) -> authorized
        assert!(hook_caller_authorized(
            &mk("200", "200:codex|100:@wrapper"),
            "codex"
        ));

        // 2. npm/node shim (`wrapper -> node -> codex-linux-arm64`) -> authorized
        assert!(hook_caller_authorized(
            &mk(
                "300",
                "300:codex-linux-arm64|200:/usr/bin/node|100:@wrapper"
            ),
            "codex"
        ));

        // 3. Volta symlink shim (`wrapper -> codex -> node -> codex` AND `codex-linux-arm64`) -> authorized
        assert!(hook_caller_authorized(
            &mk("400", "400:codex|300:node|200:codex|100:@wrapper"),
            "codex"
        ));
        assert!(hook_caller_authorized(
            &mk(
                "400",
                "400:codex-linux-arm64|300:node|200:codex|100:@wrapper"
            ),
            "codex"
        ));

        // 4. Non-exec PDD_CODEX_BIN wrapper scripts (`provider`, `/bin/sh`, `codex-wrapper`) -> authorized
        assert!(hook_caller_authorized(
            &mk("300", "300:codex|200:provider|100:@wrapper"),
            "codex"
        ));
        assert!(hook_caller_authorized(
            &mk("300", "300:codex|200:codex-wrapper|100:@wrapper"),
            "codex"
        ));
        assert!(hook_caller_authorized(
            &mk("300", "300:codex|200:/bin/sh|100:@wrapper"),
            "codex"
        ));

        // 5. Direct nested stock codex (`wrapper -> codex -> codex-exec`) -> suppressed
        assert!(!hook_caller_authorized(
            &mk("300", "300:codex-exec|200:codex-linux-arm64|100:@wrapper"),
            "codex"
        ));

        // 6. Nested stock codex via shell (`wrapper -> codex -> sh -> codex`) -> suppressed
        assert!(!hook_caller_authorized(
            &mk("400", "400:codex|300:bash|200:codex|100:@wrapper"),
            "codex"
        ));

        // 7. Generically named binary spawning itself OR spawning shell -> nested -> suppressed
        assert!(!hook_caller_authorized(
            &mk("300", "300:my-tool|200:my-tool|100:@wrapper"),
            "codex"
        ));
        assert!(!hook_caller_authorized(
            &mk("400", "400:codex|300:sh|200:my-tool|100:@wrapper"),
            "codex"
        ));

        // 8. Orphaned / exceeded 8-hop chain without @wrapper -> suppressed
        assert!(!hook_caller_authorized(
            &mk("300", "300:codex|200:node"),
            "codex"
        ));

        // 9. Missing/malformed metadata when wrapper PID is set -> fail closed
        let missing = BTreeMap::from([(WRAPPER_PID_ENV.to_string(), "100".to_string())]);
        assert!(!hook_caller_authorized(&missing, "codex"));

        // 10. Owner latch: first live caller claims ownership, repeat from same PID succeeds,
        //     different PID while owner is alive is rejected even with a clean ancestor chain!
        let tmp = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(tmp.path().join("pids")).unwrap();
        let my_pid = std::process::id();
        let mut first = mk(
            &my_pid.to_string(),
            &format!("{my_pid}:my-agent|100:@wrapper"),
        );
        first.insert(
            "CODEX_HOME".to_string(),
            tmp.path().to_string_lossy().into_owned(),
        );
        assert!(hook_caller_authorized(&first, "codex"));
        // Repeat `/clear` from same interactive PID -> still allowed
        assert!(hook_caller_authorized(&first, "codex"));
        // Nested child PID while owner (`my_pid`) is alive -> blocked deterministically!
        let mut nested = mk(
            "999999",
            &format!("999999:codex|{my_pid}:my-agent|100:@wrapper"),
        );
        nested.insert(
            "CODEX_HOME".to_string(),
            tmp.path().to_string_lossy().into_owned(),
        );
        assert!(!hook_caller_authorized(&nested, "codex"));

        // 11. Upgrading legacy personal hook in-memory preserves personal AND diagnostic/compound
        //     user hooks mentioning `--pdd-herdr-session-start`, upgrading ONLY standalone PDD hooks.
        let mut legacy = json!({
            "hooks": {
                "SessionStart": [
                    {"hooks": [{"type": "command", "command": "echo debug --pdd-herdr-session-start"}]},
                    {"hooks": [{"type": "command", "command": "my-tool && '/old/pdd' codex --pdd-herdr-session-start &"}]},
                    {"hooks": [{"type": "command", "command": "exec 3<&0; my-audit; '/old/pdd' codex --pdd-herdr-session-start <&3 >/dev/null 2>&1 &"}]},
                    {"hooks": [{"type": "command", "command": "exec 3<&0; '/old/pdd' codex --pdd-herdr-session-start <&3 >/dev/null 2>&1 &"}]},
                    {"hooks": [{"type": "command", "command": "'/old/pdd' codex --pdd-herdr-session-start &"}]}
                ]
            }
        });
        assert_eq!(upgrade_existing_herdr_hooks(&mut legacy, "codex"), Some(3));
        assert_eq!(
            legacy["hooks"]["SessionStart"][0]["hooks"][0]["command"],
            "echo debug --pdd-herdr-session-start"
        );
        assert_eq!(
            legacy["hooks"]["SessionStart"][1]["hooks"][0]["command"],
            "my-tool && '/old/pdd' codex --pdd-herdr-session-start &"
        );
        assert_eq!(
            legacy["hooks"]["SessionStart"][2]["hooks"][0]["command"],
            "exec 3<&0; my-audit; '/old/pdd' codex --pdd-herdr-session-start <&3 >/dev/null 2>&1 &"
        );
        assert!(legacy["hooks"]["SessionStart"][3]["hooks"][0]["command"]
            .as_str()
            .unwrap()
            .contains(HOOK_ANCESTORS_ENV));
        assert!(legacy["hooks"]["SessionStart"][4]["hooks"][0]["command"]
            .as_str()
            .unwrap()
            .contains(HOOK_ANCESTORS_ENV));

        // 11b. Linux 15-byte comm-truncated launcher wrapper (`codex-wrapper.sh` -> `codex-wrapper.s`)
        // is authorized at depth 1, while a nested codex running through node beneath it is rejected.
        assert!(hook_caller_authorized(
            &mk("300", "300:codex|200:codex-wrapper.s|100:@wrapper"),
            "codex"
        ));
        assert!(
            !hook_caller_authorized(
                &mk(
                    "500",
                    "500:codex|400:node|300:codex|200:codex-wrapper.s|100:@wrapper"
                ),
                "codex"
            ),
            "nested codex via node under codex-wrapper.s -> codex must be rejected"
        );

        // 12. Owner latch fails closed end-to-end through `hook_caller_authorized` when
        // CODEX_HOME is missing, CODEX_HOME/pids is missing, or CODEX_HOME/pids is a symlink.
        let no_codex_home = BTreeMap::from([
            (WRAPPER_PID_ENV.to_string(), "100".to_string()),
            (HOOK_CALLER_PID_ENV.to_string(), "200".to_string()),
            (
                HOOK_ANCESTORS_ENV.to_string(),
                "200:codex|100:@wrapper".to_string(),
            ),
        ]);
        assert!(
            !hook_caller_authorized(&no_codex_home, "codex"),
            "missing CODEX_HOME must fail closed for PID-enforced Codex hooks"
        );
        let missing_pids_dir = tempfile::tempdir().unwrap();
        let mut missing_pids_env = no_codex_home.clone();
        missing_pids_env.insert(
            "CODEX_HOME".to_string(),
            missing_pids_dir.path().to_string_lossy().into_owned(),
        );
        assert!(
            !hook_caller_authorized(&missing_pids_env, "codex"),
            "missing CODEX_HOME/pids must fail closed"
        );
        let real_pids_target = tempfile::tempdir().unwrap();
        std::os::unix::fs::symlink(
            real_pids_target.path(),
            missing_pids_dir.path().join("pids"),
        )
        .unwrap();
        assert!(
            !hook_caller_authorized(&missing_pids_env, "codex"),
            "symlinked CODEX_HOME/pids must fail closed"
        );
        assert!(!claim_owner_latch(
            std::path::Path::new("/nonexistent-pdd-dir-never-exists/100.herdr-owner"),
            200
        ));
    }

    #[test]
    fn generated_hook_shell_snippet_executes_cleanly_in_sh_and_zsh() {
        let mut settings = json!({});
        append_hook(&mut settings, "codex").unwrap();
        let cmd = settings["hooks"]["SessionStart"][0]["hooks"][0]["command"]
            .as_str()
            .unwrap();
        // Extract the synchronous ancestor-walk preamble before the backgrounded exe invocation
        let preamble_end = cmd.find(HOOK_CALLER_PID_ENV).unwrap();
        let preamble = &cmd[..preamble_end];
        let my_pid = std::process::id();
        let probe_script = format!("{preamble} printf '%s\\n%s\\n' \"$PPID\" \"$_a\"");
        let mut shells = vec!["/bin/sh".to_string()];
        if let Ok(out) = std::process::Command::new("sh")
            .args(["-c", "command -v zsh"])
            .output()
        {
            if out.status.success() {
                let z = String::from_utf8_lossy(&out.stdout).trim().to_string();
                if !z.is_empty() {
                    shells.push(z);
                }
            }
        }
        // Run inside an intermediate child shell (`my_pid` -> child `sh` -> hook `$sh`) so
        // `my_pid` is the grandparent (`_pp` of `$PPID`), verifying the `@wrapper` terminator!
        for sh in shells {
            let out = std::process::Command::new("/bin/sh")
                .args([
                    "-c",
                    r#""$1" -c "$2"; rc=$?; exit "$rc""#,
                    "_",
                    &sh,
                    &probe_script,
                ])
                .env(WRAPPER_PID_ENV, my_pid.to_string())
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "{sh} failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let stdout = String::from_utf8_lossy(&out.stdout);
            let lines: Vec<&str> = stdout.lines().collect();
            assert_eq!(lines.len(), 2, "{sh} unexpected output: {stdout:?}");
            let caller_pid: u32 = lines[0].trim().parse().unwrap();
            assert!(
                caller_pid > 0 && caller_pid != my_pid,
                "{sh} child PPID mismatch"
            );
            assert!(
                lines[1].starts_with(&format!("{caller_pid}:")),
                "{sh} ancestors must start with caller pid: {}",
                lines[1]
            );
            assert!(
                lines[1].ends_with(&format!("|{my_pid}:@wrapper")),
                "{sh} ancestors must capture @wrapper terminator: {}",
                lines[1]
            );
        }
    }
}
