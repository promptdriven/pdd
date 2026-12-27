// Prompt: prompts/cli/pdd-codex.prompt.md

//! Stable `CODEX_HOME` hygiene: deterministic pinned slots, the stable Herdr hooks overlay,
//! and dead-PID garbage collection of abandoned login folders.

use super::*;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RuntimeEntrySnapshot {
    pub name: String,
    pub kind: String,
    #[serde(default)]
    pub lock_only_children: Option<bool>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AbandonedDirSnapshot {
    pub name: String,
    pub is_symlink: bool,
    pub owned_by_uid: bool,
    pub has_live_pid: bool,
    pub has_dead_pid: bool,
    pub mtime_unix_s: i64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlanCodexRuntimeHomeHygieneInput {
    pub is_herdr_pane: bool,
    pub is_pinned: bool,
    #[serde(default)]
    pub preferred_label: Option<String>,
    #[serde(default)]
    pub existing_runtime_entries: Vec<RuntimeEntrySnapshot>,
    pub daemon_socket_exists: bool,
    #[serde(default)]
    pub live_daemon_pids: Vec<u32>,
    #[serde(default)]
    pub abandoned_dirs: Vec<AbandonedDirSnapshot>,
    pub now_unix_s: i64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlanCodexRuntimeHomeHygieneOutput {
    pub codex_home_kind: String,
    pub creates_random_tempdir: bool,
    pub preserve_sessions_on_exit: bool,
    pub hooks_mode: String,
    pub replace_with_symlink: Vec<String>,
    pub merge_then_symlink: Vec<String>,
    pub keep_isolated: Vec<String>,
    pub should_spawn_daemon_stop: bool,
    pub gc_remove_dirs: Vec<String>,
}

pub fn plan_codex_runtime_home_hygiene(
    input: &PlanCodexRuntimeHomeHygieneInput,
) -> PlanCodexRuntimeHomeHygieneOutput {
    let codex_home_kind = if input.is_pinned {
        "pinned_slot"
    } else {
        "shared_runtime"
    };
    let hooks_mode = if input.is_herdr_pane {
        "stable_runtime_overlay"
    } else {
        "symlink_user_hooks"
    };

    let mut replace_with_symlink = Vec::new();
    let mut merge_then_symlink = Vec::new();
    let mut keep_isolated = Vec::new();

    for entry in &input.existing_runtime_entries {
        if entry.kind == "symlink" {
            continue;
        }
        let lower = entry.name.to_ascii_lowercase();
        if entry.kind == "file" {
            if matches!(
                lower.as_str(),
                "session_index.jsonl.lock"
                    | "slash_command_usage.lock"
                    | "installation_id"
                    | "version.json"
                    | "chrome-native-hosts-v2.json"
            ) {
                replace_with_symlink.push(entry.name.clone());
                continue;
            }
            if lower == "slash_command_usage.json" {
                merge_then_symlink.push(entry.name.clone());
                continue;
            }
        } else if entry.kind == "dir" && lower == "mcp-oauth-locks" {
            if entry.lock_only_children == Some(true) {
                replace_with_symlink.push(entry.name.clone());
            } else {
                keep_isolated.push(entry.name.clone());
            }
            continue;
        }

        if lower.starts_with("auth.json")
            || lower.starts_with("config.toml")
            || matches!(
                lower.as_str(),
                "auth.lock"
                    | "models_cache.json"
                    | "app-server-daemon"
                    | "app-server-control"
                    | "ipc"
                    | "tmp"
                    | ".tmp"
                    | "log"
            )
            || lower.ends_with(".sqlite")
            || lower.ends_with(".sqlite-wal")
            || lower.ends_with(".sqlite-shm")
        {
            keep_isolated.push(entry.name.clone());
        }
    }

    let should_spawn_daemon_stop =
        input.daemon_socket_exists || input.live_daemon_pids.iter().any(|&p| p > 0);

    let mut gc_remove_dirs = Vec::new();
    for dir in &input.abandoned_dirs {
        if dir.is_symlink || !dir.owned_by_uid || dir.has_live_pid {
            continue;
        }
        if dir.name.starts_with("pdd-codex-pin-") {
            continue;
        }
        let age_s = input.now_unix_s.saturating_sub(dir.mtime_unix_s);
        // Legacy `pane-*` homes may still back history rows; only the rollout
        // repair sweep may dispose of them.
        let eligible = if dir.name.starts_with("pdd-codex-login-") {
            dir.has_dead_pid || age_s >= ABANDONED_LOGIN_GC_AGE_SECS
        } else {
            false
        };
        if eligible {
            gc_remove_dirs.push(dir.name.clone());
        }
    }

    PlanCodexRuntimeHomeHygieneOutput {
        codex_home_kind: codex_home_kind.to_string(),
        creates_random_tempdir: false,
        preserve_sessions_on_exit: true,
        hooks_mode: hooks_mode.to_string(),
        replace_with_symlink,
        merge_then_symlink,
        keep_isolated,
        should_spawn_daemon_stop,
        gc_remove_dirs,
    }
}

fn inspect_abandoned_dir_pids(dir: &Path, uid: u32) -> (bool, bool) {
    let mut has_live = false;
    let mut has_dead = false;
    if let Some(meta) = read_safe_json_regular_file(&dir.join("lease.json"), Some(uid)) {
        if let Some(pid) = meta
            .get("pid")
            .and_then(Value::as_u64)
            .and_then(|p| u32::try_from(p).ok())
            .filter(|&p| p > 0)
        {
            if default_is_pid_alive(pid) {
                has_live = true;
            } else {
                has_dead = true;
            }
        }
    }
    let pids_dir = dir.join("pids");
    if fs::symlink_metadata(&pids_dir)
        .is_ok_and(|m| !m.file_type().is_symlink() && m.file_type().is_dir())
    {
        if let Ok(entries) = fs::read_dir(&pids_dir) {
            for ent in entries.flatten() {
                if let Ok(pid) = ent.file_name().to_string_lossy().parse::<u32>() {
                    if pid > 0 {
                        if default_is_pid_alive(pid) {
                            has_live = true;
                        } else {
                            has_dead = true;
                        }
                    }
                }
            }
        }
    }
    (has_live, has_dead)
}

pub fn gc_abandoned_codex_runtime_dirs(
    runtime_root: &Path,
    uid: u32,
    now_unix_s: i64,
) -> Vec<String> {
    let Ok(root_meta) = fs::symlink_metadata(runtime_root) else {
        return Vec::new();
    };
    if root_meta.file_type().is_symlink()
        || !root_meta.file_type().is_dir()
        || metadata_uid(&root_meta) != uid
    {
        return Vec::new();
    }
    let Ok(entries) = fs::read_dir(runtime_root) else {
        return Vec::new();
    };
    let mut snapshots = Vec::new();
    let mut paths_by_name = BTreeMap::new();
    for ent in entries.flatten() {
        let name = ent.file_name().to_string_lossy().into_owned();
        if !name.starts_with("pdd-codex-login-") {
            continue;
        }
        let path = ent.path();
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        let is_symlink = meta.file_type().is_symlink();
        if !is_symlink && !meta.file_type().is_dir() {
            continue;
        }
        let owned_by_uid = metadata_uid(&meta) == uid;
        let mtime_unix_s = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map(|d| d.as_secs() as i64)
            .unwrap_or(now_unix_s);
        let (has_live_pid, has_dead_pid) = if !is_symlink && owned_by_uid {
            inspect_abandoned_dir_pids(&path, uid)
        } else {
            (false, false)
        };
        snapshots.push(AbandonedDirSnapshot {
            name: name.clone(),
            is_symlink,
            owned_by_uid,
            has_live_pid,
            has_dead_pid,
            mtime_unix_s,
        });
        paths_by_name.insert(name, path);
    }

    let plan = plan_codex_runtime_home_hygiene(&PlanCodexRuntimeHomeHygieneInput {
        is_herdr_pane: false,
        is_pinned: false,
        preferred_label: None,
        existing_runtime_entries: Vec::new(),
        daemon_socket_exists: false,
        live_daemon_pids: Vec::new(),
        abandoned_dirs: snapshots,
        now_unix_s,
    });

    let mut removed = Vec::new();
    for name in plan.gc_remove_dirs {
        if let Some(path) = paths_by_name.get(&name) {
            if fs::symlink_metadata(path).is_ok_and(|m| {
                !m.file_type().is_symlink() && m.file_type().is_dir() && metadata_uid(&m) == uid
            }) && fs::remove_dir_all(path).is_ok()
            {
                removed.push(name);
            }
        }
    }
    removed
}

pub(super) fn has_live_herdr_holder(
    pids_dir: &Path,
    live_pids: &[u32],
    exclude_pid: Option<u32>,
    uid: Option<u32>,
) -> bool {
    live_pids.iter().any(|&p| {
        exclude_pid != Some(p)
            && read_safe_json_regular_file(&pids_dir.join(p.to_string()), uid)
                .and_then(|meta| meta.get("herdr").and_then(Value::as_bool))
                == Some(true)
    })
}

fn hooks_already_contain_herdr(settings: &Value) -> bool {
    settings
        .get("hooks")
        .and_then(|h| h.get("SessionStart"))
        .and_then(Value::as_array)
        .is_some_and(|groups| {
            groups.iter().any(|g| {
                g.get("hooks")
                    .and_then(Value::as_array)
                    .is_some_and(|items| {
                        items.iter().any(|item| {
                            item.get("command").and_then(Value::as_str).is_some_and(
                                crate::wrappers::herdr_socket::is_standalone_pdd_herdr_hook,
                            )
                        })
                    })
            })
        })
}

pub(in crate::wrappers) fn record_codex_herdr_pane(session: &CodexRuntimeSession, pane_id: &str) {
    let pane = pane_id.trim();
    if pane.is_empty() {
        return;
    }
    let runtime = session.runtime_dir();
    let _ = with_codex_runtime_lock(runtime, || {
        let pids_dir = runtime.join("pids");
        write_codex_pid_record_with_herdr(
            &pids_dir,
            session.pid(),
            now_epoch_ms(),
            session.lease_id(),
            false,
            Some(pane),
        )
    });
}

pub(in crate::wrappers) fn activate_stable_herdr_hooks(
    session: &CodexRuntimeSession,
    pane_id: Option<&str>,
) -> bool {
    let uid = current_uid();
    let runtime = session.runtime_dir();
    let user_hooks = session.user_codex_home().join("hooks.json");
    let runtime_hooks = runtime.join("hooks.json");
    with_codex_runtime_lock(runtime, || {
        let pids_dir = runtime.join("pids");
        let installed = (|| -> bool {
            let mut settings = match fs::read(&user_hooks) {
                Ok(bytes) => match serde_json::from_slice::<Value>(&bytes) {
                    Ok(v) => v,
                    Err(_) => return false,
                },
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => json!({}),
                Err(_) => return false,
            };
            let injected_index = if hooks_already_contain_herdr(&settings) {
                // Upgrade any existing PDD Herdr hook in-memory inside the private runtime
                // overlay (never mutating personal hooks.json) so wrapper-PID ancestry
                // enforcement is always active.
                let Some(idx) = crate::wrappers::herdr_socket::upgrade_existing_herdr_hooks(
                    &mut settings,
                    "codex",
                ) else {
                    return false;
                };
                Some(idx)
            } else {
                let index = settings
                    .pointer("/hooks/SessionStart")
                    .and_then(Value::as_array)
                    .map_or(0, Vec::len);
                if crate::wrappers::herdr_socket::append_hook(&mut settings, "codex").is_none() {
                    return false;
                }
                Some(index)
            };
            // Replace the mirror symlink itself atomically. Never write through it to personal hooks.
            if write_atomic_private(
                &runtime_hooks,
                settings.to_string().as_bytes(),
                0o700,
                0o600,
            )
            .is_err()
            {
                return false;
            }
            // Record the injected/upgraded hook group so writeback strips only its approval.
            let marker = runtime.join(STABLE_HERDR_HOOK_MARKER_FILE);
            if let Some(index) = injected_index {
                if write_atomic_private(&marker, format!("{index}\n").as_bytes(), 0o700, 0o600)
                    .is_err()
                {
                    let live_pids = sweep_live_pids(&pids_dir, false, &default_is_pid_alive);
                    if !has_live_herdr_holder(&pids_dir, &live_pids, Some(session.pid()), Some(uid))
                    {
                        restore_hooks_symlink_unlocked(session.user_codex_home(), runtime);
                    }
                    return false;
                }
            }
            true
        })();
        // Always record `herdr_pane_id` for `pdd accounts whoami` even if hook injection
        // failed (e.g., malformed personal `hooks.json`), keeping `herdr` accurate. If recording
        // `herdr: true` after installing the overlay fails, roll back the overlay only when no
        // other live Herdr holder exists in this shared runtime.
        let mut active = installed;
        if (installed || pane_id.is_some())
            && write_codex_pid_record_with_herdr(
                &pids_dir,
                session.pid(),
                now_epoch_ms(),
                session.lease_id(),
                installed,
                pane_id,
            )
            .is_err()
            && installed
        {
            let live_pids = sweep_live_pids(&pids_dir, false, &default_is_pid_alive);
            if !has_live_herdr_holder(&pids_dir, &live_pids, Some(session.pid()), Some(uid)) {
                restore_hooks_symlink_unlocked(session.user_codex_home(), runtime);
            }
            active = false;
        }
        Ok(active)
    })
    .unwrap_or(false)
}

pub(super) fn restore_hooks_symlink_unlocked(user_codex_home: &Path, runtime_dir: &Path) {
    unlink_quiet(&runtime_dir.join(STABLE_HERDR_HOOK_MARKER_FILE));
    let user_hooks = resolve_absolute(user_codex_home).join("hooks.json");
    let runtime_hooks = runtime_dir.join("hooks.json");
    let Ok(rt_meta) = fs::symlink_metadata(&runtime_hooks) else {
        return;
    };
    if rt_meta.file_type().is_symlink() || !rt_meta.file_type().is_file() {
        return;
    }
    if fs::symlink_metadata(&user_hooks).is_ok() {
        let unique = &Uuid::new_v4().simple().to_string()[..8];
        let tmp_link = PathBuf::from(format!(
            "{}.link-{}-{unique}",
            runtime_hooks.display(),
            std::process::id()
        ));
        if symlink(&user_hooks, &tmp_link).is_ok() {
            if fs::rename(&tmp_link, &runtime_hooks).is_ok() {
                return;
            }
            unlink_quiet(&tmp_link);
        }
        let _ = fs::remove_file(&runtime_hooks);
        let _ = symlink(&user_hooks, &runtime_hooks);
    } else {
        unlink_quiet(&runtime_hooks);
    }
}

pub(in crate::wrappers) fn deactivate_stable_herdr_hooks(session: &CodexRuntimeSession) {
    let uid = Some(current_uid());
    let runtime = session.runtime_dir();
    let user_home = session.user_codex_home();
    let my_pid = session.pid();
    let _ = with_codex_runtime_lock(runtime, || {
        let pids_dir = runtime.join("pids");
        unlink_quiet(&pids_dir.join(format!("{my_pid}.herdr-owner")));
        let live_pids = sweep_live_pids(&pids_dir, false, &default_is_pid_alive);
        if !has_live_herdr_holder(&pids_dir, &live_pids, Some(my_pid), uid) {
            restore_hooks_symlink_unlocked(user_home, runtime);
        }
        Ok(())
    });
}

pub(super) fn stable_pinned_slot_dir(root: &Path, uid: u32, preferred_label: &str) -> PathBuf {
    let normalized = preferred_label.trim().to_ascii_lowercase();
    let mut hasher = Sha256::new();
    hasher.update(normalized.as_bytes());
    let slot_hash = &format!("{:x}", hasher.finalize())[..12];
    let my_pid = std::process::id();

    for suffix in 0..32u32 {
        let name = if suffix == 0 {
            format!("pdd-codex-pin-{uid}-{slot_hash}")
        } else {
            format!("pdd-codex-pin-{uid}-{slot_hash}-{}", suffix + 1)
        };
        let candidate = root.join(name);
        let Ok(meta) = fs::symlink_metadata(&candidate) else {
            return candidate;
        };
        if meta.file_type().is_symlink() || !meta.file_type().is_dir() || metadata_uid(&meta) != uid
        {
            continue;
        }
        let lease_busy = read_safe_json_regular_file(&candidate.join("lease.json"), Some(uid))
            .and_then(|m| {
                m.get("pid")
                    .and_then(Value::as_u64)
                    .and_then(|p| u32::try_from(p).ok())
            })
            .is_some_and(|p| p > 0 && p != my_pid && default_is_pid_alive(p));
        if !lease_busy {
            return candidate;
        }
    }
    let unique = &Uuid::new_v4().simple().to_string()[..12];
    root.join(format!("pdd-codex-pin-{uid}-{slot_hash}-{unique}"))
}
