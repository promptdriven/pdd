// Prompt: prompts/cli/autopilot-watch-host.prompt.md

//! OS supervisor unit installation/removal (`systemd --user` / `launchd`),
//! self-upgrade binary detection, and 2-hour stall tracking.

use super::*;

pub(super) fn systemd_quote(val: &str) -> String {
    let escaped = val.replace('\\', "\\\\").replace('"', "\\\"");
    format!("\"{escaped}\"")
}

pub(super) fn install_supervisor(
    opts: &RunCliOptions<'_>,
    root: &Path,
    repo: &str,
    cfg: &WatchConfig,
) -> i32 {
    let slug = sanitize_slug(repo);
    let exe = match std::env::current_exe() {
        Ok(p) => p,
        Err(e) => return refuse(cfg.as_json, "exe_unavailable", &e.to_string(), 1),
    };
    let home = opts
        .env
        .get("HOME")
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("."));

    let mut watch_args: Vec<String> = Vec::new();
    if cfg.shadow {
        watch_args.push("--shadow".to_string());
    }
    if let Some(sp) = &cfg.shadow_prd {
        watch_args.push("--shadow-prd".to_string());
        watch_args.push(sp.to_string_lossy().into_owned());
    }
    if cfg.draft_only_cli {
        watch_args.push("--draft-only".to_string());
    }
    if let Some(mc) = cfg.max_concurrent_override {
        watch_args.push("--max-concurrent".to_string());
        watch_args.push(mc.to_string());
    }
    if cfg.interval_secs != DEFAULT_INTERVAL_SECS {
        watch_args.push("--interval".to_string());
        watch_args.push(cfg.interval_secs.to_string());
    }

    let preserved_envs: Vec<(&str, String)> = [
        "PATH",
        PROFILE_ENV,
        LOCAL_ONLY_ENV,
        "PDD_AUTOPILOT_USE_PDD_WRAPPERS",
        "PDD_STATE_DIR",
        "XDG_STATE_HOME",
        "XDG_CONFIG_HOME",
    ]
    .iter()
    .filter_map(|&k| {
        opts.env
            .get(k)
            .filter(|v| !v.is_empty())
            .map(|v| (k, v.clone()))
    })
    .collect();

    #[cfg(target_os = "macos")]
    {
        let label = format!("ai.promptdriven.autopilot.{slug}");
        let plist_path = home
            .join("Library/LaunchAgents")
            .join(format!("{label}.plist"));
        if let Some(p) = plist_path.parent() {
            let _ = fs::create_dir_all(p);
        }
        let mut arg_xml = format!(
            "    <string>{}</string>\n    <string>autopilot</string>\n    <string>watch</string>\n",
            exe.display()
        );
        for arg in &watch_args {
            arg_xml.push_str(&format!("    <string>{arg}</string>\n"));
        }
        let mut env_xml = String::new();
        for (k, v) in &preserved_envs {
            env_xml.push_str(&format!("    <key>{k}</key>\n    <string>{v}</string>\n"));
        }
        let plist = format!(
            r#"<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
  <key>Label</key>
  <string>{label}</string>
  <key>WorkingDirectory</key>
  <string>{}</string>
  <key>ProgramArguments</key>
  <array>
{arg_xml}  </array>
  <key>EnvironmentVariables</key>
  <dict>
{env_xml}  </dict>
  <key>KeepAlive</key>
  <true/>
  <key>AbandonProcessGroup</key>
  <true/>
</dict>
</plist>
"#,
            root.display()
        );
        if let Err(e) = fs::write(&plist_path, plist) {
            return refuse(cfg.as_json, "install_failed", &e.to_string(), 1);
        }
        if cfg.as_json {
            let payload = json!({
                "ok": true,
                "action": "install",
                "platform": "launchd",
                "unit_path": plist_path.to_string_lossy(),
                "repo": repo,
                "keep_alive": true,
                "abandon_process_group": true,
            });
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
        } else {
            let _ = write_stdout_epipe_safe(&format!(
                "Installed launchd agent: {}\nLoad with: launchctl load -w {}\n",
                plist_path.display(),
                plist_path.display()
            ));
        }
        return 0;
    }

    #[cfg(not(target_os = "macos"))]
    {
        let config_home = opts
            .env
            .get("XDG_CONFIG_HOME")
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| home.join(".config"));
        let unit_name = format!("pdd-autopilot-watch-{slug}.service");
        let unit_path = config_home.join("systemd/user").join(&unit_name);
        if let Some(p) = unit_path.parent() {
            let _ = fs::create_dir_all(p);
        }

        let user = opts
            .env
            .get("USER")
            .cloned()
            .unwrap_or_else(|| "ubuntu".to_string());
        let mut linger_cmd = Command::new("loginctl");
        linger_cmd.args(["show-user", &user, "-p", "Linger"]);
        for key in pdd_accounts::core::types::HERDR_PANE_ENV_KEYS {
            linger_cmd.env_remove(key);
        }
        let linger_enabled = linger_cmd
            .output()
            .ok()
            .is_some_and(|o| String::from_utf8_lossy(&o.stdout).contains("Linger=yes"));

        let mut env_lines = String::new();
        for (k, v) in &preserved_envs {
            env_lines.push_str(&format!(
                "Environment={}\n",
                systemd_quote(&format!("{k}={v}"))
            ));
        }
        let mut exec_parts = vec![
            systemd_quote(&exe.to_string_lossy()),
            "autopilot".to_string(),
            "watch".to_string(),
        ];
        for arg in &watch_args {
            exec_parts.push(systemd_quote(arg));
        }
        let exec_start = exec_parts.join(" ");

        let unit_body = format!(
            "[Unit]\n\
             Description=PDD Autopilot Watch ({repo})\n\
             After=network-online.target\n\
             \n\
             [Service]\n\
             Type=exec\n\
             WorkingDirectory={wd}\n\
             {env_lines}ExecStart={exec_start}\n\
             Restart=always\n\
             RestartSec=10\n\
             KillMode=process\n\
             OOMPolicy=continue\n\
             \n\
             [Install]\n\
             WantedBy=default.target\n",
            wd = root.display(),
        );
        if let Err(e) = fs::write(&unit_path, &unit_body) {
            return refuse(cfg.as_json, "install_failed", &e.to_string(), 1);
        }

        let skip_systemctl = opts
            .env
            .get("PDD_AUTOPILOT_SKIP_SYSTEMCTL")
            .is_some_and(|v| v == "1");
        let mut service_enabled = skip_systemctl;
        if !skip_systemctl {
            let mut clean_env = opts.env.clone();
            pdd_accounts::wrappers::session::remove_herdr_pane_env(&mut clean_env);
            let mut reload_cmd = Command::new("systemctl");
            reload_cmd
                .args(["--user", "daemon-reload"])
                .envs(&clean_env);
            for key in pdd_accounts::core::types::HERDR_PANE_ENV_KEYS {
                reload_cmd.env_remove(key);
            }
            let reload_ok = reload_cmd.status().is_ok_and(|s| s.success());
            let enable_ok = reload_ok && {
                let mut enable_cmd = Command::new("systemctl");
                enable_cmd
                    .args(["--user", "enable", "--now", &unit_name])
                    .envs(&clean_env);
                for key in pdd_accounts::core::types::HERDR_PANE_ENV_KEYS {
                    enable_cmd.env_remove(key);
                }
                enable_cmd.status().is_ok_and(|s| s.success())
            };
            service_enabled = enable_ok;
            if !enable_ok {
                return refuse(
                    cfg.as_json,
                    "systemctl_enable_failed",
                    &format!(
                        "Wrote {} but `systemctl --user enable --now {unit_name}` failed.",
                        unit_path.display()
                    ),
                    1,
                );
            }
        }

        if cfg.as_json {
            let payload = json!({
                "ok": true,
                "action": "install",
                "platform": "systemd",
                "unit_name": unit_name,
                "unit_path": unit_path.to_string_lossy(),
                "repo": repo,
                "linger_enabled": linger_enabled,
                "service_enabled": service_enabled,
                "type": "exec",
                "kill_mode": "process",
                "oom_policy": "continue",
            });
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
        } else {
            let _ = write_stdout_epipe_safe(&format!(
                "Installed systemd user unit: {}\nType=exec | KillMode=process | OOMPolicy=continue | Linger={}\n",
                unit_path.display(),
                if linger_enabled { "yes" } else { "no (run: loginctl enable-linger)" }
            ));
        }
        0
    }
}

pub(super) fn uninstall_supervisor(opts: &RunCliOptions<'_>, repo: &str, cfg: &WatchConfig) -> i32 {
    let slug = sanitize_slug(repo);
    let home = opts
        .env
        .get("HOME")
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("."));

    #[cfg(target_os = "macos")]
    {
        let label = format!("ai.promptdriven.autopilot.{slug}");
        let plist_path = home
            .join("Library/LaunchAgents")
            .join(format!("{label}.plist"));
        let existed = plist_path.exists();
        if existed {
            let mut clean_env = opts.env.clone();
            pdd_accounts::wrappers::session::remove_herdr_pane_env(&mut clean_env);
            let mut cmd = Command::new("launchctl");
            cmd.args(["unload", "-w", &plist_path.to_string_lossy()])
                .envs(&clean_env);
            for key in pdd_accounts::core::types::HERDR_PANE_ENV_KEYS {
                cmd.env_remove(key);
            }
            let _ = cmd.status();
            let _ = fs::remove_file(&plist_path);
        }
        if cfg.as_json {
            let payload = json!({
                "ok": true,
                "action": "uninstall",
                "platform": "launchd",
                "unit_path": plist_path.to_string_lossy(),
                "removed": existed,
                "workers_untouched": true,
            });
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
        } else {
            let _ = write_stdout_epipe_safe(&format!(
                "Removed launchd agent: {} (running workers untouched).\n",
                plist_path.display()
            ));
        }
        return 0;
    }

    #[cfg(not(target_os = "macos"))]
    {
        let config_home = opts
            .env
            .get("XDG_CONFIG_HOME")
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| home.join(".config"));
        let unit_name = format!("pdd-autopilot-watch-{slug}.service");
        let unit_path = config_home.join("systemd/user").join(&unit_name);
        let skip_systemctl = opts
            .env
            .get("PDD_AUTOPILOT_SKIP_SYSTEMCTL")
            .is_some_and(|v| v == "1");
        let mut clean_env = opts.env.clone();
        pdd_accounts::wrappers::session::remove_herdr_pane_env(&mut clean_env);
        if !skip_systemctl {
            let mut disable_cmd = Command::new("systemctl");
            disable_cmd
                .args(["--user", "disable", "--now", &unit_name])
                .envs(&clean_env);
            for key in pdd_accounts::core::types::HERDR_PANE_ENV_KEYS {
                disable_cmd.env_remove(key);
            }
            let _ = disable_cmd.status();
        }
        let existed = unit_path.exists();
        if existed {
            let _ = fs::remove_file(&unit_path);
            if !skip_systemctl {
                let mut reload_cmd = Command::new("systemctl");
                reload_cmd
                    .args(["--user", "daemon-reload"])
                    .envs(&clean_env);
                for key in pdd_accounts::core::types::HERDR_PANE_ENV_KEYS {
                    reload_cmd.env_remove(key);
                }
                let _ = reload_cmd.status();
            }
        }
        if cfg.as_json {
            let payload = json!({
                "ok": true,
                "action": "uninstall",
                "platform": "systemd",
                "unit_name": unit_name,
                "unit_path": unit_path.to_string_lossy(),
                "removed": existed,
                "workers_untouched": true,
            });
            let _ = write_stdout_epipe_safe(&format!("{payload}\n"));
        } else {
            let _ = write_stdout_epipe_safe(&format!(
                "Removed systemd user unit: {} (running workers untouched).\n",
                unit_path.display()
            ));
        }
        0
    }
}

pub(super) fn exe_signature() -> Option<(u64, std::time::SystemTime)> {
    let exe = std::env::current_exe().ok()?;
    let meta = fs::metadata(&exe).ok()?;
    let mtime = meta.modified().ok()?;
    #[cfg(unix)]
    let id = {
        use std::os::unix::fs::MetadataExt;
        meta.ino()
    };
    #[cfg(not(unix))]
    let id = meta.len();
    Some((id, mtime))
}

pub(super) fn update_stall_state(state_dir: &Path, plan: &TickPlan) -> WatchProgressState {
    let path = state_dir.join("watch-state.json");
    let mut state: WatchProgressState = fs::read_to_string(&path)
        .ok()
        .and_then(|s| serde_json::from_str(&s).ok())
        .unwrap_or_default();

    let now = Utc::now();
    let fingerprint = serde_json::to_string(&(&plan.summary, &plan.actions)).unwrap_or_default();
    let pending_work = plan.summary.acting + plan.summary.running + plan.summary.waiting > 0;

    if state.last_fingerprint.as_deref() != Some(fingerprint.as_str()) || !pending_work {
        state.last_fingerprint = Some(fingerprint);
        state.last_progress_at = Some(now.to_rfc3339());
        state.stalled = false;
        state.stall_card_posted = false;
    } else if pending_work {
        let elapsed_stalled = state
            .last_progress_at
            .as_deref()
            .and_then(|s| DateTime::parse_from_rfc3339(s).ok())
            .is_some_and(|dt| {
                now.signed_duration_since(dt.with_timezone(&Utc))
                    >= ChronoDuration::hours(STALL_THRESHOLD_HOURS)
            });
        if elapsed_stalled {
            state.stalled = true;
            if !state.stall_card_posted {
                append_inbox_card(
                    state_dir,
                    "[STALL] Autopilot watch has pending work with zero progress for 2 hours. Inspect leases and worker logs.",
                );
                state.stall_card_posted = true;
            }
        }
    }

    state.last_tick_at = Some(now.to_rfc3339());
    state.last_summary = serde_json::to_value(&plan.summary).ok();
    let _ = atomic_write_json(&path, &serde_json::to_value(&state).unwrap_or(json!({})));
    state
}
