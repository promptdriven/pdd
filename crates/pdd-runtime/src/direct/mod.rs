//! Direct prompt, Story, `.`, `app-map.json`, and `--product` Try session orchestration.

pub mod doors;
pub mod program;
pub mod serve_config;
pub mod try_sync;

use crate::check::render::normalize_runtime_hints;
use crate::check::{check_capacity_with_maintenance, MaintenancePolicyState};
use crate::client::archive::{capture_source, CaptureSourceOptions};
use crate::client::auth::{
    host_key_for_origin, now_epoch_secs, resolve_runtime_state_dir, RuntimeIdentity,
};
use crate::client::state::{acquire_slot, load_repo_state, save_repo_state};
use crate::client::{
    append_source_provenance, capacity_has_feature, extract_post_maintenance,
    extract_try_session_id, is_safe_http_browser_url, refused_browser_link_message,
    valid_browser_link, BrowserLinkKind, CapacityInfo, MultipartJobRequest, RuntimeClient,
    WaitRunOptions,
};
use crate::direct::doors::{
    open_cli_door, open_serve_door_with_options, save_door_case_to_repo, CliDoorSpec,
};
use crate::direct::program::{
    find_open_program_tries_for_target, find_open_program_try_by_id,
    inspect_program_with_maintenance, run_direct_program, run_program_try,
    should_use_direct_program, stop_program_meta_file, validate_standalone_cli_prompt,
    ProgramOptions,
};
use crate::direct::serve_config::ServeOptions;
use crate::live_local::bridge::{LiveLocalBridgeConfig, LocalCommandBridge};
use crate::live_local::{
    compile_local_manifest, manifest_is_in_source, parse_local_json,
    prompt_terminal_write_confirmation, validate_live_local_cli_options, LiveLocalOptions,
};
use pdd_core::discovery::{discover_project, read_prompt, select_tests, MatchedTest};
use pdd_core::ownership::normalize_candidate_rel;
use pdd_core::prompt_meta::interface_blocks;
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_root;
use pdd_infra::path::posix_basename;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};
use uuid::Uuid;

#[derive(Debug, Clone, Default)]
pub struct TryOptions {
    pub tab: Option<String>,
    pub new_session: bool,
    pub fresh: bool,
    pub cli: bool,
    pub shell: bool,
    pub serve: Option<u16>,
    pub page: bool,
    pub stop: bool,
    pub save_last: bool,
    pub product: bool,
    pub parts: Option<String>,
    pub journey: Option<String>,
    pub app_map: Option<String>,
    pub max_calls: Option<u64>,
    pub maintenance_timeout_secs: Option<u64>,
    pub fail_fast: bool,
    pub no_open: bool,
    pub no_wait: bool,
    pub agent: Option<String>,
    pub data_file: Option<String>,
    pub show_data: bool,
    pub quiet: bool,
}

/// Extended options for `0.1.54` `--serve` security flags (`#3730`) and `--live-local` (`#3687`).
#[derive(Debug, Clone, Default)]
pub struct TryOptionsExt {
    pub base: TryOptions,
    pub serve_options: ServeOptions,
    pub live_local: LiveLocalOptions,
}

fn plain_prose_render_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?im)(?:\brender\s*\(|`(?:(?:sync|async)\s+)?render(?:\s*\([^)]*\))?`|^#{2,4}\s+render\b)")
            .expect("re")
    })
}

fn plain_prose_handle_event_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?im)(?:\bhandle_event\s*\(|`(?:(?:sync|async)\s+)?handle_event(?:\s*\([^)]*\))?`|^#{2,4}\s+handle_event\b)")
            .expect("re")
    })
}

pub fn is_plain_prose_hybrid_ui_prompt(source: &str) -> bool {
    if source.is_empty() || !interface_blocks(source).is_empty() {
        return false;
    }
    plain_prose_render_re().is_match(source) && plain_prose_handle_event_re().is_match(source)
}

/// Detect plain-prose UI prompts from rendering cues or a linked SVG mockup.
pub fn is_plain_prose_ui_prompt_text(source: &str) -> bool {
    if source.is_empty()
        || !interface_blocks(source).is_empty()
        || source.contains("<summary>Runtime interface</summary>")
        || source.contains("<pdd-interface>")
    {
        return false;
    }
    let low = source.to_ascii_lowercase();
    low.contains("render")
        || low.contains("<main")
        || low.contains("html")
        || low.contains("data-pdd-op")
        || pdd_core::discovery::markdown_refs::appearance_references(source)
            .into_keys()
            .any(|path| path.to_ascii_lowercase().ends_with(".ui.svg"))
}

fn http_route_title_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"^HTTP (GET|HEAD|POST|PUT|PATCH|DELETE|OPTIONS) (/\S*)$").expect("re")
    })
}

fn html_screen_hint_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)html|<main|\.ui\.svg|kind\s*:\s*screen").expect("re"))
}

/// Port of `runtime-client.mjs::isInterfaceHtmlScreenPrompt` (`#143` implicit HTML Screen Stories).
pub fn is_interface_html_screen_prompt(source: &str) -> bool {
    let blocks = interface_blocks(source);
    let Some(blk) = blocks.first() else {
        return false;
    };
    let Ok(iface) = serde_json::from_str::<Value>(&source[blk.json_start()..blk.json_end()]) else {
        return false;
    };
    let Some(entries) = iface.get("entries").and_then(Value::as_array) else {
        return false;
    };
    if entries.is_empty() {
        return false;
    }
    let conventions = iface
        .get("conventions")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();

    // Conflicting HTTP GET/HEAD / or /__pdd/screen/* disables implicit screen.
    for entry in entries {
        if let Some(title) = entry
            .get("input_schema")
            .and_then(|s| s.get("title"))
            .and_then(Value::as_str)
        {
            if let Some(caps) = http_route_title_re().captures(title) {
                let method = caps.get(1).map(|m| m.as_str()).unwrap_or("");
                let path = caps.get(2).map(|m| m.as_str()).unwrap_or("");
                if (matches!(method, "GET" | "HEAD") && path == "/")
                    || path.starts_with("/__pdd/screen/")
                {
                    return false;
                }
            }
        }
    }

    entries.iter().enumerate().any(|(idx, entry)| {
        if entry.get("operation").and_then(Value::as_str) != Some("render") {
            return false;
        }
        if entry
            .get("input_schema")
            .and_then(|s| s.get("title"))
            .and_then(Value::as_str)
            .is_some_and(|t| http_route_title_re().is_match(t))
        {
            return false;
        }
        let is_cli = ["input_schema", "result_schema"].iter().all(|k| {
            let p = format!("/entries/{idx}/{k}");
            conventions.iter().any(|c| {
                c.get("path").and_then(Value::as_str) == Some(p.as_str())
                    && c.get("convention").and_then(Value::as_str) == Some("cli")
            })
        });
        if is_cli {
            return false;
        }
        let Some(res) = entry.get("result_schema").and_then(Value::as_object) else {
            return false;
        };
        let is_html_obj = res.get("type").and_then(Value::as_str) == Some("object")
            && res
                .get("required")
                .and_then(Value::as_array)
                .is_some_and(|req| req.iter().any(|r| r.as_str() == Some("html")))
            && res
                .get("properties")
                .and_then(|p| p.get("html"))
                .and_then(|h| h.get("type"))
                .and_then(Value::as_str)
                == Some("string");
        if is_html_obj {
            return true;
        }
        res.get("type").and_then(Value::as_str) == Some("string")
            && html_screen_hint_re().is_match(source)
    })
}

fn resolve_launcher_on_env_path(
    bin: &str,
    env: &BTreeMap<String, String>,
) -> Option<std::path::PathBuf> {
    let Some(path_val) = env.get("PATH") else {
        return Some(std::path::PathBuf::from(bin));
    };
    if path_val.trim().is_empty() {
        return None;
    }
    for dir in std::env::split_paths(path_val) {
        let cand = dir.join(bin);
        if cand.is_file() {
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                if fs::metadata(&cand)
                    .map(|m| m.permissions().mode() & 0o111 != 0)
                    .unwrap_or(false)
                {
                    return Some(cand);
                }
            }
            #[cfg(not(unix))]
            {
                return Some(cand);
            }
        }
        #[cfg(windows)]
        {
            for ext in [".exe", ".cmd", ".bat"] {
                let c = dir.join(format!("{bin}{ext}"));
                if c.is_file() {
                    return Some(c);
                }
            }
        }
    }
    None
}

pub(crate) fn open_url_in_browser(url: &str, env: &BTreeMap<String, String>) -> bool {
    if !is_safe_http_browser_url(url) {
        return false;
    }
    if env
        .get("PDD_NO_BROWSER")
        .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
    {
        return false;
    }
    #[cfg(all(not(target_os = "macos"), not(target_os = "windows")))]
    {
        let has_display = env.get("DISPLAY").is_some_and(|v| !v.trim().is_empty())
            || env
                .get("WAYLAND_DISPLAY")
                .is_some_and(|v| !v.trim().is_empty());
        if !has_display {
            return false;
        }
    }
    #[cfg(target_os = "macos")]
    let launcher_name = "open";
    #[cfg(target_os = "windows")]
    let launcher_name = "rundll32";
    #[cfg(all(not(target_os = "macos"), not(target_os = "windows")))]
    let launcher_name = "xdg-open";

    let Some(launcher) = resolve_launcher_on_env_path(launcher_name, env) else {
        return false;
    };

    let mut cmd = Command::new(launcher);
    #[cfg(target_os = "windows")]
    {
        cmd.args(["url.dll,FileProtocolHandler", url]);
    }
    #[cfg(not(target_os = "windows"))]
    {
        cmd.arg(url);
    }
    let Ok(mut child) = cmd
        .envs(env)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
    else {
        return false;
    };

    // Match JS runtime-client `openUrl`: wait briefly for quick launcher exit status;
    // a launcher still running after the grace window counts as opened.
    let deadline = Instant::now() + Duration::from_secs(2);
    loop {
        match child.try_wait() {
            Ok(Some(status)) => return status.success(),
            Ok(None) => {
                if Instant::now() >= deadline {
                    return true;
                }
                std::thread::sleep(Duration::from_millis(15));
            }
            Err(_) => return false,
        }
    }
}

fn detect_auto_screen_tab(
    real_root: &Path,
    found: &pdd_core::discovery::DiscoveredProject,
    tests: &[MatchedTest],
    opts: &TryOptions,
) -> Option<&'static str> {
    if opts.tab.is_some() || opts.cli || opts.shell || opts.stop || opts.save_last || opts.product {
        return None;
    }
    if opts.app_map.is_some()
        || found.visible_set().contains("app-map.json")
        || found.visible_set().contains("app/app-map.json")
    {
        return if opts.serve.is_some() {
            Some("screen")
        } else {
            None
        };
    }
    let mut saw_plain_ui = false;
    let mut saw_implicit_html_screen = false;
    let mut has_screen_conflict_http = false;
    let mut has_cli = false;
    for test in tests {
        let Some(doc) = test.doc() else {
            continue;
        };
        if doc
            .get("app_maps")
            .and_then(Value::as_array)
            .is_some_and(|a| !a.is_empty())
        {
            return if opts.serve.is_some() {
                Some("screen")
            } else {
                None
            };
        }
        let Some(steps) = doc.get("steps").and_then(Value::as_array) else {
            continue;
        };
        for step in steps {
            let ep = step.get("entry_path").and_then(Value::as_str).unwrap_or("");
            let op = step.get("operation").and_then(Value::as_str).unwrap_or("");
            if ep.is_empty() || !found.visible_set().contains(ep) {
                continue;
            }
            let ReadStatus::Ok(bytes) =
                read_regular_bytes(real_root, ep, DEFAULT_MAX_FILE_BYTES, false)
            else {
                continue;
            };
            let Ok(text) = String::from_utf8(bytes) else {
                continue;
            };
            if is_plain_prose_ui_prompt_text(&text) {
                saw_plain_ui = true;
            }
            if is_interface_html_screen_prompt(&text) {
                saw_implicit_html_screen = true;
            }
            if op == "main" && text.contains("argv") && text.contains("exit_code") {
                has_cli = true;
            }
            if text.contains("HTTP GET /\"")
                || text.contains("HTTP HEAD /\"")
                || text.contains("/__pdd/screen/")
            {
                has_screen_conflict_http = true;
            }
        }
    }
    if has_cli || has_screen_conflict_http {
        return None;
    }
    if opts.serve.is_some() && (saw_plain_ui || saw_implicit_html_screen) {
        return Some("screen");
    }
    if saw_plain_ui {
        return Some("screen");
    }
    None
}

fn is_standalone_program_target(target: &str) -> bool {
    target.ends_with(".prompt.md") || posix_basename(target) == "app-map.json"
}

fn stop_try_session(
    root: &Path,
    real_root: &Path,
    state_dir: &Path,
    target: Option<&str>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> i32 {
    let mut repo_state = load_repo_state(state_dir, real_root);
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());

    // Handle standalone `.prompt.md` and `app-map.json` stop resolution:
    // check repo-scoped `programs/*.json` records BEFORE falling back to Story `repo_state.tries`.
    if let Some(raw) = target.filter(|s| is_standalone_program_target(s)) {
        let mut program_matches =
            find_open_program_tries_for_target(state_dir, root, real_root, cwd, raw);
        if program_matches.len() > 1 {
            let labels: Vec<&str> = program_matches.iter().map(|(_, _, l)| l.as_str()).collect();
            write_stderr_safe(&format!(
                "Multiple open Try sessions use \"{raw}\" ({}). Stop one with pdd --stop <STORY|ID>.\n",
                labels.join(", ")
            ));
            return 2;
        }
        if program_matches.len() == 1 {
            let (meta_path, sid, label) = program_matches.remove(0);
            if let Ok(client) = RuntimeClient::from_env(env) {
                let _ = client.delete_path(&format!("/v1/try/{sid}"), &Uuid::new_v4().to_string());
            }
            let _ = fs::remove_file(&meta_path);
            let _ = write_stdout_epipe_safe(&format!("Stopped Try session {sid} ({label}).\n"));
            return 0;
        }

        let rel = normalize_candidate_rel(real_root, &real_cwd.join(raw))
            .unwrap_or_else(|| raw.trim_start_matches("./").to_string());
        let mut matches: Vec<(String, String, String)> = Vec::new();
        for (k, rec) in &repo_state.tries {
            let Some(id) = rec.get("id").and_then(Value::as_str) else {
                continue;
            };
            let matches_prompt = rec.get("prompt").and_then(Value::as_str) == Some(rel.as_str())
                || rec.get("entry").and_then(Value::as_str) == Some(rel.as_str())
                || rec
                    .get("simulation_scope")
                    .and_then(|s| s.get("appMap"))
                    .and_then(Value::as_str)
                    == Some(rel.as_str())
                || rec
                    .get("prompt_hashes")
                    .and_then(Value::as_object)
                    .is_some_and(|m| m.contains_key(&rel));
            if matches_prompt {
                let label = rec
                    .get("story")
                    .and_then(Value::as_str)
                    .unwrap_or(id)
                    .to_string();
                matches.push((k.clone(), id.to_string(), label));
            }
        }
        if matches.len() > 1 {
            let labels: Vec<&str> = matches.iter().map(|(_, _, l)| l.as_str()).collect();
            write_stderr_safe(&format!(
                "Multiple open Try sessions use \"{raw}\" ({}). Stop one with pdd --stop <STORY|ID>.\n",
                labels.join(", ")
            ));
            return 2;
        }
        if matches.len() == 1 {
            let (k, sid, label) = matches.remove(0);
            if let Ok(client) = RuntimeClient::from_env(env) {
                let _ = client.delete_path(&format!("/v1/try/{sid}"), &Uuid::new_v4().to_string());
            }
            repo_state.tries.remove(&k);
            let _ = save_repo_state(state_dir, real_root, &repo_state);
            let _ = write_stdout_epipe_safe(&format!("Stopped Try session {sid} ({label}).\n"));
            return 0;
        }
        write_stderr_safe(&format!("No open Try for \"{raw}\".\n"));
        return 2;
    }

    // Match by session ID, key, or Story name; or stop the sole open Try if no target supplied.
    let matched_key = if let Some(t) = target {
        let clean = t.trim_start_matches("./");
        let found_in_repo = repo_state
            .tries
            .iter()
            .find(|(k, rec)| {
                k.as_str() == clean
                    || rec.get("id").and_then(Value::as_str) == Some(clean)
                    || rec.get("story").and_then(Value::as_str) == Some(clean)
                    || rec.get("story_path").and_then(Value::as_str) == Some(clean)
            })
            .map(|(k, _)| k.clone());
        if found_in_repo.is_none() {
            if let Some((meta_path, sid, label)) =
                find_open_program_try_by_id(state_dir, root, real_root, clean)
            {
                if let Ok(client) = RuntimeClient::from_env(env) {
                    let _ =
                        client.delete_path(&format!("/v1/try/{sid}"), &Uuid::new_v4().to_string());
                }
                let _ = fs::remove_file(&meta_path);
                let _ = write_stdout_epipe_safe(&format!("Stopped Try session {sid} ({label}).\n"));
                return 0;
            }
        }
        found_in_repo
    } else if repo_state.tries.len() == 1 {
        repo_state.tries.keys().next().cloned()
    } else if repo_state.tries.is_empty() {
        write_stderr_safe("No open Try session found for this repository.\n");
        return 2;
    } else {
        let labels: Vec<String> = repo_state
            .tries
            .values()
            .filter_map(|v| {
                v.get("story")
                    .or_else(|| v.get("id"))
                    .and_then(Value::as_str)
                    .map(String::from)
            })
            .collect();
        write_stderr_safe(&format!(
            "Multiple open Try sessions exist ({}). Stop one with pdd --stop <STORY|ID>.\n",
            labels.join(", ")
        ));
        return 2;
    };

    let Some(key) = matched_key else {
        let label = target.unwrap_or(".");
        write_stderr_safe(&format!("No open Try for \"{label}\".\n"));
        return 2;
    };
    let rec = repo_state.tries.remove(&key).expect("found");
    let sid = rec
        .get("id")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    if !sid.is_empty() {
        if let Ok(client) = RuntimeClient::from_env(env) {
            let _ = client.delete_path(&format!("/v1/try/{sid}"), &Uuid::new_v4().to_string());
        }
    }
    let _ = save_repo_state(state_dir, real_root, &repo_state);
    let _ = write_stdout_epipe_safe(&format!("Stopped Try session {sid}.\n"));
    0
}

pub fn run_try(
    cwd: &Path,
    words: &[String],
    opts: &TryOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    let ext = TryOptionsExt {
        base: opts.clone(),
        serve_options: ServeOptions::default(),
        live_local: LiveLocalOptions::default(),
    };
    run_try_ext(cwd, words, &ext, env)
}

pub fn run_try_ext(
    cwd: &Path,
    words: &[String],
    ext: &TryOptionsExt,
    env: &BTreeMap<String, String>,
) -> i32 {
    let opts = &ext.base;
    if opts.stop
        && (opts.tab.is_some()
            || opts.new_session
            || opts.fresh
            || opts.no_open
            || opts.no_wait
            || opts.app_map.is_some()
            || opts.maintenance_timeout_secs.is_some()
            || opts.fail_fast
            || opts.product
            || opts.max_calls.is_some())
    {
        write_stderr_safe("pdd --stop takes only a STORY. Run pdd . --help.\n");
        return 2;
    }
    let has_live_forbidden = opts.stop || opts.save_last || opts.no_wait || opts.agent.is_some();
    let live_local_enabled =
        match validate_live_local_cli_options(&ext.live_local, "try", has_live_forbidden) {
            Ok(v) => v,
            Err((code, msg)) => {
                write_stderr_safe(&format!("{msg}\n"));
                return code;
            }
        };
    let first_word = words.first().map(String::as_str).unwrap_or("");
    let is_direct_prompt = first_word.ends_with(".prompt.md");
    let is_direct_app_map = posix_basename(first_word) == "app-map.json";

    if opts.fresh {
        if opts.stop {
            write_stderr_safe(
                "pdd --stop takes only a STORY or PROMPT.md target. Run pdd --stop --help.\n",
            );
            return 2;
        }
        if opts.save_last {
            write_stderr_safe(
                "Choose one of --cli (with optional --shell), --shell, --serve, --page, --save-last or --stop.\n",
            );
            return 2;
        }
    }

    let Some(root) = git_root(cwd) else {
        write_stderr_safe("No Git project root is available.\n");
        return 2;
    };
    let real_root = fs::canonicalize(&root).unwrap_or_else(|_| root.clone());
    let state_dir = match resolve_runtime_state_dir(env, Some(&real_root), true, opts.quiet) {
        Ok(d) => d,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };

    // Standalone `.prompt.md` guardrails & dispatch.
    if is_direct_prompt {
        if ext.live_local.enabled {
            write_stderr_safe(
                "--live-local applies to Story runs, not standalone .prompt.md or app-map.json targets.\n",
            );
            return 2;
        }
        if opts.stop {
            if words.len() > 1
                || opts.tab.is_some()
                || opts.new_session
                || opts.fresh
                || opts.cli
                || opts.shell
                || opts.serve.is_some()
                || opts.page
                || opts.save_last
                || opts.product
                || opts.maintenance_timeout_secs.is_some()
                || opts.fail_fast
            {
                write_stderr_safe(
                    "pdd --stop takes only a STORY or PROMPT.md target. Run pdd --stop --help.\n",
                );
                return 2;
            }
            return stop_try_session(&root, &real_root, &state_dir, Some(first_word), cwd, env);
        }
        if opts.save_last {
            write_stderr_safe(
                "pdd --save-last takes an optional STORY, not a standalone prompt file. Run pdd --save-last --help.\n",
            );
            return 2;
        }
        if opts.product {
            write_stderr_safe(
                "pdd --product composes the repository product maps; omit standalone prompt files. Run pdd --product --help.\n",
            );
            return 2;
        }
        let is_direct_cli_mode = words.len() > 1 || opts.show_data || opts.quiet;
        if is_direct_cli_mode {
            let invalid_opt: Option<&str> = if opts
                .data_file
                .as_deref()
                .is_some_and(|d| d.trim().is_empty())
            {
                Some("--data")
            } else if opts.page {
                Some("--page")
            } else if opts.cli {
                Some("--cli")
            } else if opts.shell {
                Some("--shell")
            } else if opts.serve.is_some() {
                Some("--serve")
            } else if opts.new_session {
                Some("--new")
            } else if opts.tab.is_some() {
                Some("--tab")
            } else if opts.agent.is_some() {
                Some("--agent")
            } else if opts.no_wait {
                Some("--no-wait")
            } else if opts.app_map.is_some() {
                Some("--app-map")
            } else if opts.max_calls.is_some() {
                Some("--max-calls")
            } else {
                None
            };
            if let Some(bad) = invalid_opt {
                write_stderr_safe(&format!(
                    "pdd: Invalid direct program option: {bad}. Direct CLI runs accept --data FILE, --fresh, --show-data, -q/--quiet, and --no-open.\n"
                ));
                write_stderr_safe(&format!(
                    "Fix: Remove {bad} when passing program arguments, or omit program arguments to open an interactive session with {bad}.\n"
                ));
                return 2;
            }
        }
        if !is_direct_cli_mode && (opts.cli || opts.shell) {
            if let Err((code, msg)) = validate_standalone_cli_prompt(cwd, &real_root, first_word) {
                write_stderr_safe(&format!("{msg}\n"));
                return code;
            }
            return open_standalone_prompt_cli_door(
                cwd, &real_root, &state_dir, first_word, opts, env,
            );
        }
        let mut prog_opts = ProgramOptions {
            fresh: opts.fresh,
            new_session: opts.new_session,
            max_calls: opts.max_calls,
            maintenance_timeout_secs: opts.maintenance_timeout_secs,
            fail_fast: opts.fail_fast,
            data_file: opts.data_file.clone(),
            show_data: opts.show_data,
            quiet: opts.quiet,
            app_map: opts.app_map.clone(),
            tab: opts.tab.clone(),
            page: opts.page,
            no_open: opts.no_open,
        };
        if should_use_direct_program(cwd, words, opts) {
            return run_direct_program(cwd, first_word, &words[1..], &prog_opts, env);
        }
        if prog_opts.fresh
            && !prog_opts.new_session
            && !find_open_program_tries_for_target(&state_dir, &root, &real_root, cwd, first_word)
                .is_empty()
        {
            prog_opts.new_session = true;
        }
        return run_program_try(cwd, first_word, &prog_opts, env);
    }

    if opts.stop {
        return stop_try_session(
            &root,
            &real_root,
            &state_dir,
            words.first().map(String::as_str),
            cwd,
            env,
        );
    }

    if is_direct_app_map && (opts.cli || opts.shell) {
        write_stderr_safe(
            "Use --cli or --shell with a CLI prompt (.prompt.md) or Story, not app-map.json.\n",
        );
        return 2;
    }

    if is_direct_app_map && ext.live_local.enabled {
        write_stderr_safe(
            "--live-local applies to Story runs, not standalone .prompt.md or app-map.json targets.\n",
        );
        return 2;
    }

    let is_dot_or_empty = words.is_empty() || (words.len() == 1 && words[0] == ".");
    let found = match discover_project(&real_root, is_dot_or_empty) {
        Ok(f) => f,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };

    // On a 0-Story repo with standalone `.prompt.md` file(s), `pdd . --live-local` / `pdd --live-local`
    // must fail closed with the Story-only `--live-local` diagnostic BEFORE `NO_TESTS` or network calls.
    if ext.live_local.enabled && is_dot_or_empty && !is_direct_app_map {
        let has_solo_prompt = found
            .discovery_visible()
            .iter()
            .any(|p| p.ends_with(".prompt.md"));
        if found.tests().is_empty() && found.untested().is_empty() && has_solo_prompt {
            write_stderr_safe(
                "--live-local applies to Story runs, not standalone .prompt.md or app-map.json targets.\n",
            );
            return 2;
        }
    }

    let selected_tests = if is_direct_app_map {
        Vec::new()
    } else if is_dot_or_empty {
        found.tests().to_vec()
    } else {
        let sel = select_tests(&found, words);
        if !sel.unknown().is_empty() || !sel.untested().is_empty() {
            let mut bad = sel.unknown().to_vec();
            bad.extend_from_slice(sel.untested());
            write_stderr_safe(&format!("No selected Story tests: {}\n", bad.join(", ")));
            return 2;
        }
        sel.selected().to_vec()
    };

    let primary_test = selected_tests.first();
    let try_key = if opts.product {
        "__product__".to_string()
    } else if is_direct_app_map {
        first_word.trim_start_matches("./").to_string()
    } else if let Some(t) = primary_test {
        t.path().to_string()
    } else {
        ".".to_string()
    };

    if !opts.save_last && !is_direct_app_map && selected_tests.is_empty() {
        write_stderr_safe(&format!("{}\n", pdd_core::discovery::NO_TESTS));
        return 2;
    }

    let client = match RuntimeClient::from_env(env) {
        Ok(c) => c,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };

    // Handle `--save-last` (parity with JS `try-doors.mjs::saveLast`).
    if opts.save_last {
        let repo_state = load_repo_state(&state_dir, &real_root);
        let pointer = if primary_test.is_some() {
            None
        } else {
            repo_state.last_door.as_ref()
        };
        if primary_test.is_none() && pointer.is_none() {
            write_stderr_safe(
                "pdd: No last command is available. Run a command through the Try command first.\n",
            );
            return 125;
        }
        let last_doc: Option<Value> = if primary_test.is_some() {
            repo_state.last_run.clone()
        } else {
            pointer
                .and_then(|p| p.get("last").and_then(Value::as_str))
                .and_then(|p| std::fs::read_to_string(p).ok())
                .and_then(|s| serde_json::from_str::<Value>(&s).ok())
        };
        let Some(last_val) = last_doc else {
            write_stderr_safe(
                "pdd: The last command result is unknown; there is no confirmed output to save.\n",
            );
            return 125;
        };
        if last_val.get("state").and_then(Value::as_str) != Some("confirmed") {
            write_stderr_safe(
                "pdd: The last command result is unknown; there is no confirmed output to save.\n",
            );
            return 125;
        }
        let descriptor: Option<Value> = if primary_test.is_some() {
            last_val.get("descriptor").cloned()
        } else {
            pointer
                .and_then(|p| p.get("descriptor").and_then(Value::as_str))
                .and_then(|p| std::fs::read_to_string(p).ok())
                .and_then(|s| serde_json::from_str::<Value>(&s).ok())
        };
        let target_test_path = primary_test
            .map(|t| t.path().to_string())
            .or_else(|| {
                descriptor
                    .as_ref()
                    .and_then(|d| d.get("originalPath").and_then(Value::as_str))
                    .map(String::from)
            })
            .unwrap_or_else(|| try_key.clone());
        let target_story_path = primary_test
            .and_then(|t| t.story_path().map(String::from))
            .or_else(|| {
                descriptor
                    .as_ref()
                    .and_then(|d| d.get("storyPath").and_then(Value::as_str))
                    .map(String::from)
            });
        let input_val = last_val.get("input").cloned().unwrap_or(Value::Null);
        let input_world = last_val.get("inputWorld").cloned().unwrap_or(Value::Null);
        let result_val = last_val.get("result").cloned().unwrap_or(Value::Null);
        let manual = format!(
            "Nothing added. To write the right expected value by hand, edit {target_test_path}: add the input to steps and the expected value to checks (target: \"result\", op: \"equals\", value: your correct answer).\n"
        );
        let _ = write_stdout_epipe_safe(&format!(
            "Input:\n{}\nData before:\n{}\nOutput:\n{}\n",
            serde_json::to_string_pretty(&input_val).unwrap_or_else(|_| "null".into()),
            serde_json::to_string_pretty(&input_world).unwrap_or_else(|_| "null".into()),
            serde_json::to_string_pretty(&result_val).unwrap_or_else(|_| "null".into()),
        ));
        let is_tty = std::io::IsTerminal::is_terminal(&std::io::stdin())
            && std::io::IsTerminal::is_terminal(&std::io::stdout());
        if !is_tty {
            write_stderr_safe(&format!(
                "A person must answer \"Is this answer right? [y/N]\" in a terminal. {manual}"
            ));
            return 125;
        }
        let _ = write_stdout_epipe_safe("Is this answer right? [y/N]\n");
        let mut answer = String::new();
        let _ = std::io::stdin().read_line(&mut answer);
        if !answer.trim().eq_ignore_ascii_case("y") {
            let _ = write_stdout_epipe_safe(&manual);
            return 0;
        }
        let step_id = format!(
            "try-{}",
            last_val.get("id").and_then(Value::as_str).unwrap_or("last")
        );
        let entry_path = descriptor
            .as_ref()
            .and_then(|d| d.get("prompt").and_then(Value::as_str))
            .unwrap_or("");
        let operation = descriptor
            .as_ref()
            .and_then(|d| d.get("operation").and_then(Value::as_str))
            .unwrap_or("");
        let new_step = serde_json::json!({
            "step_id": step_id,
            "entry_path": entry_path,
            "operation": operation,
            "input": input_val,
            "checks": [{
                "criterion_id": descriptor.as_ref().and_then(|d| d.get("criterion").and_then(Value::as_str)).unwrap_or("ac-1"),
                "target": "result",
                "path": "",
                "op": "equals",
                "value": result_val,
            }],
        });
        return match save_door_case_to_repo(
            &real_root,
            &target_test_path,
            target_story_path.as_deref(),
            &new_step,
        ) {
            Ok(msg) => {
                let _ = write_stdout_epipe_safe(&format!("{msg}\n"));
                0
            }
            Err(msg) => {
                write_stderr_safe(&format!("pdd: {msg}\n"));
                125
            }
        };
    }

    // Capture source with Short JSON overlay compilation.
    let test_paths: Vec<String> = selected_tests
        .iter()
        .map(|t| t.path().to_string())
        .collect();
    let app_map_opt = opts
        .app_map
        .as_deref()
        .or_else(|| is_direct_app_map.then_some(first_word.trim_start_matches("./")));
    let mut captured = match capture_source(
        &real_root,
        &CaptureSourceOptions {
            tests: Some(&test_paths),
            extra_paths: &[],
            extra_files: &[],
            app_map: app_map_opt,
            exclude_fixture_projects: words.is_empty(),
        },
    ) {
        Ok(c) => c,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };

    let mut maint = match MaintenancePolicyState::from_env(
        opts.fail_fast,
        opts.maintenance_timeout_secs,
        None,
        env,
    ) {
        Ok(v) => v,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };

    let (cap_info, cap_definitive): (Option<CapacityInfo>, bool) =
        match check_capacity_with_maintenance(&client, &mut maint, "try", None) {
            Ok(pair) => pair,
            Err(err) => {
                write_stderr_safe(&format!("{}\n", err.message));
                return err.exit_code;
            }
        };

    let live_setup = if live_local_enabled {
        let wait_ms = match LocalCommandBridge::check_capacity_support(cap_info.as_ref(), "try") {
            Ok(w) => w,
            Err((code, msg)) => {
                write_stderr_safe(&format!("{msg}\n"));
                return code;
            }
        };
        let mpath_raw = ext.live_local.command_manifest.as_deref().unwrap_or("");
        let mpath = if Path::new(mpath_raw).is_absolute() {
            std::path::PathBuf::from(mpath_raw)
        } else {
            cwd.join(mpath_raw)
        };
        let uploaded_paths: Vec<String> = captured
            .sources()
            .iter()
            .map(|f| f.path().to_string())
            .collect();
        if manifest_is_in_source(&mpath, &real_root, &uploaded_paths) {
            write_stderr_safe("live-local-manifest-in-source\n");
            return 2;
        }
        captured.recovery.exclude_manifest(&mpath);
        let raw_text = match fs::read_to_string(&mpath) {
            Ok(t) => t,
            Err(_) => {
                write_stderr_safe("live-local-manifest-invalid\n");
                return 2;
            }
        };
        let raw_val = match parse_local_json(&raw_text, "live-local-manifest-invalid") {
            Ok(v) => v,
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.code()));
                return 2;
            }
        };
        let simulated_resources =
            crate::check::modes::collect_captured_simulated_resources(&captured);
        let compiled = match compile_local_manifest(&raw_val, &simulated_resources) {
            Ok(c) => c,
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.code()));
                return 2;
            }
        };
        Some((compiled, wait_ms))
    } else {
        None
    };
    let register_live_bridge = || {
        live_setup
            .as_ref()
            .map(|(compiled, wait_ms)| {
                let is_tty = std::io::IsTerminal::is_terminal(&std::io::stdin())
                    && std::io::IsTerminal::is_terminal(&std::io::stderr());
                LocalCommandBridge::register(
                    &client,
                    &LiveLocalBridgeConfig {
                        kind: "try",
                        manifest: compiled,
                        root: &real_root,
                        state_dir: &state_dir,
                        source_sha256: Some(&captured.effective_sha256()),
                        allow_writes: ext.live_local.allow_live_writes,
                        terminal: is_tty,
                        wait_ms: *wait_ms,
                        env,
                    },
                )
            })
            .transpose()
    };
    let mut live_bridge = match register_live_bridge() {
        Ok(bridge) => bridge,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.code()));
            return 5;
        }
    };

    if is_direct_app_map {
        if let Err((code, msg)) = inspect_program_with_maintenance(
            &client,
            &captured,
            app_map_opt,
            cap_info.as_ref(),
            &mut maint,
        ) {
            if let Some(ref b) = live_bridge {
                b.close(&client, None);
            }
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    }

    let auto_tab = detect_auto_screen_tab(&real_root, &found, &selected_tests, opts);
    let effective_tab = opts.tab.as_deref().or(auto_tab);

    let host_key = host_key_for_origin(client.origin());
    let mut slot = acquire_slot(&state_dir, &host_key, "try", None);
    let mut repo_state = load_repo_state(&state_dir, &real_root);

    // `--fresh` implies `--new` across Story / `.` / `--product` / `app-map.json` (#3813).
    let effective_new_session = opts.new_session || opts.fresh;

    // Stop prior Try when `--new` or `--fresh` is specified.
    if effective_new_session {
        if is_direct_app_map {
            for (meta_path, _, _) in
                find_open_program_tries_for_target(&state_dir, &root, &real_root, cwd, first_word)
            {
                let _ = stop_program_meta_file(&client, &meta_path);
            }
        }
        if let Some(prev) = repo_state.tries.remove(&try_key) {
            if let Some(prev_id) = prev.get("id").and_then(Value::as_str) {
                let _ =
                    client.delete_path(&format!("/v1/try/{prev_id}"), &Uuid::new_v4().to_string());
            }
        }
    }

    // Reopen existing Try if present and not `--new` / `--fresh`.
    let existing_session = if !effective_new_session && !live_local_enabled {
        repo_state.tries.get(&try_key).cloned()
    } else {
        None
    };

    let opened = if let Some(prev) = existing_session {
        let prev_id = prev.get("id").and_then(Value::as_str).unwrap_or("");
        let reopen_res = client.post_json(
            &format!("/v1/try/{prev_id}/reopen"),
            Some(&Uuid::new_v4().to_string()),
            &serde_json::json!({}),
        );
        if let Ok(reply) = reopen_res {
            if reply.status() == 200 {
                let doc = reply.json();
                let url = doc
                    .and_then(|v| {
                        v.get("result")
                            .and_then(|r| r.get("url"))
                            .or_else(|| v.get("url"))
                            .and_then(Value::as_str)
                    })
                    .or_else(|| prev.get("url").and_then(Value::as_str))
                    .unwrap_or("")
                    .to_string();
                let cap = doc
                    .and_then(|v| v.get("result").and_then(|r| r.get("session")))
                    .and_then(|s| s.get("max_calls"))
                    .and_then(Value::as_u64);
                let rem = doc
                    .and_then(|v| v.get("result").and_then(|r| r.get("session")))
                    .and_then(|s| s.get("remaining_calls"))
                    .and_then(Value::as_u64);
                OpenedTry {
                    session_id: prev_id.to_string(),
                    url,
                    cap,
                    remaining: rem,
                }
            } else {
                match open_new_try(
                    &client,
                    &mut slot,
                    &captured,
                    cap_info.as_ref(),
                    cap_definitive,
                    primary_test,
                    effective_tab,
                    app_map_opt,
                    live_bridge.as_ref(),
                    opts,
                    &mut maint,
                ) {
                    Ok(v) => v,
                    Err((code, msg)) => {
                        if let Some(ref b) = live_bridge {
                            b.close(&client, None);
                        }
                        write_stderr_safe(&format!("{}\n", normalize_runtime_hints(&msg, true)));
                        return code;
                    }
                }
            }
        } else {
            match open_new_try(
                &client,
                &mut slot,
                &captured,
                cap_info.as_ref(),
                cap_definitive,
                primary_test,
                effective_tab,
                app_map_opt,
                live_bridge.as_ref(),
                opts,
                &mut maint,
            ) {
                Ok(v) => v,
                Err((code, msg)) => {
                    if let Some(ref b) = live_bridge {
                        b.close(&client, None);
                    }
                    write_stderr_safe(&format!("{}\n", normalize_runtime_hints(&msg, true)));
                    return code;
                }
            }
        }
    } else {
        loop {
            let had_repair = captured.recovery.has_extra();
            match open_new_try(
                &client,
                &mut slot,
                &captured,
                cap_info.as_ref(),
                cap_definitive,
                primary_test,
                effective_tab,
                app_map_opt,
                live_bridge.as_ref(),
                opts,
                &mut maint,
            ) {
                Ok(v) => break v,
                Err((code, msg)) => {
                    if let Some(ref b) = live_bridge {
                        b.close(&client, None);
                    }
                    if !had_repair && captured.recovery.has_extra() {
                        match register_live_bridge() {
                            Ok(bridge) => {
                                live_bridge = bridge;
                                continue;
                            }
                            Err(e) => write_stderr_safe(&format!("{}\n", e.code())),
                        }
                    }
                    write_stderr_safe(&format!("{}\n", normalize_runtime_hints(&msg, true)));
                    return code;
                }
            }
        }
    };
    let OpenedTry {
        session_id,
        url: raw_try_url,
        cap: budget_cap,
        remaining,
    } = opened;

    let validated_try_url = if raw_try_url.is_empty() {
        None
    } else {
        match valid_browser_link(&raw_try_url, client.origin(), BrowserLinkKind::Try) {
            Some(valid) => Some(valid),
            None => {
                if !opts.cli && !opts.shell && opts.serve.is_none() {
                    if let Some(ref b) = live_bridge {
                        b.close(&client, Some(&session_id));
                    }
                    write_stderr_safe(&format!(
                        "{}\n",
                        refused_browser_link_message(&raw_try_url, client.origin())
                    ));
                    return 3;
                }
                None
            }
        }
    };
    let try_url = validated_try_url.unwrap_or_default();

    // Persist Try session record in repo state.
    let mut rec = Map::new();
    rec.insert("id".to_string(), Value::String(session_id.clone()));
    rec.insert("url".to_string(), Value::String(try_url.clone()));
    rec.insert("test".to_string(), Value::String(try_key.clone()));
    rec.insert(
        "origin".to_string(),
        Value::String(client.origin().to_string()),
    );
    rec.insert(
        "login".to_string(),
        Value::String(client.login().to_string()),
    );
    if let Some(t) = primary_test {
        rec.insert("story".to_string(), Value::String(t.story().to_string()));
        if let Some(sp) = t.story_path() {
            rec.insert("story_path".to_string(), Value::String(sp.to_string()));
        }
        if let Some(ep) = t
            .doc()
            .and_then(|d| d.get("steps"))
            .and_then(Value::as_array)
            .and_then(|a| a.first())
            .and_then(|s| s.get("entry_path"))
            .and_then(Value::as_str)
        {
            rec.insert("entry".to_string(), Value::String(ep.to_string()));
            rec.insert("prompt".to_string(), Value::String(ep.to_string()));
        }
    }
    if opts.product {
        rec.insert("product".to_string(), Value::Bool(true));
    }
    rec.insert(
        "source_sha256".to_string(),
        Value::String(captured.sha256().to_string()),
    );
    rec.insert(
        "updated_at".to_string(),
        Value::Number(now_epoch_secs().into()),
    );
    repo_state.tries.insert(try_key.clone(), Value::Object(rec));
    let _ = save_repo_state(&state_dir, &real_root, &repo_state);

    if opts.cli || opts.shell {
        let entry_path = primary_test
            .and_then(|t| t.doc())
            .and_then(|d| d.get("steps"))
            .and_then(Value::as_array)
            .and_then(|a| a.first())
            .and_then(|s| s.get("entry_path"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let op = primary_test
            .and_then(|t| t.doc())
            .and_then(|d| d.get("steps"))
            .and_then(Value::as_array)
            .and_then(|a| a.first())
            .and_then(|s| s.get("operation"))
            .and_then(Value::as_str)
            .unwrap_or("main");
        if !entry_path.is_empty() {
            if let Ok(pr) = read_prompt(
                &real_root,
                found.visible_set(),
                entry_path,
                found.workspace(),
            ) {
                if let Err((code, _)) = crate::direct::program::resolve_direct_cli_entry(pr.text())
                {
                    if let Some(ref b) = live_bridge {
                        b.close(&client, Some(&session_id));
                    }
                    let _ = client.delete_path(
                        &format!("/v1/try/{session_id}"),
                        &Uuid::new_v4().to_string(),
                    );
                    write_stderr_safe(
                        "pdd: This Story is not a command-line program.
",
                    );
                    return code;
                }
            }
        }
        let cmd_name = primary_test.map(|t| t.story()).unwrap_or("app");
        let code = match open_cli_door(&CliDoorSpec {
            real_root: &real_root,
            state_dir: &state_dir,
            session_id: &session_id,
            command_name: cmd_name,
            entry_path,
            operation: op,
            origin: client.origin(),
            fresh: opts.fresh,
        }) {
            Ok((shim, door)) => {
                let _ = write_stdout_epipe_safe(&format!(
                    "Try CLI door ready: {}\nDoor descriptor: {}\n",
                    shim.display(),
                    door.display()
                ));
                0
            }
            Err((code, msg)) => {
                write_stderr_safe(&format!("{msg}\n"));
                code
            }
        };
        if let Some(ref b) = live_bridge {
            b.close(&client, Some(&session_id));
        }
        return code;
    }

    if let Some(port) = opts.serve {
        let mut bg_bridge: Option<(Arc<LocalCommandBridge>, std::thread::JoinHandle<()>)> = None;
        if let Some(bridge) = live_bridge {
            if let Err(e) = bridge.connect(&client, &session_id) {
                bridge.close(&client, Some(&session_id));
                write_stderr_safe(&format!("{}\n", e.code()));
                return 3;
            }
            write_stderr_safe(
                "Owner-local command service is active. Keep this process running; interrupting revokes local authority.\n",
            );
            let arc = Arc::new(bridge);
            let arc_bg = Arc::clone(&arc);
            let sid_bg = session_id.clone();
            let bg_client = RuntimeClient::new(
                client.origin().to_string(),
                RuntimeIdentity::new(
                    client.login().to_string(),
                    None,
                    client.bearer_token().to_string(),
                ),
                Duration::from_secs(30),
            );
            let handle = std::thread::spawn(move || {
                if let Ok(c) = bg_client {
                    let _ = arc_bg.service_until_job_ends(
                        &c,
                        &sid_bg,
                        prompt_terminal_write_confirmation,
                    );
                }
            });
            bg_bridge = Some((arc, handle));
        }
        let code = open_serve_door_with_options(
            &client,
            &session_id,
            port,
            opts.fresh,
            &ext.serve_options,
            None,
        );
        if let Some((arc, handle)) = bg_bridge {
            arc.close(&client, Some(&session_id));
            let _ = handle.join();
        }
        return code;
    }

    if !try_url.is_empty() {
        let _ = write_stdout_epipe_safe(&format!("{try_url}\n"));
        if !opts.no_open {
            let _ = open_url_in_browser(&try_url, env);
        }
    }
    if let Some(cap) = budget_cap {
        let rem_str = remaining
            .map(|r| format!(" ({r} remaining)"))
            .unwrap_or_default();
        let _ = write_stdout_epipe_safe(&format!("Try budget {cap} calls{rem_str}\n"));
    }
    if let Some(ref b) = live_bridge {
        write_stderr_safe(
            "Owner-local command service is active. Keep this process running; interrupting revokes local authority.\n",
        );
        let svc_res =
            b.service_until_job_ends(&client, &session_id, prompt_terminal_write_confirmation);
        b.close(&client, Some(&session_id));
        if let Err(e) = svc_res {
            write_stderr_safe(&format!("{}\n", e.code()));
            return 3;
        }
    } else if !opts.no_wait {
        let story_hint = primary_test.map(|t| t.story()).unwrap_or(".");
        try_sync::sync_try_session_once(&client, &state_dir, &session_id, story_hint);
    }
    let _ = read_prompt;
    0
}

struct OpenedTry {
    session_id: String,
    url: String,
    cap: Option<u64>,
    remaining: Option<u64>,
}

#[allow(clippy::too_many_arguments)]
fn open_new_try(
    client: &RuntimeClient,
    slot: &mut Option<crate::client::state::SlotGuard>,
    captured: &crate::client::archive::CapturedSource,
    cap_info: Option<&CapacityInfo>,
    cap_definitive: bool,
    primary_test: Option<&MatchedTest>,
    tab: Option<&str>,
    app_map: Option<&str>,
    live_bridge: Option<&LocalCommandBridge>,
    opts: &TryOptions,
    maint: &mut MaintenancePolicyState,
) -> Result<OpenedTry, (i32, String)> {
    if opts.product {
        let mut selected_parts: Vec<String> = opts
            .parts
            .as_deref()
            .map(|raw| {
                raw.split(',')
                    .map(str::trim)
                    .filter(|p| !p.is_empty())
                    .map(String::from)
                    .collect()
            })
            .unwrap_or_default();
        if selected_parts.is_empty() {
            selected_parts.push("app".to_string());
        }
        let has_part_map = captured.sources().iter().any(|f| {
            let p = f.path();
            selected_parts
                .iter()
                .any(|part| p == format!("app/maps/{part}.json"))
        });
        if !has_part_map {
            return Err((
                4,
                "invalid-product-map: No screen is available: the selected product parts have no app map; Runtime v1 requires an initial screen."
                    .to_string(),
            ));
        }
        client.check_product_parts_support()?;
    }
    // Exact closed-schema `/v1/try` payload (NO `client_version`!).
    let mut req_body = Map::new();
    req_body.insert(
        "source_sha256".to_string(),
        Value::String(captured.sha256().to_string()),
    );
    if let Some(t) = primary_test {
        req_body.insert("seed".to_string(), Value::String(t.path().to_string()));
    }
    if let Some(mc) = opts.max_calls {
        req_body.insert("max_calls".to_string(), Value::Number(mc.into()));
    }
    req_body.insert(
        "tab".to_string(),
        Value::String(tab.unwrap_or("call").to_string()),
    );
    if let Some(am) = app_map {
        req_body.insert("app_map".to_string(), Value::String(am.to_string()));
    }
    if opts.fresh {
        req_body.insert("fresh".to_string(), Value::Bool(true));
    }
    let _ = cap_definitive;
    req_body.insert("lazy_interfaces".to_string(), Value::Bool(true));
    append_source_provenance(&mut req_body, cap_info, captured);
    if let Some(bridge) = live_bridge {
        bridge.attach_resource_setup(&mut req_body);
    }
    if opts.product {
        if let Some(ref p) = opts.parts {
            let list: Vec<Value> = p
                .split(',')
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(|s| Value::String(s.to_string()))
                .collect();
            req_body.insert("product_parts".to_string(), Value::Array(list));
        }
    }

    let supports_blob_sync = capacity_has_feature(cap_info, "blob-sync-v1");
    let (req_id, reply) = loop {
        let attempt_id = Uuid::new_v4().to_string();
        if let Some(sg) = slot.as_mut() {
            sg.record_request_id(&attempt_id);
        }
        req_body.insert("requestId".to_string(), Value::String(attempt_id.clone()));
        let req_val = Value::Object(req_body.clone());
        let r = client
            .post_scoped_job(
                &MultipartJobRequest {
                    command: "try",
                    request_id: &attempt_id,
                    request_json: &req_val,
                    tar_bytes: captured.tar_bytes(),
                    prefer_wait_secs: Some(25),
                    accept_sse: false,
                },
                captured,
                supports_blob_sync,
                false,
                true,
            )
            .map_err(|e| (e.exit_code(), e.message().to_string()))?;
        if let Some(details) = extract_post_maintenance(&r) {
            maint
                .wait_or_abort(&details, "try", false, None)
                .map_err(|err| (err.exit_code, err.message))?;
            continue;
        }
        break (attempt_id, r);
    };

    let repair_live_dependency = |doc: &Value| {
        live_bridge.is_some()
            && !captured.recovery.has_extra()
            && crate::client::add_missing_dependencies(
                &captured.recovery,
                doc,
                &std::collections::HashSet::new(),
            )
    };
    let doc = if matches!(reply.status(), 200 | 202)
        && reply
            .json()
            .and_then(|v| v.get("state"))
            .and_then(Value::as_str)
            .is_some_and(|s| matches!(s, "queued" | "running"))
    {
        client
            .wait_for_scoped_job(
                &req_id,
                "try",
                &reply,
                WaitRunOptions {
                    deadline: Some(Instant::now() + Duration::from_secs(120)),
                    poll_ms: None,
                    use_wait_prefer: true,
                    use_sse_events: false,
                },
                |_, _| {},
            )
            .map_err(|e| (e.exit_code(), e.message().to_string()))?
    } else if matches!(reply.status(), 400 | 413 | 415 | 422) {
        if let Some(doc) = reply.json() {
            repair_live_dependency(doc);
        }
        let err_msg = reply
            .json()
            .and_then(|v| {
                v.get("error")
                    .and_then(|e| e.get("message").or_else(|| e.get("code")))
            })
            .and_then(Value::as_str)
            .unwrap_or("Prompt Interpreter refused Try open.");
        return Err((4, err_msg.to_string()));
    } else {
        reply.json().cloned().ok_or_else(|| {
            (
                3,
                format!("Try open returned HTTP {} without JSON.", reply.status()),
            )
        })?
    };
    if doc.get("state").and_then(Value::as_str) == Some("refused") {
        repair_live_dependency(&doc);
        let err_msg = doc
            .get("error")
            .and_then(|e| e.get("message").or_else(|| e.get("code")))
            .or_else(|| doc.get("reason"))
            .or_else(|| doc.pointer("/result/refusals/0/message"))
            .and_then(Value::as_str)
            .unwrap_or("Prompt Interpreter refused Try open.");
        return Err((4, err_msg.to_string()));
    }
    let res = doc.get("result").unwrap_or(&doc);
    let sess = res.get("session").unwrap_or(res);
    let Some(sid) = extract_try_session_id(&doc, Some(reply.retry_request_id().unwrap_or(&req_id)))
    else {
        let err_msg = doc
            .get("error")
            .and_then(|e| e.get("message"))
            .and_then(Value::as_str)
            .unwrap_or("Prompt Interpreter did not return a Try session.");
        return Err((3, err_msg.to_string()));
    };
    let url = res
        .get("url")
        .or_else(|| doc.get("url"))
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();
    let cap = sess.get("max_calls").and_then(Value::as_u64);
    let rem = sess.get("remaining_calls").and_then(Value::as_u64);
    if let (Some(req_cap), Some(got_cap)) = (opts.max_calls, cap) {
        if got_cap != req_cap {
            let _ = client.delete_path(&format!("/v1/try/{sid}"), &Uuid::new_v4().to_string());
            return Err((
                5,
                format!(
                    "The interpreter confirmed a budget of {got_cap} calls instead of {req_cap}. Stopping the Try."
                ),
            ));
        }
    }
    Ok(OpenedTry {
        session_id: sid,
        url,
        cap,
        remaining: rem,
    })
}

fn open_standalone_prompt_cli_door(
    cwd: &Path,
    real_root: &Path,
    state_dir: &Path,
    prompt_operand: &str,
    opts: &TryOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let abs = real_cwd.join(prompt_operand);
    let Some(rel_path) = normalize_candidate_rel(real_root, &abs) else {
        write_stderr_safe(&format!(
            "Prompt path \"{prompt_operand}\" must be inside this repository.\n"
        ));
        return 2;
    };
    let captured = match capture_source(
        real_root,
        &CaptureSourceOptions {
            tests: Some(&[]),
            extra_paths: std::slice::from_ref(&rel_path),
            extra_files: &[],
            app_map: opts.app_map.as_deref(),
            exclude_fixture_projects: false,
        },
    ) {
        Ok(c) => c,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };
    let client = match RuntimeClient::from_env(env) {
        Ok(c) => c,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };
    let mut maint = match MaintenancePolicyState::from_env(
        opts.fail_fast,
        opts.maintenance_timeout_secs,
        None,
        env,
    ) {
        Ok(m) => m,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };
    let (cap_info, _) = match check_capacity_with_maintenance(&client, &mut maint, "try", None) {
        Ok(pair) => pair,
        Err(err) => {
            write_stderr_safe(&format!("{}\n", err.message));
            return err.exit_code;
        }
    };
    let mut req_obj = Map::new();
    req_obj.insert(
        "source_sha256".to_string(),
        Value::String(captured.sha256().to_string()),
    );
    req_obj.insert("entry".to_string(), Value::String(rel_path.clone()));
    req_obj.insert("tab".to_string(), Value::String("terminal".to_string()));
    if let Some(mc) = opts.max_calls {
        req_obj.insert("max_calls".to_string(), Value::Number(mc.into()));
    }
    if opts.fresh {
        req_obj.insert("fresh".to_string(), Value::Bool(true));
    }
    req_obj.insert("lazy_interfaces".to_string(), Value::Bool(true));
    append_source_provenance(&mut req_obj, cap_info.as_ref(), &captured);
    let supports_blob_sync = capacity_has_feature(cap_info.as_ref(), "blob-sync-v1");
    let (req_id, reply) = loop {
        let attempt_id = Uuid::new_v4().to_string();
        req_obj.insert("requestId".to_string(), Value::String(attempt_id.clone()));
        let req_val = Value::Object(req_obj.clone());
        let r = match client.post_scoped_job(
            &MultipartJobRequest {
                command: "try",
                request_id: &attempt_id,
                request_json: &req_val,
                tar_bytes: captured.tar_bytes(),
                prefer_wait_secs: Some(25),
                accept_sse: false,
            },
            &captured,
            supports_blob_sync,
            false,
            true,
        ) {
            Ok(r) => r,
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.message()));
                return e.exit_code();
            }
        };
        if let Some(details) = extract_post_maintenance(&r) {
            if let Err(err) = maint.wait_or_abort(&details, "try", false, None) {
                write_stderr_safe(&format!("{}\n", err.message));
                return err.exit_code;
            }
            continue;
        }
        break (attempt_id, r);
    };
    let doc = if matches!(reply.status(), 200 | 202)
        && reply
            .json()
            .and_then(|v| v.get("state"))
            .and_then(Value::as_str)
            .is_some_and(|s| matches!(s, "queued" | "running"))
    {
        match client.wait_for_scoped_job(
            &req_id,
            "try",
            &reply,
            WaitRunOptions {
                deadline: Some(Instant::now() + Duration::from_secs(120)),
                poll_ms: None,
                use_wait_prefer: true,
                use_sse_events: false,
            },
            |_, _| {},
        ) {
            Ok(d) => d,
            Err(e) => {
                write_stderr_safe(&format!("{}\n", e.message()));
                return e.exit_code();
            }
        }
    } else if matches!(reply.status(), 400 | 413 | 415 | 422) {
        let msg = reply
            .json()
            .and_then(|v| v.get("error").and_then(|e| e.get("message")))
            .and_then(Value::as_str)
            .unwrap_or("Prompt Interpreter refused Try open.");
        write_stderr_safe(&format!("{msg}\n"));
        return 4;
    } else if reply.status() != 200 {
        write_stderr_safe(&format!("Try open returned HTTP {}.\n", reply.status()));
        return 3;
    } else {
        match reply.json().cloned() {
            Some(d) => d,
            None => {
                write_stderr_safe("Try open returned HTTP 200 without JSON.\n");
                return 3;
            }
        }
    };

    let Some(session_id) =
        extract_try_session_id(&doc, Some(reply.retry_request_id().unwrap_or(&req_id)))
    else {
        write_stderr_safe("Prompt Interpreter did not return a session ID.\n");
        return 3;
    };

    let cmd_name = posix_basename(&rel_path)
        .strip_suffix(".prompt.md")
        .unwrap_or("app");
    let mut repo_state = load_repo_state(state_dir, real_root);
    let mut rec = Map::new();
    rec.insert("id".to_string(), Value::String(session_id.clone()));
    rec.insert(
        "origin".to_string(),
        Value::String(client.origin().to_string()),
    );
    rec.insert(
        "login".to_string(),
        Value::String(client.login().to_string()),
    );
    rec.insert("entry".to_string(), Value::String(rel_path.clone()));
    rec.insert("prompt".to_string(), Value::String(rel_path.clone()));
    rec.insert(
        "source_sha256".to_string(),
        Value::String(captured.sha256().to_string()),
    );
    rec.insert(
        "updated_at".to_string(),
        Value::Number(now_epoch_secs().into()),
    );
    repo_state
        .tries
        .insert(rel_path.clone(), Value::Object(rec));
    let _ = save_repo_state(state_dir, real_root, &repo_state);

    match open_cli_door(&CliDoorSpec {
        real_root,
        state_dir,
        session_id: &session_id,
        command_name: cmd_name,
        entry_path: &rel_path,
        operation: "main",
        origin: client.origin(),
        fresh: opts.fresh,
    }) {
        Ok((shim, door)) => {
            let _ = write_stdout_epipe_safe(&format!(
                "Try is ready: {cmd_name}\nTry CLI door ready: {}\nDoor descriptor: {}\n",
                shim.display(),
                door.display()
            ));
            0
        }
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            code
        }
    }
}
