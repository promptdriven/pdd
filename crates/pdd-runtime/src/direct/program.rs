//! Direct standalone `.prompt.md` execution (`@promptdriven/runtime-client@2.0.0` parity).
//!
//! Legacy `run-program.mjs` / `runTypedTry` typed-operation offline help & scalar arg parsing
//! were retired in `@promptdriven/runtime-client@2.0.0`. Direct `.prompt.md` invocations now:
//! - Always send `lazy_interfaces: true` on `/v1/lint` and `/v1/try`.
//! - Route CLI prompts (one `cli`-convention entry or plain-prose) via direct CLI execution
//!   (`run_direct_program`), exiting `125` with `The entry prompt must declare exactly one
//!   command-line program.` for embedded non-CLI prompts.
//! - Route interactive standalone prompt targets via `run_program_try`.

use crate::check::outcome::lint_fail_closed;
use crate::check::{check_capacity_with_maintenance, MaintenancePolicyState};
use crate::client::archive::{capture_source, CaptureSourceOptions, CapturedSource};
use crate::client::auth::{now_epoch_secs, resolve_runtime_state_dir, sha256_hex};
use crate::client::{
    append_source_provenance, capacity_has_feature, extract_post_maintenance,
    extract_try_session_id, refused_browser_link_message, valid_browser_link, BrowserLinkKind,
    CapacityInfo, MultipartJobRequest, RuntimeClient, WaitRunOptions,
};
use crate::direct::{
    is_interface_html_screen_prompt, is_plain_prose_ui_prompt_text, open_url_in_browser, TryOptions,
};
use pdd_core::discovery::{discover_project, read_prompt};
use pdd_core::ownership::normalize_candidate_rel;
use pdd_core::prompt_meta::interface_blocks;
use pdd_infra::fs_safe::{read_bounded_utf8, write_atomic, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_root;
use pdd_infra::redact::redact_secrets;
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use regex::Regex;
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, Instant};
use uuid::Uuid;

pub const CLI_PROGRAM_REQUIRED_MSG: &str =
    "The entry prompt must declare exactly one command-line program.";

#[derive(Debug, Clone, Default)]
pub struct ProgramOptions {
    pub fresh: bool,
    pub new_session: bool,
    pub max_calls: Option<u64>,
    pub maintenance_timeout_secs: Option<u64>,
    pub fail_fast: bool,
    pub data_file: Option<String>,
    pub show_data: bool,
    pub quiet: bool,
    pub app_map: Option<String>,
    pub tab: Option<String>,
    pub page: bool,
    pub no_open: bool,
}

#[derive(Debug, Clone)]
pub struct DirectCliEntry {
    pub operation: String,
    pub plain_prose: bool,
}

fn direct_cli_hint_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\b(?:cli|argv|stdin|stdout|exit_code|command-line)\b").expect("re")
    })
}

/// Port of `@promptdriven/runtime-client@2.0.0` `shouldUseDirectProgram`.
pub fn should_use_direct_program(cwd: &Path, words: &[String], opts: &TryOptions) -> bool {
    let Some(first) = words.first() else {
        return false;
    };
    if !first.ends_with(".prompt.md") {
        return false;
    }
    if words.len() > 1 || opts.show_data || opts.quiet {
        return true;
    }
    if opts.serve.is_some()
        || opts.page
        || opts.tab.is_some()
        || opts.cli
        || opts.shell
        || opts.no_open
        || opts.no_wait
        || opts.new_session
        || opts.stop
        || opts.app_map.is_some()
        || opts.max_calls.is_some()
        || opts.agent.is_some()
    {
        return false;
    }
    match fs::read_to_string(cwd.join(first)) {
        Ok(text) => direct_cli_hint_re().is_match(&text),
        Err(_) => true,
    }
}

/// Port of `try-doors.mjs::cliEntry` for standalone `.prompt.md` files (`runtime-client@2.0.0`).
/// - Plain-prose prompts (`interface-missing`) are accepted lazily (`lazy_interfaces: true`).
/// - Embedded-interface prompts must declare exactly one entry with `cli` conventions on both
///   `input_schema` and `result_schema`; otherwise fail closed with exit code `125`.
pub fn resolve_direct_cli_entry(prompt_text: &str) -> Result<DirectCliEntry, (i32, String)> {
    let blocks = interface_blocks(prompt_text);
    if blocks.is_empty() {
        // Explicit `<pdd-interface>...</pdd-interface>` blocks are NOT plain-prose CLI prompts;
        // require an explicit `entries` CLI convention declaration matching JS runtime-client 2.0.
        if let Some(start) = prompt_text.find("<pdd-interface>") {
            let after = &prompt_text[start + "<pdd-interface>".len()..];
            if let Some(end) = after.find("</pdd-interface>") {
                let raw = after[..end].trim();
                let mut cli_ops = Vec::new();
                if let Ok(val) = serde_json::from_str::<Value>(raw) {
                    let conventions = val
                        .get("conventions")
                        .and_then(Value::as_array)
                        .cloned()
                        .unwrap_or_default();
                    if let Some(entries) = val.get("entries").and_then(Value::as_array) {
                        for (idx, entry) in entries.iter().enumerate() {
                            let Some(name) = entry.get("operation").and_then(Value::as_str) else {
                                continue;
                            };
                            let is_cli = ["input_schema", "result_schema"].iter().all(|k| {
                                let p = format!("/entries/{idx}/{k}");
                                conventions.iter().any(|c| {
                                    c.get("path").and_then(Value::as_str) == Some(p.as_str())
                                        && c.get("convention").and_then(Value::as_str)
                                            == Some("cli")
                                })
                            });
                            if is_cli {
                                cli_ops.push(name.to_string());
                            }
                        }
                    }
                }
                if cli_ops.len() == 1 {
                    return Ok(DirectCliEntry {
                        operation: cli_ops.remove(0),
                        plain_prose: false,
                    });
                }
            }
            return Err((125, CLI_PROGRAM_REQUIRED_MSG.to_string()));
        }
        return Ok(DirectCliEntry {
            operation: "main".to_string(),
            plain_prose: true,
        });
    }
    let mut cli_ops = Vec::new();
    for blk in blocks {
        let Ok(val) = serde_json::from_str::<Value>(&prompt_text[blk.json_start()..blk.json_end()])
        else {
            continue;
        };
        let conventions = val
            .get("conventions")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        if let Some(entries) = val.get("entries").and_then(Value::as_array) {
            for (idx, entry) in entries.iter().enumerate() {
                let Some(name) = entry.get("operation").and_then(Value::as_str) else {
                    continue;
                };
                let is_cli = ["input_schema", "result_schema"].iter().all(|k| {
                    let p = format!("/entries/{idx}/{k}");
                    conventions.iter().any(|c| {
                        c.get("path").and_then(Value::as_str) == Some(p.as_str())
                            && c.get("convention").and_then(Value::as_str) == Some("cli")
                    })
                });
                if is_cli {
                    cli_ops.push(name.to_string());
                }
            }
        }
    }
    if cli_ops.len() != 1 {
        return Err((125, CLI_PROGRAM_REQUIRED_MSG.to_string()));
    }
    Ok(DirectCliEntry {
        operation: cli_ops.remove(0),
        plain_prose: false,
    })
}

pub fn validate_standalone_cli_prompt(
    cwd: &Path,
    real_root: &Path,
    prompt_operand: &str,
) -> Result<DirectCliEntry, (i32, String)> {
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let abs = real_cwd.join(prompt_operand);
    let Some(rel_path) = normalize_candidate_rel(real_root, &abs) else {
        return Err((
            2,
            format!("Prompt path \"{prompt_operand}\" must be inside this repository."),
        ));
    };
    let found =
        discover_project(real_root, false).map_err(|e| (e.exit_code(), e.message().to_string()))?;
    let prompt = read_prompt(real_root, found.visible_set(), &rel_path, found.workspace())
        .map_err(|p| (2, p.message().to_string()))?;
    resolve_direct_cli_entry(prompt.text())
}

pub fn program_meta_path(state_dir: &Path, real_root: &Path, rel_path: &str) -> PathBuf {
    let key = format!("{}\0{rel_path}", real_root.to_string_lossy());
    state_dir
        .join("programs")
        .join(format!("{}.json", sha256_hex(key.as_bytes())))
}

fn read_safe_program_meta(meta_path: &Path) -> Option<Value> {
    let st = fs::symlink_metadata(meta_path).ok()?;
    if st.file_type().is_symlink() || !st.is_file() || st.len() > 4 * 1024 * 1024 {
        return None;
    }
    let raw = fs::read_to_string(meta_path).ok()?;
    serde_json::from_str::<Value>(&raw).ok()
}

pub fn stop_program_meta_file(client: &RuntimeClient, meta_path: &Path) -> Option<String> {
    let parsed = read_safe_program_meta(meta_path)?;
    let sid = parsed
        .get("id")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty())?
        .to_string();
    let _ = client.delete_path(&format!("/v1/try/{sid}"), &Uuid::new_v4().to_string());
    let _ = fs::remove_file(meta_path);
    Some(sid)
}

struct ScannedProgramTry {
    meta_path: PathBuf,
    id: String,
    entry: String,
    prompt: Option<String>,
    app_map: Option<String>,
}

/// Repo-scoped, symlink-safe scan of `state_dir/programs/*.json` matching a `.prompt.md`
/// or `app-map.json` target (parity with `#3813` `findOpenProgramTriesForTarget`).
pub fn find_open_program_tries_for_target(
    state_dir: &Path,
    root: &Path,
    real_root: &Path,
    cwd: &Path,
    target_word: &str,
) -> Vec<(PathBuf, String, String)> {
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let rel = normalize_candidate_rel(real_root, &real_cwd.join(target_word))
        .unwrap_or_else(|| target_word.trim_start_matches("./").to_string());
    if rel.is_empty() || rel.starts_with("../") {
        return Vec::new();
    }
    scan_repo_program_tries(state_dir, root, real_root)
        .into_iter()
        .filter(|rec| {
            rec.entry == rel
                || rec.prompt.as_deref() == Some(rel.as_str())
                || rec.app_map.as_deref() == Some(rel.as_str())
        })
        .map(|rec| (rec.meta_path, rec.id, rec.entry))
        .collect()
}

/// Repo-scoped, symlink-safe lookup of `state_dir/programs/*.json` by session UUID.
pub fn find_open_program_try_by_id(
    state_dir: &Path,
    root: &Path,
    real_root: &Path,
    session_id: &str,
) -> Option<(PathBuf, String, String)> {
    if Uuid::parse_str(session_id).is_err() {
        return None;
    }
    scan_repo_program_tries(state_dir, root, real_root)
        .into_iter()
        .find(|rec| rec.id == session_id)
        .map(|rec| (rec.meta_path, rec.id, rec.entry))
}

fn scan_repo_program_tries(
    state_dir: &Path,
    root: &Path,
    real_root: &Path,
) -> Vec<ScannedProgramTry> {
    let programs_dir = state_dir.join("programs");
    let Ok(dir_meta) = fs::symlink_metadata(&programs_dir) else {
        return Vec::new();
    };
    if dir_meta.file_type().is_symlink() || !dir_meta.is_dir() {
        return Vec::new();
    }
    let Ok(read_dir) = fs::read_dir(&programs_dir) else {
        return Vec::new();
    };
    let mut names: Vec<String> = read_dir
        .flatten()
        .filter_map(|e| e.file_name().into_string().ok())
        .filter(|n| n.ends_with(".json"))
        .collect();
    names.sort();

    let mut roots_to_check: Vec<&Path> = vec![real_root];
    if root != real_root {
        roots_to_check.push(root);
    }

    let mut out = Vec::new();
    for name in names {
        let meta_path = programs_dir.join(&name);
        let Some(parsed) = read_safe_program_meta(&meta_path) else {
            continue;
        };
        let Some(obj) = parsed.as_object() else {
            continue;
        };
        let Some(id) = obj.get("id").and_then(Value::as_str) else {
            continue;
        };
        if Uuid::parse_str(id).is_err() {
            continue;
        }
        let entry = obj.get("entry").and_then(Value::as_str);
        let prompt = obj.get("prompt").and_then(Value::as_str);
        let Some(entry_key) = entry.or(prompt) else {
            continue;
        };
        let matches_repo = roots_to_check.iter().any(|cand| {
            let expected = format!(
                "{}.json",
                sha256_hex(format!("{}\0{entry_key}", cand.to_string_lossy()).as_bytes())
            );
            name == expected
        });
        if !matches_repo {
            continue;
        }
        out.push(ScannedProgramTry {
            meta_path,
            id: id.to_string(),
            entry: entry_key.to_string(),
            prompt: prompt.map(String::from),
            app_map: obj.get("app_map").and_then(Value::as_str).map(String::from),
        });
    }
    out
}

/// Fail-closed program lint admission (`runtime-client.mjs::inspectProgram`).
/// Sends `/v1/lint` with `lazy_interfaces: true` for all captured `.prompt.md` files.
pub fn inspect_program(
    client: &RuntimeClient,
    captured: &CapturedSource,
    app_map: Option<&str>,
    cap_info: Option<&CapacityInfo>,
) -> Result<Value, (i32, String)> {
    let mut maint = MaintenancePolicyState::new(false, None, None);
    inspect_program_with_maintenance(client, captured, app_map, cap_info, &mut maint)
}

pub fn inspect_program_with_maintenance(
    client: &RuntimeClient,
    captured: &CapturedSource,
    app_map: Option<&str>,
    cap_info: Option<&CapacityInfo>,
    maint: &mut MaintenancePolicyState,
) -> Result<Value, (i32, String)> {
    let mut prompt_paths: Vec<String> = captured
        .sources()
        .iter()
        .filter(|s| s.path().ends_with(".prompt.md"))
        .map(|s| s.path().to_string())
        .collect();
    prompt_paths.sort();
    prompt_paths.dedup();

    let mut req_obj = Map::new();
    req_obj.insert(
        "source_sha256".to_string(),
        Value::String(captured.sha256().to_string()),
    );
    req_obj.insert("complete".to_string(), Value::Bool(true));
    req_obj.insert("tests".to_string(), Value::Array(Vec::new()));
    req_obj.insert(
        "app_maps".to_string(),
        Value::Array(
            app_map
                .map(|m| vec![Value::String(m.to_string())])
                .unwrap_or_default(),
        ),
    );
    append_source_provenance(&mut req_obj, cap_info, captured);
    req_obj.insert("lazy_interfaces".to_string(), Value::Bool(true));
    let supports_blob_sync = capacity_has_feature(cap_info, "blob-sync-v1");
    let (req_id, reply) = loop {
        let attempt_id = Uuid::new_v4().to_string();
        req_obj.insert("requestId".to_string(), Value::String(attempt_id.clone()));
        let req_val = Value::Object(req_obj.clone());
        let r = client
            .post_scoped_job(
                &MultipartJobRequest {
                    command: "lint",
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
            .map_err(|e| (125, e.message().to_string()))?;
        if let Some(details) = extract_post_maintenance(&r) {
            maint
                .wait_or_abort(&details, "try", false, None)
                .map_err(|err| (err.exit_code, err.message))?;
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
        client
            .wait_for_scoped_job(
                &req_id,
                "lint",
                &reply,
                WaitRunOptions {
                    deadline: Some(Instant::now() + Duration::from_secs(120)),
                    poll_ms: None,
                    use_wait_prefer: true,
                    use_sse_events: false,
                },
                |_, _| {},
            )
            .map_err(|e| (125, e.message().to_string()))?
    } else if reply.status() == 200 {
        reply.json().cloned().ok_or_else(|| {
            (
                125,
                "Program lint returned HTTP 200 without JSON.".to_string(),
            )
        })?
    } else {
        let msg = reply
            .json()
            .and_then(|v| v.get("error").and_then(|e| e.get("message")))
            .and_then(Value::as_str)
            .map(|s| redact_secrets(s, &[]))
            .unwrap_or_else(|| {
                format!(
                    "Program lint was refused (HTTP {}). Fix the prompt and run again.",
                    reply.status()
                )
            });
        return Err((125, msg));
    };

    let state = doc.get("state").and_then(Value::as_str).unwrap_or("");
    let res = doc.get("result");
    let lint_complete = res
        .and_then(|r| r.get("report"))
        .and_then(|rep| rep.get("lint"))
        .and_then(|l| l.get("complete"))
        .and_then(Value::as_bool);
    let problems_complete = res
        .and_then(|r| r.get("problems_complete"))
        .and_then(Value::as_bool);
    let fail_closed = lint_fail_closed(&doc, &[], None);
    let has_refused_prompts = res
        .and_then(|r| r.get("report"))
        .and_then(|rep| rep.get("program"))
        .and_then(|p| p.get("refused_prompts"))
        .and_then(Value::as_array)
        .is_some_and(|a| !a.is_empty());
    let has_refusals = res
        .and_then(|r| r.get("refusals"))
        .and_then(Value::as_array)
        .is_some_and(|a| !a.is_empty());

    if state != "passed"
        || (lint_complete != Some(true) && problems_complete != Some(true))
        || fail_closed.is_some()
        || has_refused_prompts
        || has_refusals
    {
        let msg = fail_closed
            .map(|f| f.message)
            .or_else(|| {
                res.and_then(|r| r.get("refusals"))
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                    .and_then(|i| i.get("message"))
                    .and_then(Value::as_str)
                    .map(String::from)
            })
            .or_else(|| {
                res.and_then(|r| r.get("report"))
                    .and_then(|rep| rep.get("program"))
                    .and_then(|p| p.get("refused_prompts"))
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
                    .and_then(|i| i.get("message"))
                    .and_then(Value::as_str)
                    .map(String::from)
            })
            .unwrap_or_else(|| {
                "Program lint did not admit the captured prompts. Fix the prompt or read the saved lint result."
                    .to_string()
            });
        return Err((125, redact_secrets(&msg, &[])));
    }

    if let Some(program_report) = res
        .and_then(|r| r.get("report"))
        .and_then(|rep| rep.get("program"))
    {
        let admitted_prompts = program_report.get("prompts").and_then(Value::as_array);
        let all_admitted = admitted_prompts.is_some_and(|admitted| {
            prompt_paths.iter().all(|p| {
                admitted.iter().any(|item| {
                    item.get("path").and_then(Value::as_str) == Some(p.as_str())
                        && item
                            .get("lint_refusal")
                            .is_none_or(|lr| lr.is_null() || lr == &Value::Bool(false))
                })
            })
        });
        if !all_admitted {
            return Err((
                125,
                "Program lint did not identify every captured prompt. Update the PDD interpreter or fix the captured source before running."
                    .to_string(),
            ));
        }
    }

    Ok(doc)
}

fn load_initial_world_from_data(opts: &ProgramOptions) -> Result<Option<Value>, (i32, String)> {
    let Some(ref df) = opts.data_file else {
        return Ok(None);
    };
    let path = Path::new(df);
    if !path.exists() {
        return Ok(Some(serde_json::json!({})));
    }
    let raw = read_bounded_utf8(path, DEFAULT_MAX_FILE_BYTES, true)
        .map_err(|e| (2, format!("Could not read --data file {df}: {e}")))?;
    let val = serde_json::from_str::<Value>(&raw)
        .map_err(|e| (2, format!("Invalid JSON in --data file {df}: {e}")))?;
    Ok(Some(val))
}

fn story_slug_for_prompt(found: &pdd_core::discovery::DiscoveredProject, rel_path: &str) -> String {
    found
        .tests()
        .iter()
        .find(|t| {
            t.doc()
                .and_then(|d| d.get("steps"))
                .and_then(Value::as_array)
                .is_some_and(|steps| {
                    steps
                        .iter()
                        .any(|s| s.get("entry_path").and_then(Value::as_str) == Some(rel_path))
                })
        })
        .map(|t| t.story().to_string())
        .unwrap_or_else(|| "<STORY>".to_string())
}

#[allow(clippy::too_many_arguments)]
fn open_program_session(
    client: &RuntimeClient,
    captured: &CapturedSource,
    found: &pdd_core::discovery::DiscoveredProject,
    prompt_operand: &str,
    rel_path: &str,
    tab: &str,
    opts: &ProgramOptions,
    initial_world: Option<&Value>,
    cap_info: Option<&CapacityInfo>,
    maint: &mut MaintenancePolicyState,
) -> Result<(String, Value), (i32, String)> {
    let mut req_obj = Map::new();
    req_obj.insert(
        "source_sha256".to_string(),
        Value::String(captured.sha256().to_string()),
    );
    req_obj.insert("entry".to_string(), Value::String(rel_path.to_string()));
    if let Some(mc) = opts.max_calls {
        req_obj.insert("max_calls".to_string(), Value::Number(mc.into()));
    }
    req_obj.insert("tab".to_string(), Value::String(tab.to_string()));
    if let Some(ref am) = opts.app_map {
        req_obj.insert("app_map".to_string(), Value::String(am.clone()));
    }
    if opts.fresh {
        req_obj.insert("fresh".to_string(), Value::Bool(true));
    }
    req_obj.insert("lazy_interfaces".to_string(), Value::Bool(true));
    append_source_provenance(&mut req_obj, cap_info, captured);
    if let Some(w) = initial_world {
        req_obj.insert("initial_world".to_string(), w.clone());
    }
    let supports_blob_sync = capacity_has_feature(cap_info, "blob-sync-v1");
    let (req_id, reply) = loop {
        let attempt_id = Uuid::new_v4().to_string();
        req_obj.insert("requestId".to_string(), Value::String(attempt_id.clone()));
        let req_body = Value::Object(req_obj.clone());
        let r = client
            .post_scoped_job(
                &MultipartJobRequest {
                    command: "try",
                    request_id: &attempt_id,
                    request_json: &req_body,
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

    let open_doc = if matches!(reply.status(), 200 | 202)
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
        let msg = reply
            .json()
            .and_then(|v| v.get("error").and_then(|e| e.get("message")))
            .and_then(Value::as_str)
            .unwrap_or("Prompt Interpreter refused Try open.");
        return Err((4, redact_secrets(msg, &[])));
    } else if reply.status() != 200 {
        return Err((3, format!("Prompt open returned HTTP {}.", reply.status())));
    } else {
        reply
            .json()
            .cloned()
            .ok_or_else(|| (3, "Prompt open returned HTTP 200 without JSON.".to_string()))?
    };

    if open_doc.get("state").and_then(Value::as_str) == Some("refused") {
        let first_refusal = open_doc
            .get("result")
            .and_then(|r| r.get("refusals"))
            .or_else(|| open_doc.get("refusals"))
            .and_then(Value::as_array)
            .and_then(|a| a.first());
        let err_code = open_doc
            .get("reason_code")
            .or_else(|| open_doc.get("error").and_then(|e| e.get("code")))
            .or_else(|| first_refusal.and_then(|i| i.get("code")))
            .and_then(Value::as_str)
            .unwrap_or("");
        let msg = open_doc
            .get("error")
            .and_then(|e| e.get("message"))
            .or_else(|| open_doc.get("reason"))
            .or_else(|| first_refusal.and_then(|i| i.get("message")))
            .and_then(Value::as_str)
            .unwrap_or("Prompt Interpreter refused Try open.");
        if err_code == "admitted-interface-unavailable"
            || msg.contains("admitted-interface-unavailable")
        {
            let story_slug = story_slug_for_prompt(found, rel_path);
            let setup_id = open_doc
                .get("id")
                .or_else(|| open_doc.get("requestId"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .unwrap_or(req_id.as_str());
            return Err((
                125,
                format!(
                    "{}\nFix: Run pdd {story_slug} --cli (or pdd {prompt_operand} --cli) for this prompt. Read the setup result with: pdd test --read {setup_id}.",
                    redact_secrets(msg, &[])
                ),
            ));
        }
        return Err((4, redact_secrets(msg, &[])));
    }

    let Some(sid) =
        extract_try_session_id(&open_doc, Some(reply.retry_request_id().unwrap_or(&req_id)))
    else {
        return Err((
            3,
            "Prompt Interpreter did not return a session ID.".to_string(),
        ));
    };
    Ok((sid, open_doc))
}

/// Interactive standalone `.prompt.md` Try open (`runtime-client.mjs::runProgramTry`).
pub fn run_program_try(
    cwd: &Path,
    prompt_operand: &str,
    opts: &ProgramOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    let Some(root) = git_root(cwd) else {
        write_stderr_safe("No Git project root is available.\n");
        return 2;
    };
    let real_root = fs::canonicalize(&root).unwrap_or_else(|_| root.clone());
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let abs = real_cwd.join(prompt_operand);
    let Some(rel_path) = normalize_candidate_rel(&real_root, &abs) else {
        write_stderr_safe(&format!(
            "Prompt path \"{prompt_operand}\" must be inside this repository.\n"
        ));
        return 2;
    };
    let found = match discover_project(&real_root, false) {
        Ok(f) => f,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };
    let prompt = match read_prompt(
        &real_root,
        found.visible_set(),
        &rel_path,
        found.workspace(),
    ) {
        Ok(p) => p,
        Err(problem) => {
            write_stderr_safe(&format!("{}\n", problem.message()));
            return 2;
        }
    };
    let initial_world = match load_initial_world_from_data(opts) {
        Ok(w) => w,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };
    let captured = match capture_source(
        &real_root,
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
    let state_dir = match resolve_runtime_state_dir(env, Some(&real_root), true, opts.quiet) {
        Ok(d) => d,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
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
    if let Err((code, msg)) = inspect_program_with_maintenance(
        &client,
        &captured,
        opts.app_map.as_deref(),
        cap_info.as_ref(),
        &mut maint,
    ) {
        write_stderr_safe(&format!("{msg}\n"));
        if msg.contains("admitted-interface-unavailable") {
            let story_slug = story_slug_for_prompt(&found, &rel_path);
            write_stderr_safe(&format!(
                "Fix: Run pdd {story_slug} --cli (or pdd {prompt_operand} --cli) for this prompt.\n"
            ));
        }
        return code;
    }
    let default_tab = if is_interface_html_screen_prompt(prompt.text())
        || is_plain_prose_ui_prompt_text(prompt.text())
        || opts.app_map.is_some()
    {
        "screen"
    } else {
        "call"
    };
    let tab = opts.tab.as_deref().unwrap_or(default_tab);
    let meta_path = program_meta_path(&state_dir, &real_root, &rel_path);
    if opts.new_session {
        let _ = stop_program_meta_file(&client, &meta_path);
        if root != real_root {
            let alt_path = program_meta_path(&state_dir, &root, &rel_path);
            let _ = stop_program_meta_file(&client, &alt_path);
        }
    }
    let (sid, open_doc) = match open_program_session(
        &client,
        &captured,
        &found,
        prompt_operand,
        &rel_path,
        tab,
        opts,
        initial_world.as_ref(),
        cap_info.as_ref(),
        &mut maint,
    ) {
        Ok(pair) => pair,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };
    let norm_app_map = opts.app_map.as_deref().map(|raw| {
        normalize_candidate_rel(&real_root, &real_cwd.join(raw))
            .unwrap_or_else(|| raw.trim_start_matches("./").to_string())
    });
    let meta = serde_json::json!({
        "id": sid,
        "root": real_root.to_string_lossy(),
        "entry": rel_path,
        "prompt": rel_path,
        "app_map": norm_app_map,
        "origin": client.origin(),
        "source_sha256": captured.sha256(),
        "updated_at": now_epoch_secs(),
    });
    let _ = write_atomic(
        &meta_path,
        format!(
            "{}\n",
            serde_json::to_string_pretty(&meta).unwrap_or_default()
        )
        .as_bytes(),
    );
    let raw_url = open_doc
        .get("result")
        .and_then(|r| r.get("url"))
        .or_else(|| open_doc.get("url"))
        .and_then(Value::as_str)
        .unwrap_or("");
    if !raw_url.is_empty() {
        let Some(valid_url) = valid_browser_link(raw_url, client.origin(), BrowserLinkKind::Try)
        else {
            write_stderr_safe(&format!(
                "{}\n",
                refused_browser_link_message(raw_url, client.origin())
            ));
            return 3;
        };
        let _ = write_stdout_epipe_safe(&format!("Try: {valid_url}\n"));
        if !opts.no_open {
            let _ = open_url_in_browser(&valid_url, env);
        }
    } else {
        let _ = write_stdout_epipe_safe(&format!("Try session {sid} opened.\n"));
    }
    0
}

/// Direct standalone CLI `.prompt.md` execution (`runtime-client.mjs::runDirectProgram`).
/// Rejects embedded non-CLI prompts offline with exit `125` (`must declare exactly one command-line program`).
pub fn run_direct_program(
    cwd: &Path,
    prompt_operand: &str,
    tail_args: &[String],
    opts: &ProgramOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    let Some(root) = git_root(cwd) else {
        write_stderr_safe("No Git project root is available.\n");
        return 2;
    };
    let real_root = fs::canonicalize(&root).unwrap_or_else(|_| root.clone());
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let abs = real_cwd.join(prompt_operand);
    let Some(rel_path) = normalize_candidate_rel(&real_root, &abs) else {
        write_stderr_safe(&format!(
            "Prompt path \"{prompt_operand}\" must be inside this repository.\n"
        ));
        return 2;
    };
    let found = match discover_project(&real_root, false) {
        Ok(f) => f,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };
    let prompt = match read_prompt(
        &real_root,
        found.visible_set(),
        &rel_path,
        found.workspace(),
    ) {
        Ok(p) => p,
        Err(problem) => {
            write_stderr_safe(&format!("{}\n", problem.message()));
            return 2;
        }
    };

    let cli_entry = match resolve_direct_cli_entry(prompt.text()) {
        Ok(entry) => entry,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };

    let mut stdin_str = String::new();
    if !std::io::IsTerminal::is_terminal(&std::io::stdin()) {
        let _ = std::io::stdin().read_to_string(&mut stdin_str);
    }
    let mut call_input_map = Map::new();
    call_input_map.insert(
        "argv".to_string(),
        Value::Array(tail_args.iter().cloned().map(Value::String).collect()),
    );
    if !stdin_str.is_empty() {
        call_input_map.insert("stdin".to_string(), Value::String(stdin_str));
    }
    let call_input = Value::Object(call_input_map);

    let initial_world = match load_initial_world_from_data(opts) {
        Ok(w) => w,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };
    let captured = match capture_source(
        &real_root,
        &CaptureSourceOptions {
            tests: Some(&[]),
            extra_paths: std::slice::from_ref(&rel_path),
            extra_files: &[],
            app_map: None,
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
    let state_dir = match resolve_runtime_state_dir(env, Some(&real_root), true, opts.quiet) {
        Ok(d) => d,
        Err((code, msg)) => {
            write_stderr_safe(&format!("{msg}\n"));
            return code;
        }
    };

    let meta_path = program_meta_path(&state_dir, &real_root, &rel_path);
    let mut session_meta: Option<Value> = if !opts.new_session && !opts.fresh {
        fs::read_to_string(&meta_path)
            .ok()
            .and_then(|raw| serde_json::from_str::<Value>(&raw).ok())
            .filter(|v| {
                v.get("source_sha256").and_then(Value::as_str) == Some(captured.sha256())
                    && v.get("origin").and_then(Value::as_str) == Some(client.origin())
            })
    } else {
        None
    };
    let mut session_id: Option<String> = session_meta
        .as_ref()
        .and_then(|v| v.get("id").and_then(Value::as_str).map(String::from));

    if let (Some(sid), Some(meta_val)) = (session_id.as_deref(), session_meta.as_mut()) {
        if meta_val.get("pending").is_some() || meta_val.get("world_version").is_some() {
            let data_path = opts.data_file.as_deref().map(Path::new);
            if let Err((code, msg)) = recover_program_action(&client, sid, meta_val, data_path) {
                write_stderr_safe(&format!("{msg}\n"));
                return code;
            }
            let _ = write_atomic(
                &meta_path,
                format!(
                    "{}\n",
                    serde_json::to_string_pretty(meta_val).unwrap_or_default()
                )
                .as_bytes(),
            );
        }
    }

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

    if session_id.is_none() {
        let (cap_info, _) = match check_capacity_with_maintenance(&client, &mut maint, "try", None)
        {
            Ok(pair) => pair,
            Err(err) => {
                write_stderr_safe(&format!("{}\n", err.message));
                return err.exit_code;
            }
        };
        if let Err((code, msg)) = inspect_program_with_maintenance(
            &client,
            &captured,
            None,
            cap_info.as_ref(),
            &mut maint,
        ) {
            write_stderr_safe(&format!("{msg}\n"));
            if msg.contains("admitted-interface-unavailable") {
                let story_slug = story_slug_for_prompt(&found, &rel_path);
                write_stderr_safe(&format!(
                    "Fix: Run pdd {story_slug} --cli (or pdd {prompt_operand} --cli) for this prompt.\n"
                ));
            }
            return code;
        }
        let (sid, _) = match open_program_session(
            &client,
            &captured,
            &found,
            prompt_operand,
            &rel_path,
            "terminal",
            opts,
            initial_world.as_ref(),
            cap_info.as_ref(),
            &mut maint,
        ) {
            Ok(pair) => pair,
            Err((code, msg)) => {
                write_stderr_safe(&format!("{msg}\n"));
                return code;
            }
        };
        let meta = serde_json::json!({
            "id": sid,
            "root": real_root.to_string_lossy(),
            "entry": rel_path,
            "prompt": rel_path,
            "app_map": opts.app_map,
            "origin": client.origin(),
            "source_sha256": captured.sha256(),
            "updated_at": now_epoch_secs(),
        });
        let _ = write_atomic(
            &meta_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&meta).unwrap_or_default()
            )
            .as_bytes(),
        );
        session_id = Some(sid);
    }

    let sid = session_id.expect("session created");
    let call_req_id = Uuid::new_v4().to_string();
    let mut call_payload = serde_json::json!({
        "requestId": call_req_id,
        "prompt": rel_path,
        "operation": cli_entry.operation,
        "input": call_input,
    });
    if opts.fresh {
        call_payload["fresh"] = Value::Bool(true);
    }
    let call_path = format!("/v1/try/{sid}/call");
    let reply = match client.post_json_with_prefer(&call_path, Some(15), &call_payload) {
        Ok(r) => r,
        Err(e) => {
            write_stderr_safe(&format!("{}\n", e.message()));
            return e.exit_code();
        }
    };
    let doc = if matches!(reply.status(), 200 | 202)
        && reply
            .json()
            .and_then(|v| v.get("state"))
            .and_then(Value::as_str)
            .is_some_and(|s| matches!(s, "queued" | "running"))
    {
        match client.wait_for_run_reply(
            &call_req_id,
            "call",
            &reply,
            WaitRunOptions {
                deadline: Some(Instant::now() + Duration::from_secs(180)),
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
            .unwrap_or("Prompt call was refused.");
        write_stderr_safe(&format!("{}\n", redact_secrets(msg, &[])));
        return 4;
    } else if reply.status() != 200 {
        write_stderr_safe(&format!("Prompt call returned HTTP {}.\n", reply.status()));
        return 3;
    } else {
        let Some(d) = reply.json().cloned() else {
            write_stderr_safe(&format!(
                "Prompt call returned HTTP {} without JSON.\n",
                reply.status()
            ));
            return 3;
        };
        d
    };

    let res = doc.get("result").unwrap_or(&doc);
    let report = res.get("report");
    if let Some(ref df) = opts.data_file {
        if let Some(world) = res
            .get("world")
            .or_else(|| report.and_then(|r| r.get("world")))
        {
            let _ = write_atomic(
                Path::new(df),
                format!(
                    "{}\n",
                    serde_json::to_string_pretty(world).unwrap_or_default()
                )
                .as_bytes(),
            );
        }
    }

    let prog_error = res
        .get("program_error")
        .or_else(|| res.get("error"))
        .or_else(|| report.and_then(|r| r.get("program_error").or_else(|| r.get("error"))))
        .or_else(|| doc.get("program_error"))
        .filter(|v| !v.is_null());
    if let Some(err_val) = prog_error {
        let msg = err_val
            .get("message")
            .or_else(|| err_val.get("code"))
            .and_then(Value::as_str)
            .map(String::from)
            .unwrap_or_else(|| serde_json::to_string(err_val).unwrap_or_default());
        write_stderr_safe(&format!("{}\n", redact_secrets(&msg, &[])));
        return 1;
    }
    if matches!(
        doc.get("state").and_then(Value::as_str),
        Some("refused" | "failed")
    ) {
        let msg = doc
            .get("error")
            .and_then(|e| e.get("message"))
            .or_else(|| report.and_then(|r| r.get("error_code")))
            .and_then(Value::as_str)
            .unwrap_or("Prompt call failed.");
        write_stderr_safe(&format!("{}\n", redact_secrets(msg, &[])));
        return if doc.get("state").and_then(Value::as_str) == Some("refused") {
            4
        } else {
            1
        };
    }

    let prog_res = res
        .get("program_result")
        .or_else(|| res.get("output"))
        .or_else(|| report.and_then(|r| r.get("program_result").or_else(|| r.get("output"))))
        .unwrap_or(res);
    if let Some(out) = prog_res.get("stdout").and_then(Value::as_str) {
        let _ = write_stdout_epipe_safe(out);
    }
    if let Some(err) = prog_res.get("stderr").and_then(Value::as_str) {
        write_stderr_safe(err);
    }
    let code = prog_res
        .get("exit_code")
        .and_then(Value::as_i64)
        .unwrap_or(0) as i32;
    if opts.show_data {
        if let Some(world) = res.get("world") {
            write_stderr_safe(&format!(
                "Data: {}\n",
                serde_json::to_string(world).unwrap_or_default()
            ));
        }
    }
    let _ = cli_entry.plain_prose;
    code
}

fn pct_encode_query(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for b in raw.bytes() {
        if b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.' | b'~') {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{:02X}", b));
        }
    }
    out
}

/// Parse `<32-hex-epoch>:<positive-seq>` program world version (`runtime-client.mjs:7413`).
pub fn parse_program_version(value: &str) -> Option<(&str, u64)> {
    let (epoch, seq_str) = value.split_once(':')?;
    if epoch.len() != 32
        || !epoch
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return None;
    }
    if seq_str.is_empty()
        || seq_str.starts_with('0')
        || !seq_str.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let seq = seq_str.parse::<u64>().ok()?;
    if seq == 0 {
        return None;
    }
    Some((epoch, seq))
}

fn read_saved_world(data_path: Option<&Path>) -> Option<Value> {
    let path = data_path?;
    let raw = fs::read_to_string(path).ok()?;
    serde_json::from_str(&raw).ok()
}

/// Sync exact committed program world via `GET /v1/try/{id}/world?after=...`
/// (`@promptdriven/runtime-client@2.0.0` `runtime-client.mjs:7420-7434`).
pub fn sync_program_world(
    client: &RuntimeClient,
    session_id: &str,
    record: &mut Value,
    data_path: Option<&Path>,
) -> Result<(), (i32, String)> {
    let after = record
        .get("world_version")
        .and_then(Value::as_str)
        .unwrap_or("0");
    let path = format!(
        "/v1/try/{session_id}/world?after={}",
        pct_encode_query(after)
    );
    let mut reply = client
        .get_json(&path, None)
        .map_err(|e| (e.exit_code(), e.message().to_string()))?;

    let cursor_reset = reply.status() == 409
        && reply
            .json()
            .and_then(|v| v.get("error").and_then(|e| e.get("code")))
            .and_then(Value::as_str)
            == Some("world-cursor-reset");
    if cursor_reset {
        let reset_path = format!("/v1/try/{session_id}/world?after=0");
        reply = client
            .get_json(&reset_path, None)
            .map_err(|e| (e.exit_code(), e.message().to_string()))?;
        if let Some(obj) = record.as_object_mut() {
            obj.insert("world_version".to_string(), Value::Null);
        }
    }

    let prior_str = record
        .get("world_version")
        .and_then(Value::as_str)
        .map(String::from);
    let prior = prior_str.as_deref().and_then(parse_program_version);

    if reply.status() == 204 && prior.is_some() {
        return Ok(());
    }

    let reply_version_str = reply
        .json()
        .and_then(|v| v.get("version"))
        .and_then(Value::as_str);
    let version = reply_version_str.and_then(parse_program_version);
    let world = reply
        .json()
        .and_then(|v| v.get("world"))
        .filter(|w| w.is_object());

    let (Some((ver_epoch, ver_seq)), Some(ver_str), Some(world_val)) =
        (version, reply_version_str, world)
    else {
        return Err((
            3,
            "The current exact program world is not confirmed. The last saved data is kept; read this session again."
                .to_string(),
        ));
    };
    if reply.status() != 200 {
        return Err((
            3,
            "The current exact program world is not confirmed. The last saved data is kept; read this session again."
                .to_string(),
        ));
    }

    if let Some((prior_epoch, prior_seq)) = prior {
        if prior_epoch == ver_epoch && ver_seq < prior_seq {
            return Err((
                3,
                "An older program world was refused. The last saved data is kept.".to_string(),
            ));
        }
        if prior_str.as_deref() == Some(ver_str) {
            if let Some(saved) = read_saved_world(data_path) {
                if saved != *world_val {
                    return Err((
                        3,
                        "The same program version returned different data. The last saved data is kept."
                            .to_string(),
                    ));
                }
            }
        }
        if prior_epoch != ver_epoch {
            return Err((
                3,
                "The program world epoch changed without a reset response. Read this session again."
                    .to_string(),
            ));
        }
    }

    if let Some(path) = data_path {
        let _ = write_atomic(
            path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(world_val).unwrap_or_default()
            )
            .as_bytes(),
        );
    }
    if let Some(obj) = record.as_object_mut() {
        obj.insert(
            "world_version".to_string(),
            Value::String(ver_str.to_string()),
        );
    }
    Ok(())
}

/// Recover an unconfirmed pending program call or Screen action without ever repeating it
/// (`@promptdriven/runtime-client@2.0.0` `runtime-client.mjs:7448-7459`):
/// - `kind == "call"`: polls `GET /v1/runs/{pending.id}`
/// - otherwise (screen): polls `GET /v1/try/{id}/screen/api/action?id={pending.id}`
pub fn recover_program_action(
    client: &RuntimeClient,
    session_id: &str,
    record: &mut Value,
    data_path: Option<&Path>,
) -> Result<(), (i32, String)> {
    let Some(pending) = record.get("pending").cloned() else {
        return sync_program_world(client, session_id, record, data_path);
    };
    let pending_kind = pending
        .get("kind")
        .and_then(Value::as_str)
        .unwrap_or("screen")
        .to_string();
    let pending_id = pending
        .get("id")
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();

    if pending.get("terminal").is_none() {
        if pending_kind == "call" {
            let reply = client
                .get_json(&format!("/v1/runs/{}", pct_encode_query(&pending_id)), None)
                .map_err(|e| (e.exit_code(), e.message().to_string()))?;
            let confirmed = reply.status() == 200
                && reply.json().is_some_and(|j| {
                    j.get("id").and_then(Value::as_str) == Some(pending_id.as_str())
                        && j.get("session_id")
                            .and_then(Value::as_str)
                            .is_none_or(|s| s == session_id)
                        && j.get("state").and_then(Value::as_str).is_some_and(|st| {
                            matches!(st, "passed" | "failed" | "refused" | "not_run")
                        })
                        && j.get("result")
                            .and_then(|r| r.get("world"))
                            .is_some_and(Value::is_object)
                });
            if !confirmed {
                return Err((
                    3,
                    format!(
                        "Program action {pending_id} is not confirmed. Its original ID is kept; no action was repeated."
                    ),
                ));
            }
        } else {
            let action_path = format!(
                "/v1/try/{session_id}/screen/api/action?id={}",
                pct_encode_query(&pending_id)
            );
            let reply = client
                .get_json(&action_path, None)
                .map_err(|e| (e.exit_code(), e.message().to_string()))?;
            let confirmed = reply.status() == 200
                && reply.json().is_some_and(|j| {
                    j.get("action").is_some_and(|a| {
                        a.get("action_id").and_then(Value::as_str) == Some(pending_id.as_str())
                            && a.get("verdict")
                                .and_then(Value::as_str)
                                .is_some_and(|v| matches!(v, "passed" | "failed" | "refused"))
                    })
                });
            if !confirmed {
                return Err((
                    3,
                    format!(
                        "Program action {pending_id} is not confirmed. Its original ID is kept; no action was repeated."
                    ),
                ));
            }
        }
    }

    sync_program_world(client, session_id, record, data_path)?;
    if let Some(obj) = record.as_object_mut() {
        obj.remove("pending");
    }
    Ok(())
}
