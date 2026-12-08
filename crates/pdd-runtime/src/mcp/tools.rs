//! MCP tool definitions and execution handlers for `pdd mcp` (`0.1.54` + `try-mcp.mjs` parity).
//! Exact required tool order:
//!   `["try_open", "try_state", "try_run", "try_observe", "try_check", "try_save_case"]`.

use crate::client::archive::{capture_source, CaptureSourceOptions};
use crate::client::auth::{now_epoch_secs, resolve_state_dir, sha256_hex};
use crate::client::state::{load_repo_state, save_repo_state};
use crate::client::{
    append_source_provenance, extract_try_session_id, MultipartJobRequest, RuntimeClient,
};
use crate::direct::doors::save_door_case_to_repo;
use crate::mcp::judge::{RecordedRun, RunJudge};
use pdd_core::discovery::{discover_project, select_tests, MatchedTest};
use pdd_core::scenario::{compile_scenario_text, needs_scenario_compile};
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_root;
use pdd_infra::redact::redact_secrets;
use percent_encoding::{utf8_percent_encode, AsciiSet, NON_ALPHANUMERIC};

const URI_COMPONENT_ENCODE_SET: &AsciiSet = &NON_ALPHANUMERIC
    .remove(b'-')
    .remove(b'_')
    .remove(b'.')
    .remove(b'~');
use serde_json::{Map, Value};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use uuid::Uuid;

pub const MCP_TOOL_NAMES: &[&str] = &[
    "try_open",
    "try_state",
    "try_run",
    "try_observe",
    "try_check",
    "try_save_case",
];

fn tool_schema(extra_props: Value, required: &[&str]) -> Value {
    let mut props = Map::new();
    props.insert("story".to_string(), serde_json::json!({ "type": "string" }));
    if let Some(obj) = extra_props.as_object() {
        for (k, v) in obj {
            props.insert(k.clone(), v.clone());
        }
    }
    let mut schema = Map::new();
    schema.insert("type".to_string(), Value::String("object".to_string()));
    schema.insert("properties".to_string(), Value::Object(props));
    if !required.is_empty() {
        schema.insert(
            "required".to_string(),
            Value::Array(
                required
                    .iter()
                    .map(|s| Value::String((*s).to_string()))
                    .collect(),
            ),
        );
    }
    schema.insert("additionalProperties".to_string(), Value::Bool(false));
    Value::Object(schema)
}

pub fn list_mcp_tools() -> Vec<Value> {
    let specs: Vec<(&str, &str, Value, bool, &[&str])> = vec![
        (
            "try_open",
            "Open or reuse the current repo and Story Try, or pass try_id to bind only an existing running simulation without opening or reopening one. Returns its entries, data and budget. No prompt approval.",
            serde_json::json!({ "try_id": { "type": "string" } }),
            false,
            &[],
        ),
        (
            "try_state",
            "Read current Try data, entries and schemas, Story criteria, test inputs, runs, budget and progress. Opens a missing Try only when try_id is omitted.",
            serde_json::json!({ "try_id": { "type": "string" } }),
            false,
            &[],
        ),
        (
            "try_run",
            "Run one action on the Try, spending its existing AI call budget. Pass try_id to require that exact running Try without opening or reopening one. Use entry and input, or exact CLI argv. Declared entry errors return structured error outcomes; every run appears on the Try page.",
            serde_json::json!({
                "try_id": { "type": "string" },
                "entry": { "type": "string" },
                "input": { "type": "object", "additionalProperties": true },
                "argv": { "type": "array", "items": { "type": "string" } }
            }),
            false,
            &[],
        ),
        (
            "try_observe",
            "Read call state and session state for run_id on try_id without opening, reopening, recovering or replaying a run. Works while the session is running, paused or stopped.",
            serde_json::json!({
                "try_id": { "type": "string" },
                "run_id": { "type": "string" }
            }),
            true,
            &["try_id", "run_id"],
        ),
        (
            "try_check",
            "Compare a confirmed run with the Story tests, with honest limits and first differences. No AI calls.",
            serde_json::json!({
                "try_id": { "type": "string" },
                "run_id": { "type": "string" }
            }),
            true,
            &[],
        ),
        (
            "try_save_case",
            "Save a confirmed run as an exact observed-result case. Or apply a retained pending_id with closed_editor_for: obtain the person\u{2019}s actual confirmation that this exact original test is closed and handed over until apply finishes; generic tool approval is insufficient. Review its expectation and starting data; saving does not approve correctness.",
            serde_json::json!({
                "try_id": { "type": "string" },
                "run_id": { "type": "string" },
                "criterion_id": { "type": "string" },
                "name": { "type": "string" },
                "pending_id": { "type": "string", "pattern": "^[0-9a-f]{64}\\.[0-9a-f]{64}$" },
                "closed_editor_for": { "type": "string", "minLength": 1 }
            }),
            false,
            &[],
        ),
    ];

    specs
        .into_iter()
        .map(|(name, description, props, read_only, required)| {
            serde_json::json!({
                "name": name,
                "description": description,
                "inputSchema": tool_schema(props, required),
                "annotations": {
                    "readOnlyHint": read_only,
                    "destructiveHint": false,
                    "idempotentHint": name != "try_run",
                    "openWorldHint": false,
                }
            })
        })
        .collect()
}

fn is_non_empty_str(v: &Value) -> bool {
    v.as_str().is_some_and(|s| !s.is_empty())
}

fn is_valid_pending_id(s: &str) -> bool {
    let Some((left, right)) = s.split_once('.') else {
        return false;
    };
    left.len() == 64
        && right.len() == 64
        && left.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        && right
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_valid_sha256(s: &str) -> Option<String> {
    if s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()) {
        Some(s.to_ascii_lowercase())
    } else {
        None
    }
}

fn is_valid_engine_sha(s: &str) -> Option<String> {
    if (8..=40).contains(&s.len()) && s.bytes().all(|b| b.is_ascii_hexdigit()) {
        Some(s.to_ascii_lowercase())
    } else {
        None
    }
}

/// Strictly validate tool name, required arguments, unknown arguments, types, and cross-field rules
/// matching `try-mcp.mjs:26-49`.
pub fn validate_tool_args(name: &str, args: &Map<String, Value>) -> Result<(), String> {
    let tools = list_mcp_tools();
    let Some(tool) = tools
        .iter()
        .find(|t| t.get("name").and_then(Value::as_str) == Some(name))
    else {
        return Err(format!("Unknown tool {name}."));
    };
    let schema = &tool["inputSchema"];
    if let Some(required) = schema.get("required").and_then(Value::as_array) {
        for req in required {
            if let Some(key) = req.as_str() {
                if !args.contains_key(key) {
                    return Err(format!("Missing required argument {key}."));
                }
            }
        }
    }
    let props = schema
        .get("properties")
        .and_then(Value::as_object)
        .expect("properties");
    for (key, value) in args {
        let Some(prop) = props.get(key) else {
            return Err(format!("Unknown argument {key}."));
        };
        let ty = prop.get("type").and_then(Value::as_str).unwrap_or("");
        let ok = match ty {
            "string" => is_non_empty_str(value),
            "object" => value.is_object(),
            "array" => value
                .as_array()
                .is_some_and(|arr| arr.iter().all(Value::is_string)),
            _ => true,
        };
        if !ok {
            return Err(format!("Invalid {key}."));
        }
    }

    if name == "try_run" {
        if args.contains_key("argv") {
            if args.contains_key("entry") || args.contains_key("input") {
                return Err("Choose argv, or entry and input.".to_string());
            }
        } else if !args.get("entry").is_some_and(is_non_empty_str)
            || !args.get("input").is_some_and(Value::is_object)
        {
            return Err("Give entry and input, or argv.".to_string());
        }
    }

    if name == "try_save_case"
        && (args.contains_key("pending_id") || args.contains_key("closed_editor_for"))
    {
        if !args.get("pending_id").is_some_and(is_non_empty_str)
            || !args.get("closed_editor_for").is_some_and(is_non_empty_str)
        {
            return Err(
                "Give both pending_id and closed_editor_for for retained-case application."
                    .to_string(),
            );
        }
        let pid = args["pending_id"].as_str().unwrap_or("");
        if !is_valid_pending_id(pid) {
            return Err("Invalid pending_id.".to_string());
        }
        if ["story", "try_id", "run_id", "criterion_id", "name"]
            .iter()
            .any(|k| args.contains_key(*k))
        {
            return Err(
                "Pending application accepts only pending_id and closed_editor_for.".to_string(),
            );
        }
    }
    Ok(())
}

fn recorded_case_note(scope: &str, covered: usize, total: usize) -> String {
    let prefix = match scope {
        "original-story" => format!(
            "Recorded case; covers {covered} of {total} Story criteria.{}",
            if total > 1 {
                " Complete coverage before pdd test."
            } else {
                ""
            }
        ),
        "retained-scenario" => format!(
            "Recorded case; references {covered} of {total} retained scenario criteria. Whole-Story coverage is unavailable. Complete coverage before pdd test."
        ),
        _ => "Recorded case; criterion coverage is unavailable. Complete coverage before pdd test."
            .to_string(),
    };
    format!(
        "{prefix} This records observed output; review its expectation and saved-data setup before replaying."
    )
}

fn pct(s: &str) -> String {
    utf8_percent_encode(s, URI_COMPONENT_ENCODE_SET).to_string()
}

/// Compile a Short JSON scenario in-memory (`#3685` `withScenarioOverlay` equivalent) so cold
/// Short JSON scenarios always have compiled v1 `criteria`, `steps`, and `initial_world`.
fn compiled_scenario_doc(real_root: &Path, test: &MatchedTest) -> Result<Value, String> {
    if let Some(doc) = test.doc() {
        if !needs_scenario_compile(doc) {
            return Ok(doc.clone());
        }
    }
    let raw_bytes = match read_regular_bytes(real_root, test.path(), DEFAULT_MAX_FILE_BYTES, false)
    {
        ReadStatus::Ok(b) => b,
        _ => return Err(format!("Scenario {} could not be read.", test.path())),
    };
    let raw_text = String::from_utf8(raw_bytes)
        .map_err(|_| format!("Scenario {} is not valid UTF-8.", test.path()))?;
    let story_source = test.story_source().map(String::from).or_else(|| {
        test.story_path().and_then(|sp| {
            match read_regular_bytes(real_root, sp, DEFAULT_MAX_FILE_BYTES, false) {
                ReadStatus::Ok(b) => String::from_utf8(b).ok(),
                _ => None,
            }
        })
    });
    let compiled = compile_scenario_text(
        &raw_text,
        test.path(),
        test.story_path(),
        story_source.as_deref(),
    )
    .map_err(|e| format!("{}: {e}", test.path()))?;
    if let Some(refusal) = compiled.refusal() {
        return Err(format!(
            "{}: {}: {}",
            test.path(),
            refusal.section(),
            refusal.message()
        ));
    }
    Ok(compiled.doc().clone())
}

struct TryOwnerView {
    root: PathBuf,
    test_path: String,
    story_title: String,
    story_path: Option<String>,
    scenario_doc: Value,
    try_id: String,
    url: String,
    source_sha256: Option<String>,
    engine_sha: Option<String>,
    server_commit: Option<String>,
    model: Value,
    data: Option<Value>,
    data_error: Option<String>,
    actions: Option<Value>,
}

struct SessionState {
    judge: RunJudge,
    runs: Vec<RecordedRun>,
    unknown: bool,
}

pub struct McpToolContext {
    cwd: PathBuf,
    env: BTreeMap<String, String>,
    sessions: HashMap<String, SessionState>,
    last_active_url: Option<String>,
}

impl McpToolContext {
    pub fn new(cwd: PathBuf, env: BTreeMap<String, String>) -> Self {
        Self {
            cwd,
            env,
            sessions: HashMap::new(),
            last_active_url: None,
        }
    }

    fn resolve_repo_root(&self) -> Result<PathBuf, String> {
        let root = git_root(&self.cwd)
            .ok_or_else(|| "No Git project root is available for pdd mcp.".to_string())?;
        Ok(fs::canonicalize(&root).unwrap_or(root))
    }

    pub fn call_tool(&mut self, name: &str, args: &Map<String, Value>) -> Result<Value, String> {
        validate_tool_args(name, args)?;
        match name {
            "try_open" => self.tool_open_or_state(args),
            "try_state" => self.tool_open_or_state(args),
            "try_run" => self.tool_try_run(args),
            "try_observe" => self.tool_try_observe(args),
            "try_check" => self.tool_try_check(args),
            "try_save_case" => self.tool_try_save_case(args),
            other => Err(format!("Unknown tool {other}.")),
        }
    }

    fn read_try_owner(
        &mut self,
        story_arg: Option<&str>,
        try_id_arg: Option<&str>,
    ) -> Result<TryOwnerView, String> {
        let real_root = self.resolve_repo_root()?;
        let state_dir = resolve_state_dir(&self.env)?;
        let found = discover_project(&real_root, story_arg.is_none())
            .map_err(|e| e.message().to_string())?;
        let mut repo_state = load_repo_state(&state_dir, &real_root);
        let client = RuntimeClient::from_env(&self.env).map_err(|e| e.message().to_string())?;

        // Branch 1: explicit `try_id` — bind ONLY an existing running Try (NEVER open or reopen!).
        if let Some(tid) = try_id_arg {
            let saved_entry = repo_state
                .tries
                .iter()
                .find(|(_, rec)| rec.get("id").and_then(Value::as_str) == Some(tid))
                .map(|(k, v)| (k.clone(), v.clone()));

            let matched_test = if let Some((ref path, _)) = saved_entry {
                found.tests().iter().find(|t| t.path() == path).cloned()
            } else if let Some(s) = story_arg {
                let sel = select_tests(&found, &[s.to_string()]);
                sel.selected().first().cloned()
            } else if found.tests().len() == 1 {
                found.tests().first().cloned()
            } else {
                None
            };

            if let Some((_, ref rec)) = saved_entry {
                if let Some(owner_login) = rec.get("login").and_then(Value::as_str) {
                    if !owner_login.is_empty()
                        && owner_login != "unknown"
                        && client.login() != "unknown"
                        && owner_login != client.login()
                    {
                        return Err(format!(
                            "This Try belongs to {owner_login}. Run: gh auth switch -u {owner_login}"
                        ));
                    }
                }
            }

            let model_reply = client
                .get_json(&format!("/v1/try/{}/model", pct(tid)), None)
                .map_err(|e| e.message().to_string())?;
            if model_reply.status() != 200 {
                let err_msg = model_reply
                    .json()
                    .and_then(|v| v.get("error").and_then(|e| e.get("message")))
                    .and_then(Value::as_str)
                    .map(|s| redact_secrets(s, &[]))
                    .unwrap_or_else(|| {
                        format!(
                            "The Try model could not be read (HTTP {}). Read this Try again; no new run was sent.",
                            model_reply.status()
                        )
                    });
                return Err(err_msg);
            }
            let model_doc = model_reply
                .json()
                .cloned()
                .filter(|v| v.get("entries").is_some_and(Value::is_array))
                .ok_or_else(|| {
                    "The Try model could not be read. Read this Try again; no new run was sent."
                        .to_string()
                })?;

            let state_reply = client
                .get_json(&format!("/v1/try/{}/state", pct(tid)), None)
                .map_err(|e| e.message().to_string())?;
            let state_doc = state_reply.json().cloned();
            let (data, data_error) = if state_reply.status() == 200
                && state_doc
                    .as_ref()
                    .and_then(Value::as_object)
                    .is_some_and(|o| o.contains_key("world"))
            {
                (
                    state_doc.as_ref().and_then(|d| d.get("world")).cloned(),
                    None,
                )
            } else {
                (
                    None,
                    Some(format!(
                        "Current saved data unavailable (HTTP {}); no initial data was substituted.",
                        state_reply.status()
                    )),
                )
            };

            let actions = state_doc
                .as_ref()
                .and_then(|d| d.get("actions"))
                .filter(|a| a.is_array())
                .cloned();

            let (test_path, story_title, story_path, scenario_doc) = if let Some(ref t) =
                matched_test
            {
                let doc = saved_entry
                    .as_ref()
                    .and_then(|(_, r)| r.get("seed_scenario").cloned())
                    .unwrap_or_else(|| compiled_scenario_doc(&real_root, t).unwrap_or(Value::Null));
                (
                    t.path().to_string(),
                    t.story().to_string(),
                    t.story_path().map(String::from),
                    doc,
                )
            } else if let Some((ref p, ref rec)) = saved_entry {
                (
                    p.clone(),
                    rec.get("story")
                        .and_then(Value::as_str)
                        .unwrap_or(p)
                        .to_string(),
                    rec.get("story_path")
                        .and_then(Value::as_str)
                        .map(String::from),
                    rec.get("seed_scenario")
                        .cloned()
                        .unwrap_or_else(|| serde_json::json!({ "criteria": [], "steps": [] })),
                )
            } else {
                (
                    String::new(),
                    story_arg.unwrap_or("").to_string(),
                    None,
                    serde_json::json!({ "criteria": [], "steps": [] }),
                )
            };

            let rec_ref = saved_entry.as_ref().map(|(_, r)| r);
            let source_sha256 = model_doc
                .get("source_sha256")
                .and_then(Value::as_str)
                .and_then(is_valid_sha256)
                .or_else(|| {
                    state_doc
                        .as_ref()
                        .and_then(|d| d.get("source_sha256"))
                        .and_then(Value::as_str)
                        .and_then(is_valid_sha256)
                })
                .or_else(|| {
                    rec_ref
                        .and_then(|r| r.get("source_sha256"))
                        .and_then(Value::as_str)
                        .and_then(is_valid_sha256)
                });
            let engine_sha = model_doc
                .get("engine_sha")
                .and_then(Value::as_str)
                .and_then(is_valid_engine_sha)
                .or_else(|| {
                    state_doc
                        .as_ref()
                        .and_then(|d| d.get("engine_sha"))
                        .and_then(Value::as_str)
                        .and_then(is_valid_engine_sha)
                })
                .or_else(|| {
                    rec_ref
                        .and_then(|r| r.get("engine_sha"))
                        .and_then(Value::as_str)
                        .and_then(is_valid_engine_sha)
                });
            let server_commit = model_doc
                .get("server_commit")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(String::from)
                .or_else(|| {
                    state_doc
                        .as_ref()
                        .and_then(|d| d.get("server_commit").or_else(|| d.get("service_sha")))
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(String::from)
                })
                .or_else(|| {
                    rec_ref
                        .and_then(|r| r.get("server_commit"))
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(String::from)
                });
            let url = rec_ref
                .and_then(|r| r.get("url"))
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();

            return Ok(TryOwnerView {
                root: real_root,
                test_path,
                story_title,
                story_path,
                scenario_doc,
                try_id: tid.to_string(),
                url,
                source_sha256,
                engine_sha,
                server_commit,
                model: model_doc,
                data,
                data_error,
                actions,
            });
        }

        // Branch 2: `try_id` omitted — select Story, reuse open Try or open a new one!
        let open_tests: Vec<MatchedTest> = found
            .tests()
            .iter()
            .filter(|t| repo_state.tries.contains_key(t.path()))
            .cloned()
            .collect();
        let mut selected: Vec<MatchedTest> = match story_arg {
            None => {
                if open_tests.len() == 1 {
                    open_tests
                } else {
                    found.tests().to_vec()
                }
            }
            Some(word) => select_tests(&found, &[word.to_string()])
                .selected()
                .to_vec(),
        };
        if selected.len() > 1 {
            let live: Vec<MatchedTest> = selected
                .iter()
                .filter(|t| repo_state.tries.contains_key(t.path()))
                .cloned()
                .collect();
            if live.len() == 1 {
                selected = live;
            }
        }
        if selected.len() != 1 {
            let avail: Vec<String> = found
                .tests()
                .iter()
                .map(|t| format!("{} ({})", t.story(), t.path()))
                .collect();
            let suffix = story_arg
                .map(|s| format!(" matching \"{s}\""))
                .unwrap_or_default();
            return Err(format!(
                "Choose one Story{suffix}. Available: {}.",
                if avail.is_empty() {
                    "none".to_string()
                } else {
                    avail.join(", ")
                }
            ));
        }
        let test = &selected[0];
        // Compile Short JSON scenario in-memory (#3685) AND capture source archive!
        let compiled_doc = compiled_scenario_doc(&real_root, test)?;
        let captured = capture_source(
            &real_root,
            &CaptureSourceOptions {
                tests: Some(&[test.path().to_string()]),
                extra_paths: &[],
                extra_files: &[],
                app_map: None,
                exclude_fixture_projects: story_arg.is_none(),
            },
        )
        .map_err(|e| e.message().to_string())?;

        let open_new = |repo_st: &mut crate::client::state::RepoState| -> Result<Value, String> {
            let cap_info = client.check_capacity().ok().flatten();
            let req_id = Uuid::new_v4().to_string();
            // Exact closed-schema `/v1/try` payload (NO `client_version`!).
            let mut req_obj = Map::new();
            req_obj.insert("requestId".to_string(), Value::String(req_id.clone()));
            req_obj.insert(
                "source_sha256".to_string(),
                Value::String(captured.sha256().to_string()),
            );
            req_obj.insert("seed".to_string(), Value::String(test.path().to_string()));
            req_obj.insert("tab".to_string(), Value::String("call".to_string()));
            req_obj.insert("lazy_interfaces".to_string(), Value::Bool(true));
            append_source_provenance(&mut req_obj, cap_info.as_ref(), &captured);
            let req_val = Value::Object(req_obj);

            let supports_blob_sync =
                crate::client::capacity_has_feature(cap_info.as_ref(), "blob-sync-v1");
            let reply = client
                .post_scoped_job(
                    &MultipartJobRequest {
                        command: "try",
                        request_id: &req_id,
                        request_json: &req_val,
                        tar_bytes: captured.tar_bytes(),
                        prefer_wait_secs: Some(25),
                        accept_sse: false,
                    },
                    &captured,
                    supports_blob_sync,
                    false,
                    true,
                )
                .map_err(|e| e.message().to_string())?;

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
                        crate::client::WaitRunOptions {
                            deadline: Some(Instant::now() + Duration::from_secs(120)),
                            poll_ms: Some(200),
                            use_wait_prefer: true,
                            use_sse_events: false,
                        },
                        |_, _| {},
                    )
                    .map_err(|e| e.message().to_string())?
            } else {
                reply.json().cloned().ok_or_else(|| {
                    format!("try_open returned HTTP {} without JSON.", reply.status())
                })?
            };

            if matches!(reply.status(), 400 | 413 | 415 | 422)
                || doc.get("state").and_then(Value::as_str) == Some("refused")
            {
                let msg = doc
                    .get("error")
                    .and_then(|e| e.get("message").or_else(|| e.get("code")))
                    .or_else(|| doc.get("reason"))
                    .and_then(Value::as_str)
                    .unwrap_or("The Try could not open.");
                return Err(redact_secrets(msg, &[]));
            }

            let sid =
                extract_try_session_id(&doc, Some(reply.retry_request_id().unwrap_or(&req_id)))
                    .ok_or_else(|| {
                        "Prompt Interpreter did not return a Try session ID.".to_string()
                    })?;
            let res = doc.get("result").unwrap_or(&doc);
            let url = res
                .get("url")
                .or_else(|| doc.get("url"))
                .and_then(Value::as_str)
                .and_then(|u| {
                    crate::client::valid_browser_link(
                        u,
                        client.origin(),
                        crate::client::BrowserLinkKind::Try,
                    )
                })
                .unwrap_or_default();
            let engine_sha = doc
                .get("engine_sha")
                .or_else(|| res.get("engine_sha"))
                .and_then(Value::as_str)
                .and_then(is_valid_engine_sha);
            let server_commit = doc
                .get("server_commit")
                .or_else(|| doc.get("service_sha"))
                .or_else(|| res.get("server_commit"))
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
                .map(String::from);

            let rec = serde_json::json!({
                "id": sid,
                "url": url,
                "test": test.path(),
                "story": test.story(),
                "story_path": test.story_path(),
                "origin": client.origin(),
                "login": client.login(),
                "source_sha256": captured.sha256(),
                "engine_sha": engine_sha,
                "server_commit": server_commit,
                "seed_scenario": compiled_doc,
                "updated_at": now_epoch_secs(),
            });
            repo_st.tries.insert(test.path().to_string(), rec.clone());
            let _ = save_repo_state(&state_dir, &real_root, repo_st);
            Ok(rec)
        };

        let mut rec = match repo_state.tries.get(test.path()).cloned() {
            Some(existing)
                if existing.get("origin").and_then(Value::as_str) == Some(client.origin()) =>
            {
                existing
            }
            _ => open_new(&mut repo_state)?,
        };

        let mut sid = rec
            .get("id")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let mut model_reply = client
            .get_json(&format!("/v1/try/{}/model", pct(&sid)), None)
            .map_err(|e| e.message().to_string())?;

        // Reopen transparently if expired (404/410) or paused (409 session-stopped) when try_id omitted.
        let paused_or_gone = matches!(model_reply.status(), 404 | 410)
            || (model_reply.status() == 409
                && model_reply
                    .json()
                    .and_then(|v| v.get("error").and_then(|e| e.get("code")))
                    .and_then(Value::as_str)
                    == Some("session-stopped"));
        if paused_or_gone {
            rec = open_new(&mut repo_state)?;
            sid = rec
                .get("id")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            model_reply = client
                .get_json(&format!("/v1/try/{}/model", pct(&sid)), None)
                .map_err(|e| e.message().to_string())?;
        }

        if model_reply.status() != 200 {
            let err_msg = model_reply
                .json()
                .and_then(|v| v.get("error").and_then(|e| e.get("message")))
                .and_then(Value::as_str)
                .map(|s| redact_secrets(s, &[]))
                .unwrap_or_else(|| {
                    format!(
                        "The Try model could not be read (HTTP {}). Read this Try again; no new run was sent.",
                        model_reply.status()
                    )
                });
            return Err(err_msg);
        }
        let model_doc = model_reply
            .json()
            .cloned()
            .filter(|v| v.get("entries").is_some_and(Value::is_array))
            .ok_or_else(|| {
                "The Try model could not be read. Read this Try again; no new run was sent."
                    .to_string()
            })?;

        let state_reply = client
            .get_json(&format!("/v1/try/{}/state", pct(&sid)), None)
            .map_err(|e| e.message().to_string())?;
        let state_doc = state_reply.json().cloned();
        let (data, data_error) = if state_reply.status() == 200
            && state_doc
                .as_ref()
                .and_then(Value::as_object)
                .is_some_and(|o| o.contains_key("world"))
        {
            (
                state_doc.as_ref().and_then(|d| d.get("world")).cloned(),
                None,
            )
        } else {
            (
                None,
                Some(format!(
                    "Current saved data unavailable (HTTP {}); no initial data was substituted.",
                    state_reply.status()
                )),
            )
        };
        let actions = state_doc
            .as_ref()
            .and_then(|d| d.get("actions"))
            .filter(|a| a.is_array())
            .cloned();

        let source_sha256 = model_doc
            .get("source_sha256")
            .and_then(Value::as_str)
            .and_then(is_valid_sha256)
            .or_else(|| is_valid_sha256(captured.sha256()))
            .or_else(|| {
                rec.get("source_sha256")
                    .and_then(Value::as_str)
                    .and_then(is_valid_sha256)
            });
        let engine_sha = model_doc
            .get("engine_sha")
            .and_then(Value::as_str)
            .and_then(is_valid_engine_sha)
            .or_else(|| {
                state_doc
                    .as_ref()
                    .and_then(|d| d.get("engine_sha"))
                    .and_then(Value::as_str)
                    .and_then(is_valid_engine_sha)
            })
            .or_else(|| {
                rec.get("engine_sha")
                    .and_then(Value::as_str)
                    .and_then(is_valid_engine_sha)
            });
        let server_commit = model_doc
            .get("server_commit")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(String::from)
            .or_else(|| {
                state_doc
                    .as_ref()
                    .and_then(|d| d.get("server_commit").or_else(|| d.get("service_sha")))
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(String::from)
            })
            .or_else(|| {
                rec.get("server_commit")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .map(String::from)
            });
        let url = rec
            .get("url")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        self.last_active_url = (!url.is_empty()).then_some(url.clone());

        Ok(TryOwnerView {
            root: real_root,
            test_path: test.path().to_string(),
            story_title: test.story().to_string(),
            story_path: test.story_path().map(String::from),
            scenario_doc: compiled_doc,
            try_id: sid,
            url,
            source_sha256,
            engine_sha,
            server_commit,
            model: model_doc,
            data,
            data_error,
            actions,
        })
    }

    fn session_for<'a>(&'a mut self, owner: &TryOwnerView) -> &'a mut SessionState {
        let key = format!("{}:{}", owner.root.display(), owner.try_id);
        self.sessions.entry(key).or_insert_with(|| SessionState {
            judge: RunJudge::new(owner.scenario_doc.clone()),
            runs: Vec::new(),
            unknown: false,
        })
    }

    fn tool_open_or_state(&mut self, args: &Map<String, Value>) -> Result<Value, String> {
        let story = args.get("story").and_then(Value::as_str);
        let try_id = args.get("try_id").and_then(Value::as_str);
        let owner = self.read_try_owner(story, try_id)?;
        let session = self.session_for(&owner);

        let entries: Vec<Value> = owner
            .model
            .get("entries")
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .map(|e| {
                        let mut next = e.as_object().cloned().unwrap_or_default();
                        let ep = next.get("entry_path").and_then(Value::as_str).unwrap_or("");
                        let op = next.get("operation").and_then(Value::as_str).unwrap_or("");
                        next.insert("entry".to_string(), Value::String(format!("{ep}#{op}")));
                        Value::Object(next)
                    })
                    .collect()
            })
            .unwrap_or_default();
        let runs_json: Vec<Value> = session
            .runs
            .iter()
            .map(RecordedRun::to_public_json)
            .collect();

        let mut out = Map::new();
        out.insert("story".to_string(), Value::String(owner.story_title));
        out.insert(
            "story_path".to_string(),
            owner.story_path.map(Value::String).unwrap_or(Value::Null),
        );
        out.insert("try_id".to_string(), Value::String(owner.try_id));
        if !owner.url.is_empty() {
            out.insert("url".to_string(), Value::String(owner.url));
        }
        out.insert(
            "source_sha256".to_string(),
            owner
                .source_sha256
                .map(Value::String)
                .unwrap_or(Value::Null),
        );
        out.insert(
            "engine_sha".to_string(),
            owner.engine_sha.map(Value::String).unwrap_or(Value::Null),
        );
        out.insert(
            "server_commit".to_string(),
            owner
                .server_commit
                .map(Value::String)
                .unwrap_or(Value::Null),
        );
        out.insert(
            "criteria".to_string(),
            owner
                .scenario_doc
                .get("criteria")
                .cloned()
                .unwrap_or_else(|| Value::Array(Vec::new())),
        );
        out.insert(
            "test_inputs".to_string(),
            Value::Array(session.judge.bindings()),
        );
        out.insert("entries".to_string(), Value::Array(entries));
        out.insert("data_now".to_string(), owner.data.unwrap_or(Value::Null));
        if let Some(de) = owner.data_error {
            out.insert("data_error".to_string(), Value::String(de));
        }
        out.insert("runs".to_string(), Value::Array(runs_json));
        out.insert(
            "calls".to_string(),
            owner.model.get("calls").cloned().unwrap_or(Value::Null),
        );
        out.insert("actions".to_string(), owner.actions.unwrap_or(Value::Null));
        out.insert("progress".to_string(), session.judge.snapshot());
        if session.unknown {
            out.insert(
                "warning".to_string(),
                Value::String(
                    "A run has an unknown outcome. Do not repeat it automatically.".to_string(),
                ),
            );
        }
        Ok(Value::Object(out))
    }

    fn tool_try_run(&mut self, args: &Map<String, Value>) -> Result<Value, String> {
        let story = args.get("story").and_then(Value::as_str);
        let try_id = args.get("try_id").and_then(Value::as_str);
        let owner = self.read_try_owner(story, try_id)?;
        let session_key = format!("{}:{}", owner.root.display(), owner.try_id);
        let _ = self.session_for(&owner);
        if self.sessions.get(&session_key).is_some_and(|s| s.unknown) {
            return Err(
                "A prior run has an unknown outcome. Inspect the Try page before starting another run; do not repeat it automatically."
                    .to_string(),
            );
        }

        let model_entries = owner
            .model
            .get("entries")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        let (selected_entry, call_input): (&Value, Value) = if let Some(argv_val) = args.get("argv")
        {
            let mut cli: Vec<&Value> = model_entries
                .iter()
                .filter(|e| e.get("cli").and_then(Value::as_bool) == Some(true))
                .collect();
            if cli.is_empty() && model_entries.len() == 1 {
                let single = &model_entries[0];
                let ep = single
                    .get("entry_path")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let op = single
                    .get("operation")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let has_cli_step = owner
                    .scenario_doc
                    .get("steps")
                    .and_then(Value::as_array)
                    .is_some_and(|steps| {
                        steps.iter().any(|s| {
                            s.get("entry_path").and_then(Value::as_str) == Some(ep)
                                && s.get("operation").and_then(Value::as_str) == Some(op)
                                && s.get("input")
                                    .and_then(|i| i.get("argv"))
                                    .is_some_and(Value::is_array)
                        })
                    });
                let has_argv_prop = single
                    .get("input_schema")
                    .and_then(|s| s.get("properties"))
                    .and_then(Value::as_object)
                    .is_some_and(|p| p.contains_key("argv"));
                if has_cli_step || has_argv_prop {
                    cli.push(single);
                }
            }
            if cli.len() != 1 {
                return Err(
                    "This Try needs exactly one CLI entry for argv. Choose an explicit entry and input from try_state."
                        .to_string(),
                );
            }
            (cli[0], serde_json::json!({ "argv": argv_val }))
        } else {
            let entry_arg = args.get("entry").and_then(Value::as_str).unwrap_or("");
            let found_entry = model_entries.iter().find(|e| {
                let ep = e.get("entry_path").and_then(Value::as_str).unwrap_or("");
                let op = e.get("operation").and_then(Value::as_str).unwrap_or("");
                format!("{ep}#{op}") == entry_arg
            });
            let Some(e) = found_entry else {
                return Err("Unknown entry. Read try_state for admitted entries.".to_string());
            };
            (
                e,
                args.get("input").cloned().unwrap_or(serde_json::json!({})),
            )
        };

        let entry_path = selected_entry
            .get("entry_path")
            .and_then(Value::as_str)
            .unwrap_or("");
        let operation = selected_entry
            .get("operation")
            .and_then(Value::as_str)
            .unwrap_or("");
        let entry_label = format!("{entry_path}#{operation}");

        let started = Instant::now();
        let client = RuntimeClient::from_env(&self.env).map_err(|e| e.message().to_string())?;
        let req_id = Uuid::new_v4().to_string();
        let call_payload = serde_json::json!({
            "requestId": req_id,
            "prompt": entry_path,
            "operation": operation,
            "input": call_input,
        });
        let call_path = format!("/v1/try/{}/call", pct(&owner.try_id));
        let reply = match client.post_json_with_prefer(&call_path, Some(15), &call_payload) {
            Ok(r) => r,
            Err(e) => {
                if let Some(s) = self.sessions.get_mut(&session_key) {
                    s.unknown = true;
                }
                return Err(e.message().to_string());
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
                &req_id,
                "call",
                &reply,
                crate::client::WaitRunOptions {
                    deadline: Some(Instant::now() + Duration::from_secs(180)),
                    poll_ms: Some(200),
                    use_wait_prefer: true,
                    use_sse_events: false,
                },
                |_, _| {},
            ) {
                Ok(d) => d,
                Err(e) => {
                    if let Some(s) = self.sessions.get_mut(&session_key) {
                        s.unknown = true;
                    }
                    return Err(e.message().to_string());
                }
            }
        } else if reply.status() == 200 {
            reply
                .json()
                .cloned()
                .ok_or_else(|| "try_run returned HTTP 200 without JSON.".to_string())?
        } else {
            let msg = reply
                .json()
                .and_then(|v| v.get("error").and_then(|e| e.get("message")))
                .and_then(Value::as_str)
                .map(|s| redact_secrets(s, &[]))
                .unwrap_or_else(|| format!("try_run returned HTTP {}.", reply.status()));
            return Err(msg);
        };

        let res_obj = doc.get("result").and_then(Value::as_object);
        let report_obj = res_obj
            .and_then(|r| r.get("report"))
            .and_then(Value::as_object);
        let run_id = doc
            .get("run_id")
            .or_else(|| doc.get("id"))
            .or_else(|| doc.get("requestId"))
            .or_else(|| res_obj.and_then(|r| r.get("run_id").or_else(|| r.get("id"))))
            .and_then(Value::as_str)
            .unwrap_or(&req_id)
            .to_string();
        let action_id = doc
            .get("action_id")
            .or_else(|| doc.get("actionId"))
            .or_else(|| res_obj.and_then(|r| r.get("action_id").or_else(|| r.get("actionId"))))
            .or_else(|| {
                report_obj.and_then(|rep| rep.get("action_id").or_else(|| rep.get("actionId")))
            })
            .cloned();
        let replayed = doc
            .get("replayed")
            .or_else(|| res_obj.and_then(|r| r.get("replayed")))
            .or_else(|| report_obj.and_then(|rep| rep.get("replayed")))
            .and_then(Value::as_bool);
        let prog_error = res_obj
            .and_then(|r| r.get("program_error").or_else(|| r.get("error")))
            .or_else(|| {
                report_obj.and_then(|rep| rep.get("program_error").or_else(|| rep.get("error")))
            })
            .or_else(|| doc.get("program_error"))
            .filter(|v| !v.is_null())
            .cloned()
            .or_else(|| {
                let st = doc.get("state").and_then(Value::as_str);
                if matches!(st, Some("failed" | "refused")) {
                    report_obj
                        .and_then(|rep| rep.get("error_code"))
                        .and_then(Value::as_str)
                        .map(|code| serde_json::json!({ "code": code }))
                } else {
                    None
                }
            });
        // Unwrap async `202` -> `/v1/runs/{id}` Try call responses properly (`program_result` or
        // `output`), NEVER leaking the raw server job envelope (`{exitCode, input_world, output, refusals, report}`)!
        let is_job_envelope = res_obj.is_some_and(|r| {
            r.contains_key("report")
                || r.contains_key("exitCode")
                || r.contains_key("input_world")
                || r.contains_key("refusals")
                || r.contains_key("world")
        });
        let prog_result = if prog_error.is_some() {
            None
        } else {
            res_obj
                .and_then(|r| {
                    r.get("program_result")
                        .or_else(|| r.get("output"))
                        .or_else(|| r.get("result"))
                })
                .or_else(|| {
                    report_obj
                        .and_then(|rep| rep.get("program_result").or_else(|| rep.get("output")))
                })
                .cloned()
                .or_else(|| {
                    (!is_job_envelope)
                        .then(|| doc.get("result").cloned())
                        .flatten()
                })
        };
        let world_before = res_obj
            .and_then(|r| {
                r.get("input_world")
                    .or_else(|| r.get("world_before"))
                    .or_else(|| r.get("inputWorld"))
            })
            .or_else(|| {
                report_obj
                    .and_then(|rep| rep.get("input_world").or_else(|| rep.get("world_before")))
            })
            .or_else(|| doc.get("input_world").or_else(|| doc.get("world_before")))
            .cloned();
        let mut world_after = res_obj
            .and_then(|r| {
                r.get("world")
                    .or_else(|| r.get("world_after"))
                    .or_else(|| r.get("output_world"))
            })
            .or_else(|| {
                report_obj.and_then(|rep| {
                    rep.get("world")
                        .or_else(|| rep.get("world_after"))
                        .or_else(|| rep.get("output_world"))
                })
            })
            .or_else(|| doc.get("world").or_else(|| doc.get("world_after")))
            .cloned();
        if world_after.is_none() {
            if let Ok(st_reply) =
                client.get_json(&format!("/v1/try/{}/state", pct(&owner.try_id)), None)
            {
                if st_reply.status() == 200 {
                    world_after = st_reply.json().and_then(|d| d.get("world")).cloned();
                }
            }
        }
        let recorded_calls = res_obj
            .and_then(|r| r.get("calls"))
            .or_else(|| report_obj.and_then(|rep| rep.get("calls")))
            .or_else(|| doc.get("calls"))
            .filter(|v| v.is_object())
            .cloned();
        let recording_available = res_obj
            .and_then(|r| {
                r.get("recording_available")
                    .or_else(|| r.get("recordingAvailable"))
            })
            .or_else(|| {
                report_obj.and_then(|rep| {
                    rep.get("recording_available")
                        .or_else(|| rep.get("recordingAvailable"))
                })
            })
            .or_else(|| doc.get("recording_available"))
            .and_then(Value::as_bool);
        let usage = doc.get("usage").cloned();

        // Persist lightweight call metadata so `try_observe` can enforce owner/story binding even after stop.
        if let Ok(sd) = resolve_state_dir(&self.env) {
            let calls_dir = sd.join("calls");
            if fs::create_dir_all(&calls_dir).is_ok() {
                let meta_path = calls_dir.join(format!("{run_id}.meta.json"));
                let meta = serde_json::json!({
                    "id": run_id,
                    "session_id": owner.try_id,
                    "root": owner.root.to_string_lossy(),
                    "test": owner.test_path,
                    "story": owner.story_title,
                    "story_path": owner.story_path,
                    "origin": client.origin(),
                    "login": client.login(),
                });
                if let Ok(encoded) = serde_json::to_string(&meta) {
                    let _ = pdd_infra::fs_safe::write_atomic(&meta_path, encoded.as_bytes());
                }
            }
        }

        let run = RecordedRun {
            id: run_id.clone(),
            action_id: action_id.clone(),
            replayed,
            entry: entry_label,
            input: call_input,
            world_before: world_before.clone(),
            result: prog_result.clone(),
            error: prog_error.clone(),
            world_after: world_after.clone(),
            calls: recorded_calls.clone(),
            recording_available,
            lossless: true,
            saved: None,
        };
        if let Some(session) = self.sessions.get_mut(&session_key) {
            session.runs.push(run);
        }

        let seconds = (started.elapsed().as_secs_f64() * 10.0).round() / 10.0;
        let mut out = Map::new();
        out.insert("run_id".to_string(), Value::String(run_id));
        out.insert("action_id".to_string(), action_id.unwrap_or(Value::Null));
        out.insert(
            "replayed".to_string(),
            Value::Bool(replayed.unwrap_or(false)),
        );
        out.insert(
            "result".to_string(),
            if prog_error.is_some() {
                Value::Null
            } else {
                prog_result.unwrap_or(Value::Null)
            },
        );
        out.insert("error".to_string(), prog_error.unwrap_or(Value::Null));
        out.insert(
            "data_before".to_string(),
            world_before.clone().unwrap_or(Value::Null),
        );
        out.insert(
            "data_after".to_string(),
            world_after.clone().unwrap_or(Value::Null),
        );
        if let Some(c) = recorded_calls {
            out.insert("calls".to_string(), c);
        }
        if let Some(ra) = recording_available {
            out.insert("recording_available".to_string(), Value::Bool(ra));
        }
        if world_before.is_none() || world_after.is_none() {
            out.insert(
                "data_warning".to_string(),
                Value::String(
                    "The interpreter did not supply both run world snapshots; world checks may be unavailable."
                        .to_string(),
                ),
            );
        }
        out.insert("usage".to_string(), usage.unwrap_or(Value::Null));
        out.insert("seconds".to_string(), serde_json::json!(seconds));
        Ok(Value::Object(out))
    }

    fn tool_try_observe(&mut self, args: &Map<String, Value>) -> Result<Value, String> {
        let tid = args
            .get("try_id")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| "Missing required argument try_id.".to_string())?;
        let run_id = args
            .get("run_id")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| "Missing required argument run_id.".to_string())?;

        if !crate::check::reconcile::is_valid_uuid(tid) {
            return Err(format!(
                "invalid-try-id: try_id \"{tid}\" must be a valid UUID."
            ));
        }
        if !crate::check::reconcile::is_valid_uuid(run_id) {
            return Err(format!(
                "invalid-run-id: run_id \"{run_id}\" must be a valid UUID."
            ));
        }

        let real_root = self.resolve_repo_root()?;
        let state_dir = resolve_state_dir(&self.env)?;
        let client = RuntimeClient::from_env(&self.env).map_err(|e| e.message().to_string())?;
        let repo_state = load_repo_state(&state_dir, &real_root);

        // Locate local Try authority (open Try in repo_state or retained call metadata for a stopped Try).
        let mut bound_rec = repo_state
            .tries
            .iter()
            .find(|(_, v)| v.get("id").and_then(Value::as_str) == Some(tid))
            .map(|(path, v)| (path.clone(), v.clone()));
        if bound_rec.is_none() {
            let meta_path = state_dir.join("calls").join(format!("{run_id}.meta.json"));
            if let Ok(raw) = fs::read_to_string(&meta_path) {
                if let Ok(meta) = serde_json::from_str::<Value>(&raw) {
                    if meta.get("session_id").and_then(Value::as_str) == Some(tid)
                        && meta.get("root").and_then(Value::as_str)
                            == Some(&real_root.to_string_lossy())
                    {
                        let test_path = meta
                            .get("test")
                            .and_then(Value::as_str)
                            .unwrap_or("")
                            .to_string();
                        bound_rec = Some((test_path, meta));
                    }
                }
            }
        }

        let Some((bound_test_path, rec)) = bound_rec else {
            return Err(format!(
                "try-not-found: No open or recorded Try with ID \"{tid}\" in this repository. No new Try was opened."
            ));
        };

        // Enforce owner check.
        if let Some(owner_login) = rec
            .get("login")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty() && *s != "unknown")
        {
            if client.login() != "unknown" && owner_login != client.login() {
                return Err(format!(
                    "This Try belongs to {owner_login}. Run: gh auth switch -u {owner_login}"
                ));
            }
        }

        // Enforce story check when `story` is provided.
        if let Some(story_arg) = args
            .get("story")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            let rec_story = rec.get("story").and_then(Value::as_str).unwrap_or("");
            let rec_story_path = rec.get("story_path").and_then(Value::as_str).unwrap_or("");
            let test_stem = Path::new(&bound_test_path)
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("");
            let story_stem = Path::new(rec_story_path)
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("");
            let matches_story = story_arg == rec_story
                || story_arg == rec_story_path
                || story_arg == bound_test_path
                || story_arg == test_stem
                || (!story_stem.is_empty() && story_arg == story_stem);
            if !matches_story {
                return Err(format!(
                    "story-mismatch: Try \"{tid}\" belongs to \"{}\", not \"{story_arg}\".",
                    if !rec_story_path.is_empty() {
                        rec_story_path
                    } else {
                        &bound_test_path
                    }
                ));
            }
        }

        // Strictly read-only: NEVER opens, reopens, or polls `/v1/runs`.
        let path = format!("/v1/try/{}/calls/{}/observation", pct(tid), pct(run_id));
        let reply = client
            .get_json(&path, None)
            .map_err(|e| e.message().to_string())?;
        project_try_observation(tid, run_id, reply.status(), reply.json(), &rec)
    }

    /// Local zero-AI-call RunJudge comparison (exact port of `try-mcp.mjs:149-151` + `agent-judge.mjs`).
    /// Never hits `/v1/check` or `/v1/runs/{uuid}`, completely eliminating the polling hang!
    fn tool_try_check(&mut self, args: &Map<String, Value>) -> Result<Value, String> {
        let story = args.get("story").and_then(Value::as_str);
        let try_id = args.get("try_id").and_then(Value::as_str);
        let owner = self.read_try_owner(story, try_id)?;
        let session_key = format!("{}:{}", owner.root.display(), owner.try_id);
        let _ = self.session_for(&owner);

        let session = self
            .sessions
            .get_mut(&session_key)
            .ok_or_else(|| "No matching confirmed run. Use try_run first.".to_string())?;
        let target_run_id = args.get("run_id").and_then(Value::as_str);
        let run = match target_run_id {
            Some(rid) => session.runs.iter().find(|r| r.id == rid).cloned(),
            None => session.runs.last().cloned(),
        };
        let Some(run) = run else {
            return Err("No matching confirmed run. Use try_run first.".to_string());
        };
        let verdict = session.judge.record(&run);
        let progress = session.judge.snapshot();
        Ok(serde_json::json!({
            "run_id": run.id,
            "verdict": verdict,
            "progress": progress,
        }))
    }

    fn tool_try_save_case(&mut self, args: &Map<String, Value>) -> Result<Value, String> {
        // Mode 1: Retained pending case application (`pending_id` + `closed_editor_for`).
        if let Some(pending_id) = args.get("pending_id").and_then(Value::as_str) {
            let closed_editor_for = args
                .get("closed_editor_for")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    "Give both pending_id and closed_editor_for for retained-case application."
                        .to_string()
                })?;
            let real_root = self.resolve_repo_root()?;
            let state_dir = resolve_state_dir(&self.env)?;
            let pending_dir = state_dir
                .join("case-import")
                .join(sha256_hex(real_root.to_string_lossy().as_bytes()));
            let pending_path = pending_dir.join(format!("{pending_id}.received.json"));
            let raw = fs::read_to_string(&pending_path).map_err(|_| {
                format!("No retained pending case {pending_id} found for this repository.")
            })?;
            let pending_doc: Value = serde_json::from_str(&raw)
                .map_err(|_| format!("Retained pending case {pending_id} is malformed."))?;
            let step = pending_doc
                .get("step")
                .or_else(|| {
                    pending_doc
                        .get("test")
                        .and_then(|t| t.get("steps"))
                        .and_then(Value::as_array)
                        .and_then(|a| a.first())
                })
                .ok_or_else(|| format!("Retained pending case {pending_id} has no step."))?;
            let story_path = pending_doc.get("story_path").and_then(Value::as_str);
            let total_crits = pending_doc
                .get("test")
                .and_then(|t| t.get("criteria"))
                .and_then(Value::as_array)
                .map(Vec::len)
                .unwrap_or(1);
            let msg = save_door_case_to_repo(&real_root, closed_editor_for, story_path, step)?;
            let _ = fs::remove_file(&pending_path);
            return Ok(serde_json::json!({
                "pending_id": pending_id,
                "result": msg,
                "note": recorded_case_note("retained-scenario", 1, total_crits),
            }));
        }

        // Mode 2: Save a confirmed run as an observed-result case.
        let story = args.get("story").and_then(Value::as_str);
        let try_id = args.get("try_id").and_then(Value::as_str);
        let owner = self.read_try_owner(story, try_id)?;
        let session_key = format!("{}:{}", owner.root.display(), owner.try_id);
        let _ = self.session_for(&owner);

        let target_run_id = args.get("run_id").and_then(Value::as_str);
        let run_idx = {
            let session = self
                .sessions
                .get(&session_key)
                .ok_or_else(|| "No matching confirmed run. Use try_run first.".to_string())?;
            match target_run_id {
                Some(rid) => session.runs.iter().position(|r| r.id == rid),
                None => session.runs.len().checked_sub(1),
            }
        };
        let Some(idx) = run_idx else {
            return Err("No matching confirmed run. Use try_run first.".to_string());
        };
        let run = self.sessions[&session_key].runs[idx].clone();
        if let Some(ref prev_saved) = run.saved {
            return Ok(serde_json::json!({
                "run_id": run.id,
                "already_saved": true,
                "result": prev_saved,
            }));
        }

        let criteria = owner
            .scenario_doc
            .get("criteria")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        let steps = owner
            .scenario_doc
            .get("steps")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();

        let mut tied: Vec<String> = Vec::new();
        let mut tied_seen: HashSet<String> = HashSet::new();
        for s in &steps {
            let ep = s.get("entry_path").and_then(Value::as_str).unwrap_or("");
            let op = s.get("operation").and_then(Value::as_str).unwrap_or("");
            if format!("{ep}#{op}") == run.entry {
                for chk in s
                    .get("checks")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                {
                    if let Some(cid) = chk.get("criterion_id").and_then(Value::as_str) {
                        if tied_seen.insert(cid.to_string()) {
                            tied.push(cid.to_string());
                        }
                    }
                }
            }
        }

        let criterion = args
            .get("criterion_id")
            .and_then(Value::as_str)
            .map(String::from)
            .or_else(|| (tied.len() == 1).then(|| tied[0].clone()));
        let valid_crit = criterion.as_deref().is_some_and(|cid| {
            criteria
                .iter()
                .any(|c| c.get("id").and_then(Value::as_str) == Some(cid))
        });
        if !valid_crit {
            let ids: Vec<&str> = criteria
                .iter()
                .filter_map(|c| c.get("id").and_then(Value::as_str))
                .collect();
            return Err(format!("Choose criterion_id from: {}.", ids.join(", ")));
        }
        let criterion_id = criterion.expect("validated");

        if !run.world_before.as_ref().is_some_and(Value::is_object) {
            return Err(
                "The interpreter did not provide a confirmed starting world. This run cannot be saved safely."
                    .to_string(),
            );
        }

        let (entry_path, operation) = run
            .entry
            .rsplit_once('#')
            .unwrap_or((run.entry.as_str(), ""));
        let step_id = format!("try-{}", run.id);
        let step = if let Some(err_code) = run
            .error
            .as_ref()
            .and_then(|e| e.get("code"))
            .and_then(Value::as_str)
        {
            serde_json::json!({
                "step_id": step_id,
                "entry_path": entry_path,
                "operation": operation,
                "input": run.input,
                "expected_error": err_code,
                "checks": [{
                    "criterion_id": criterion_id,
                    "target": "error",
                    "path": "/code",
                    "op": "equals",
                    "value": err_code
                }]
            })
        } else {
            serde_json::json!({
                "step_id": step_id,
                "entry_path": entry_path,
                "operation": operation,
                "input": run.input,
                "checks": [{
                    "criterion_id": criterion_id,
                    "target": "result",
                    "path": "",
                    "op": "equals",
                    "value": run.result.clone().unwrap_or(Value::Null)
                }]
            })
        };

        let msg = save_door_case_to_repo(
            &owner.root,
            &owner.test_path,
            owner.story_path.as_deref(),
            &step,
        )?;
        if let Some(session) = self.sessions.get_mut(&session_key) {
            if let Some(r) = session.runs.get_mut(idx) {
                r.saved = Some(msg.clone());
            }
        }
        Ok(serde_json::json!({
            "run_id": run.id,
            "result": msg,
            "note": recorded_case_note("original-story", 1, criteria.len()),
        }))
    }

    pub fn active_url(&self) -> Option<&str> {
        self.last_active_url.as_deref()
    }

    pub fn cwd(&self) -> &Path {
        &self.cwd
    }
}

/// Project a `GET /v1/try/{id}/calls/{run_id}/observation` HTTP response into the exact
/// `0.1.54` `try-session.mjs::projectTryObservation` schema.
pub fn project_try_observation(
    try_id: &str,
    run_id: &str,
    status: u16,
    body: Option<&Value>,
    fallback_rec: &Value,
) -> Result<Value, String> {
    if status == 404 {
        return Err(format!(
            "run-not-found: No call \"{run_id}\" was found on Try \"{try_id}\"."
        ));
    }
    if status == 410 {
        return Err(format!(
            "result-expired: Call \"{run_id}\" on Try \"{try_id}\" has expired."
        ));
    }
    let Some(obj) = (status == 200)
        .then(|| body.and_then(Value::as_object))
        .flatten()
    else {
        return Err(format!(
            "observation-unavailable: Observation for call \"{run_id}\" on Try \"{try_id}\" is unavailable (HTTP {status})."
        ));
    };
    let resp_session = obj.get("session_id").and_then(Value::as_str);
    let resp_request = obj.get("request_id").and_then(Value::as_str);
    if resp_session != Some(try_id) || resp_request != Some(run_id) {
        return Err(format!(
            "observation-unavailable: Observation for call \"{run_id}\" on Try \"{try_id}\" is unavailable (HTTP {status})."
        ));
    }
    let state = obj
        .get("state")
        .and_then(Value::as_str)
        .unwrap_or("unknown");
    let terminal = matches!(state, "passed" | "failed" | "refused");
    let unknown_outcome = state == "unknown";

    let mut out = Map::new();
    out.insert("try_id".to_string(), Value::String(try_id.to_string()));
    out.insert("run_id".to_string(), Value::String(run_id.to_string()));
    out.insert(
        "action_id".to_string(),
        obj.get("action_id").cloned().unwrap_or(Value::Null),
    );
    out.insert("state".to_string(), Value::String(state.to_string()));
    out.insert(
        "session_state".to_string(),
        obj.get("session_state").cloned().unwrap_or(Value::Null),
    );
    out.insert("terminal".to_string(), Value::Bool(terminal));
    out.insert("unknown_outcome".to_string(), Value::Bool(unknown_outcome));
    out.insert(
        "source_sha256".to_string(),
        obj.get("source_sha256")
            .filter(|v| !v.is_null())
            .cloned()
            .or_else(|| fallback_rec.get("source_sha256").cloned())
            .unwrap_or(Value::Null),
    );
    out.insert(
        "server_commit".to_string(),
        obj.get("server_commit")
            .filter(|v| !v.is_null())
            .cloned()
            .or_else(|| fallback_rec.get("server_commit").cloned())
            .unwrap_or(Value::Null),
    );
    out.insert(
        "engine_sha".to_string(),
        obj.get("engine_sha")
            .filter(|v| !v.is_null())
            .cloned()
            .or_else(|| fallback_rec.get("engine_sha").cloned())
            .unwrap_or(Value::Null),
    );
    Ok(Value::Object(out))
}
