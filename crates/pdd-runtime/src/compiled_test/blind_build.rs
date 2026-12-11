// Prompt: prompts/cli/blind-build.prompt.md

//! Pure-Rust port of `src/core/blind-build.mjs` (`#3626`):
//! Builds CLI or HTTP code from prompts alone with fresh agents in isolated temp folders
//! outside the repository, evaluates Story cases against each build, and with `--builds 2`
//! compares both builds across cases, builder decisions, and prober inputs using exact BigInt JSON.

use super::binding::CodeBinding;
use super::exact_json::{
    exact_deep_eq, parse_exact_json, stringify_exact_json, stringify_exact_json_pretty, BigInt,
    ExactValue,
};
use super::transports::{build_http_request, run_cli_step, HttpSession, TransportOutcome};
use super::{execute_code_test_report, write_local_report, CodeTestOptions, RecordedRunEntry};
use crate::client::auth::sha256_hex;
use chrono::Utc;
use pdd_core::discovery::{prompt_markdown_targets, read_prompt, DiscoveredProject, MatchedTest};
use pdd_infra::git::git_root;
use pdd_infra::path::{join_posix, posix_dirname};
use pdd_infra::subprocess::{run_command_with_stdin, write_stderr_safe, write_stdout_epipe_safe};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use uuid::Uuid;

const EXCLUDED_LABELS: &[&str] = &[
    "user_stories/",
    "tests/",
    "selected scenarios",
    "code",
    "chat",
];

#[derive(Debug, Clone)]
pub struct BlindBuildOptions {
    pub builds: u8,
    pub agent: Option<String>,
    pub timeout_mins: u64,
    pub resume: Option<String>,
    pub json: bool,
}

impl Default for BlindBuildOptions {
    fn default() -> Self {
        Self {
            builds: 1,
            agent: None,
            timeout_mins: 30,
            resume: None,
            json: false,
        }
    }
}

#[derive(Debug, Clone)]
struct AgentDef {
    name: String,
    id: String,
    command: Vec<String>,
    env: BTreeMap<String, String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SavedAgentRecord {
    role: String,
    name: String,
    folder: String,
    finished: bool,
    checkpoint: Option<Value>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SavedPacketFile {
    path: String,
    sha256: String,
    bytes: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SavedManifest {
    id: String,
    commit: Option<String>,
    dirty: Option<bool>,
    stories: Vec<String>,
    files: Vec<SavedPacketFile>,
    excluded: Vec<String>,
    isolation: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SavedBlindState {
    words: Vec<String>,
    builds: u8,
    agent: String,
    base: String,
    manifest: SavedManifest,
    agents: Vec<SavedAgentRecord>,
}

struct PacketFile {
    path: String,
    sha256: String,
    bytes: usize,
    content: String,
}

#[derive(Debug, Clone)]
pub struct BlindEntry {
    entry_path: String,
    operation: String,
    kind: String,
    binding: CodeBinding,
    command: String,
    words: Vec<String>,
    input_schema: Value,
}

fn default_agent_definitions() -> Vec<AgentDef> {
    vec![
        AgentDef {
            name: "codex".to_string(),
            id: "codex".to_string(),
            command: vec![
                "codex".to_string(),
                "exec".to_string(),
                "--full-auto".to_string(),
                "-".to_string(),
            ],
            env: BTreeMap::new(),
        },
        AgentDef {
            name: "claude".to_string(),
            id: "claude".to_string(),
            command: vec![
                "claude".to_string(),
                "-p".to_string(),
                "--dangerously-skip-permissions".to_string(),
            ],
            env: BTreeMap::new(),
        },
        AgentDef {
            name: "gemini".to_string(),
            id: "gemini".to_string(),
            command: vec!["gemini".to_string(), "-p".to_string(), "-".to_string()],
            env: BTreeMap::new(),
        },
    ]
}

fn load_configured_agents(root: &Path, env: &BTreeMap<String, String>) -> Vec<AgentDef> {
    let mut defs = Vec::new();
    let mut paths = vec![root.join(".pdd").join("agents.json")];
    if let Some(home) = env
        .get("HOME")
        .filter(|s| !s.trim().is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
    {
        paths.push(home.join(".config").join("pdd").join("agents.json"));
        paths.push(home.join(".pdd").join("agents.json"));
    }
    for path in paths {
        let Ok(raw) = fs::read_to_string(&path) else {
            continue;
        };
        let Ok(val) = serde_json::from_str::<Value>(&raw) else {
            continue;
        };
        let list = val
            .as_array()
            .or_else(|| val.get("agents").and_then(Value::as_array));
        for item in list.into_iter().flatten() {
            let Some(obj) = item.as_object() else {
                continue;
            };
            let Some(name) = obj
                .get("name")
                .and_then(Value::as_str)
                .filter(|s| !s.is_empty())
            else {
                continue;
            };
            let id = obj
                .get("id")
                .and_then(Value::as_str)
                .unwrap_or(name)
                .to_string();
            let command: Vec<String> = match obj.get("command") {
                Some(Value::Array(arr)) => arr
                    .iter()
                    .filter_map(|v| v.as_str().map(String::from))
                    .collect(),
                Some(Value::String(s)) => s.split_whitespace().map(String::from).collect(),
                _ => continue,
            };
            if command.is_empty() {
                continue;
            }
            let mut aenv = BTreeMap::new();
            if let Some(em) = obj.get("env").and_then(Value::as_object) {
                for (k, v) in em {
                    if let Some(vs) = v.as_str() {
                        aenv.insert(k.clone(), vs.to_string());
                    }
                }
            }
            if !defs
                .iter()
                .any(|d: &AgentDef| d.name.eq_ignore_ascii_case(name))
            {
                defs.push(AgentDef {
                    name: name.to_string(),
                    id,
                    command,
                    env: aenv,
                });
            }
        }
    }
    for d in default_agent_definitions() {
        if !defs.iter().any(|e| e.name.eq_ignore_ascii_case(&d.name)) {
            defs.push(d);
        }
    }
    defs
}

fn is_code_header(text: &str) -> bool {
    let head: String = text.lines().take(2).collect::<Vec<_>>().join("\n");
    (head.contains("Generated from ") || head.contains("Prompt: ")) && head.contains(".prompt.md")
}

fn packet_files(
    root: &Path,
    selected: &[MatchedTest],
    found: &DiscoveredProject,
) -> Vec<PacketFile> {
    let mut skip: HashSet<&str> = HashSet::new();
    for t in selected {
        skip.insert(t.path());
        if let Some(sp) = t.story_path() {
            skip.insert(sp);
        }
    }
    let mut queue: std::collections::VecDeque<String> = std::collections::VecDeque::new();
    let mut paths: BTreeSet<String> = BTreeSet::new();
    for t in selected {
        if let Some(steps) = t
            .doc()
            .and_then(|d| d.get("steps"))
            .and_then(Value::as_array)
        {
            for s in steps {
                if let Some(ep) = s.get("entry_path").and_then(Value::as_str) {
                    if paths.insert(ep.to_string()) {
                        queue.push_back(ep.to_string());
                    }
                }
            }
        }
    }
    while let Some(cur) = queue.pop_front() {
        if !cur.ends_with(".prompt.md") {
            continue;
        }
        if let Ok(pr) = read_prompt(root, found.visible_set(), &cur, found.workspace()) {
            for dep in prompt_markdown_targets(pr.text(), &cur, found.visible_set()) {
                if paths.insert(dep.clone()) {
                    queue.push_back(dep);
                }
            }
            if let Some(calls) = pr
                .interface_obj()
                .and_then(|o| o.get("calls"))
                .and_then(Value::as_array)
            {
                let dir = posix_dirname(&cur);
                for c in calls {
                    if let Some(t) = c.get("target").and_then(Value::as_str) {
                        let dep = if t.starts_with("prompts/") {
                            t.to_string()
                        } else {
                            join_posix(dir, t)
                        };
                        if found.visible_set().contains(&dep) && paths.insert(dep.clone()) {
                            queue.push_back(dep);
                        }
                    }
                }
            }
        }
    }
    let mut out = Vec::new();
    for path in paths {
        if skip.contains(path.as_str())
            || path.starts_with("user_stories/")
            || path.starts_with("tests/")
            || path == "pdd-bindings.json"
        {
            continue;
        }
        let Ok(content) = fs::read_to_string(root.join(&path)) else {
            continue;
        };
        if is_code_header(&content) {
            continue;
        }
        let hash = sha256_hex(content.as_bytes());
        let bytes = content.len();
        out.push(PacketFile {
            path,
            sha256: hash,
            bytes,
            content,
        });
    }
    out
}

fn entries_of(runs: &[RecordedRunEntry]) -> Vec<BlindEntry> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for run in runs {
        let key = format!("{}\0{}", run.entry_path, run.operation);
        if seen.insert(key) {
            let cmd = if !run.words.is_empty() {
                run.words.join(" ")
            } else {
                run.binding.url.clone().unwrap_or_default()
            };
            out.push(BlindEntry {
                entry_path: run.entry_path.clone(),
                operation: run.operation.clone(),
                kind: run.kind.clone(),
                binding: run.binding.clone(),
                command: cmd,
                words: run.words.clone(),
                input_schema: run.input_schema.clone(),
            });
        }
    }
    out
}

pub fn builder_brief(folder: &str, entries: &[BlindEntry], checkpoint: Option<&Value>) -> String {
    let has_http = entries.iter().any(|e| e.kind == "http");
    let build_inst = if has_http {
        "Build working code in this folder for each entry below so the listed CLI commands or HTTP server commands run from this folder with only what is here (HTTP servers must listen on $PORT or the {port} argument on 127.0.0.1 and respond to any ready path)."
    } else {
        "Build working code in this folder for each entry below so the listed commands run from this folder with only what is here."
    };
    let entry_lines: Vec<String> = entries
        .iter()
        .map(|e| {
            let suffix = if e.kind == "http" {
                match e.binding.ready.as_deref() {
                    Some(r) => format!(" [http, ready {r}]"),
                    None => " [http]".to_string(),
                }
            } else {
                String::new()
            };
            format!(
                "- {} (operation {}){suffix}: {}; input schema: {}",
                e.entry_path,
                e.operation,
                e.command,
                serde_json::to_string(&e.input_schema).unwrap_or_else(|_| "{}".to_string())
            )
        })
        .collect();
    let mut parts = vec![
        format!("Working folder: {folder}."),
        build_inst.to_string(),
        "Entries:".to_string(),
        entry_lines.join("\n"),
        "Write pdd-decisions.json as a JSON array of every place where the prompts left a detail open and you had to choose: [{\"topic\", \"choice\", \"example\": {\"entry_path\", \"operation\", \"input\"}}].".to_string(),
        "Keep pdd-progress.json in this folder up to date after each step, as a JSON object {\"status\", \"done\", \"doing\", \"stuck_on\"}: status is \"working\", \"done\" or \"stuck\"; set status to \"done\" when you finish.".to_string(),
    ];
    if let Some(cp) = checkpoint {
        parts.push(format!(
            "Continue from your previous checkpoint: {}",
            serde_json::to_string(cp).unwrap_or_default()
        ));
    }
    parts.join("\n\n")
}

pub fn prober_brief(folder: &str, entries: &[BlindEntry], checkpoint: Option<&Value>) -> String {
    let entry_lines: Vec<String> = entries
        .iter()
        .map(|e| {
            format!(
                "- {} (operation {}): {}; input schema: {}",
                e.entry_path,
                e.operation,
                e.command,
                serde_json::to_string(&e.input_schema).unwrap_or_else(|_| "{}".to_string())
            )
        })
        .collect();
    let mut parts = vec![
        format!("Working folder: {folder}."),
        "Read the prompts in this folder and find every ambiguity where two careful builders could write different code. Write pdd-probes.json as a JSON array of [{\"topic\", \"readings\": [...], \"inputs\": [{\"entry_path\", \"operation\", \"input\", \"outcomes\": [...]}]}].".to_string(),
        "Entries:".to_string(),
        entry_lines.join("\n"),
        "Keep pdd-progress.json in this folder up to date and set status to \"done\" when you finish.".to_string(),
    ];
    if let Some(cp) = checkpoint {
        parts.push(format!(
            "Continue from your previous checkpoint: {}",
            serde_json::to_string(cp).unwrap_or_default()
        ));
    }
    parts.join("\n\n")
}

fn stripped_agent_env(
    base_env: &BTreeMap<String, String>,
    agent_env: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut out = base_env.clone();
    out.remove("GH_TOKEN");
    out.remove("GITHUB_TOKEN");
    for (k, v) in agent_env {
        out.insert(k.clone(), v.clone());
    }
    out
}

fn read_json_exact(path: &Path) -> Result<ExactValue, String> {
    let name = path.file_name().and_then(|s| s.to_str()).unwrap_or("file");
    let text = fs::read_to_string(path).map_err(|_| format!("{name} is missing"))?;
    parse_exact_json(&text).map_err(|_| format!("{name} is not valid JSON"))
}

fn normalize_build_output(val: &ExactValue, folder: &str) -> ExactValue {
    let real = fs::canonicalize(folder)
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|_| folder.to_string());
    let mut paths = vec![real, folder.to_string()];
    paths.sort_by_key(|a| std::cmp::Reverse(a.len()));
    paths.dedup();

    let clean = |s: &str| -> String {
        let mut cur = s.to_string();
        for p in &paths {
            if !p.is_empty() {
                cur = cur.replace(p, "BUILD");
            }
        }
        cur
    };

    fn scrub(v: &ExactValue, clean: &dyn Fn(&str) -> String) -> ExactValue {
        match v {
            ExactValue::String(s) => ExactValue::String(clean(s)),
            ExactValue::Array(arr) => {
                ExactValue::Array(arr.iter().map(|x| scrub(x, clean)).collect())
            }
            ExactValue::Object(entries) => ExactValue::Object(
                entries
                    .iter()
                    .map(|(k, val)| (k.clone(), scrub(val, clean)))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    if val.has_key("status") && val.get("headers").is_some_and(ExactValue::is_object) {
        let mut out = Vec::new();
        for (k, v) in val.as_object().unwrap_or(&[]) {
            if k == "headers" {
                let mut hdrs = Vec::new();
                for (hk, hv) in v.as_object().unwrap_or(&[]) {
                    if hk.eq_ignore_ascii_case("date") {
                        continue;
                    }
                    hdrs.push((hk.to_ascii_lowercase(), scrub(hv, &clean)));
                }
                out.push(("headers".to_string(), ExactValue::Object(hdrs)));
            } else {
                out.push((k.clone(), scrub(v, &clean)));
            }
        }
        return ExactValue::Object(out);
    }
    scrub(val, &clean)
}

fn input_key(entry_path: &str, operation: &str, input: &ExactValue) -> String {
    stringify_exact_json(&ExactValue::Array(vec![
        ExactValue::String(entry_path.to_string()),
        ExactValue::String(operation.to_string()),
        input.clone(),
    ]))
}

struct CollectedInput {
    key: String,
    source: String,
    topic: Option<String>,
    entry: BlindEntry,
    input: ExactValue,
}

fn admit_input(
    item: &ExactValue,
    entries: &[BlindEntry],
) -> Result<(BlindEntry, ExactValue), String> {
    let ep = item
        .get("entry_path")
        .and_then(ExactValue::as_str)
        .unwrap_or("");
    let op = item
        .get("operation")
        .and_then(ExactValue::as_str)
        .unwrap_or("");
    let Some(entry) = entries
        .iter()
        .find(|e| e.entry_path == ep && e.operation == op)
    else {
        let cli_only = entries.iter().all(|e| e.kind == "cli");
        return Err(if cli_only {
            "not a runnable CLI entry".to_string()
        } else {
            "not a runnable entry".to_string()
        });
    };
    let Some(input) = item.get("input") else {
        return Err("input is missing".to_string());
    };
    if entry.kind == "cli" {
        let ok = input.as_object().is_some_and(|entries| {
            entries.iter().all(|(k, _)| k == "argv" || k == "stdin")
                && input
                    .get("argv")
                    .and_then(ExactValue::as_array)
                    .is_some_and(|a| a.iter().all(|x| x.as_str().is_some()))
                && input.get("stdin").is_none_or(|s| s.as_str().is_some())
        });
        if !ok {
            return Err("CLI input is unsupported".to_string());
        }
        return Ok((entry.clone(), input.clone()));
    }
    if entry.kind == "http" {
        if build_http_request(input, None, "http://127.0.0.1", &entry.binding.headers).is_err() {
            return Err("HTTP input is unsupported".to_string());
        }
        return Ok((entry.clone(), input.clone()));
    }
    Err(format!("unsupported entry kind \"{}\"", entry.kind))
}

fn cases_of_report(report: &ExactValue) -> (usize, usize) {
    let mut passed = 0usize;
    let mut total = 0usize;
    for story in report
        .get("stories")
        .and_then(ExactValue::as_array)
        .unwrap_or(&[])
    {
        for step in story
            .get("steps")
            .and_then(ExactValue::as_array)
            .unwrap_or(&[])
        {
            total += 1;
            if step.get("status").and_then(ExactValue::as_str) == Some("passed") {
                passed += 1;
            }
        }
    }
    (passed, total)
}

fn default_blind_id() -> String {
    let ts = Utc::now().format("%Y%m%dT%H%M%SZ");
    let suffix: String = Uuid::new_v4()
        .simple()
        .to_string()
        .chars()
        .take(6)
        .collect();
    format!("{ts}-{suffix}")
}

pub fn run_blind_build(
    cwd: &Path,
    words: &[String],
    opts: &BlindBuildOptions,
    env: &BTreeMap<String, String>,
) -> i32 {
    if opts.builds != 1 && opts.builds != 2 {
        write_stderr_safe("--builds must be 1 or 2.\n");
        return 2;
    }
    let Some(root) = git_root(cwd) else {
        write_stderr_safe("pdd test --blind-build needs a Git repository.\nFix: run it inside your project, or run `git init`.\n");
        return 2;
    };
    let real_root = fs::canonicalize(&root).unwrap_or_else(|_| root.clone());

    let mut effective_words: Vec<String> = words.to_vec();
    let mut effective_builds = opts.builds;
    let mut wanted_agent = opts.agent.clone();

    let saved_state: Option<SavedBlindState> = if let Some(ref resume_id) = opts.resume {
        let state_path = real_root
            .join(".pdd")
            .join("blind-build")
            .join(resume_id)
            .join("state.json");
        let Ok(raw) = fs::read_to_string(&state_path) else {
            write_stderr_safe(&format!("Unknown blind build run: {resume_id}\n"));
            return 2;
        };
        let Ok(st) = serde_json::from_str::<SavedBlindState>(&raw) else {
            write_stderr_safe(&format!("Blind build {resume_id} state is invalid.\n"));
            return 2;
        };
        effective_words = st.words.clone();
        effective_builds = st.builds;
        wanted_agent = Some(st.agent.clone());
        Some(st)
    } else {
        None
    };

    let defs = load_configured_agents(&real_root, env);
    let chosen = match wanted_agent.as_deref() {
        None => defs.first().cloned(),
        Some(w) => defs
            .iter()
            .find(|d| d.name.eq_ignore_ascii_case(w) || d.id.eq_ignore_ascii_case(w))
            .cloned(),
    };
    let Some(chosen) = chosen else {
        write_stderr_safe(&format!(
            "Unknown agent: {}\n",
            wanted_agent.unwrap_or_default()
        ));
        return 2;
    };

    let selection = execute_code_test_report(
        cwd,
        &effective_words,
        &CodeTestOptions {
            dry: true,
            ..CodeTestOptions::default()
        },
        env,
    );
    if let Some(err) = selection.error {
        write_stderr_safe(&format!("{err}\n"));
        return 2;
    }
    if selection.runs.is_empty() {
        write_stderr_safe(
            "Blind build needs a Story with a CLI entry (or HTTP target): no runnable step\n",
        );
        return 2;
    }

    let entries = entries_of(&selection.runs);
    let found = selection.found.as_ref().expect("found");
    let files = packet_files(&real_root, &selection.selected, found);
    let report_ref = selection.report.as_ref().expect("dry report");
    let commit = report_ref
        .get("commit")
        .and_then(ExactValue::as_str)
        .map(String::from);
    let dirty = report_ref.get("dirty").and_then(ExactValue::as_bool);
    let story_names: Vec<String> = report_ref
        .get("stories")
        .and_then(ExactValue::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(|s| {
                    s.get("story")
                        .and_then(ExactValue::as_str)
                        .map(String::from)
                })
                .collect()
        })
        .unwrap_or_default();

    let id = opts.resume.clone().unwrap_or_else(default_blind_id);
    let manifest = if let Some(ref st) = saved_state {
        let cur_map: HashMap<&str, &str> = files
            .iter()
            .map(|f| (f.path.as_str(), f.sha256.as_str()))
            .collect();
        if st.manifest.files.len() != files.len()
            || st
                .manifest
                .files
                .iter()
                .any(|f| cur_map.get(f.path.as_str()) != Some(&f.sha256.as_str()))
        {
            write_stderr_safe(&format!(
                "Blind build {id}: the prompts changed since this run; start a new run.\n"
            ));
            return 2;
        }
        if !st.agents.iter().all(|a| Path::new(&a.folder).exists()) {
            write_stderr_safe(&format!(
                "Blind build {id}: the build folders are gone; start a new run.\n"
            ));
            return 2;
        }
        st.manifest.clone()
    } else {
        let m = SavedManifest {
            id: id.clone(),
            commit: commit.clone(),
            dirty,
            stories: story_names,
            files: files
                .iter()
                .map(|f| SavedPacketFile {
                    path: f.path.clone(),
                    sha256: f.sha256.clone(),
                    bytes: f.bytes,
                })
                .collect(),
            excluded: EXCLUDED_LABELS.iter().map(|s| (*s).to_string()).collect(),
            isolation: "folder".to_string(),
        };
        let manifest_text = format!("{}\n", serde_json::to_string_pretty(&m).unwrap_or_default());
        if !write_local_report(
            &real_root,
            &["blind-build", &id, "manifest.json"],
            &manifest_text,
        ) {
            return 1;
        }
        m
    };

    let tmp_root = env
        .get("TMPDIR")
        .filter(|s| !s.trim().is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let base_dir = saved_state
        .as_ref()
        .map(|s| PathBuf::from(&s.base))
        .unwrap_or_else(|| tmp_root.join(format!("pdd-blind-{id}")));

    let mut agents: Vec<SavedAgentRecord> = if let Some(ref st) = saved_state {
        st.agents.clone()
    } else {
        let mut list = Vec::new();
        for idx in 1..=effective_builds {
            list.push(SavedAgentRecord {
                role: "build".to_string(),
                name: format!("build-{idx}"),
                folder: base_dir
                    .join(format!("build-{idx}"))
                    .to_string_lossy()
                    .into_owned(),
                finished: false,
                checkpoint: None,
            });
        }
        if effective_builds == 2 {
            list.push(SavedAgentRecord {
                role: "probe".to_string(),
                name: "probe".to_string(),
                folder: base_dir.join("probe").to_string_lossy().into_owned(),
                finished: false,
                checkpoint: None,
            });
        }
        for item in &list {
            for f in &files {
                let dst = Path::new(&item.folder).join(&f.path);
                if let Some(parent) = dst.parent() {
                    let _ = fs::create_dir_all(parent);
                }
                let _ = fs::write(&dst, &f.content);
            }
        }
        list
    };

    let child_env = stripped_agent_env(env, &chosen.env);
    let timeout_ms = opts.timeout_mins.saturating_mul(60_000).max(1_000);
    let mut agent_runs = 0usize;
    let record_dir = real_root.join(".pdd").join("blind-build").join(&id);
    let _ = fs::create_dir_all(&record_dir);

    for item in &mut agents {
        if item.finished {
            continue;
        }
        agent_runs += 1;
        let brief = if item.role == "build" {
            builder_brief(&item.folder, &entries, item.checkpoint.as_ref())
        } else {
            prober_brief(&item.folder, &entries, item.checkpoint.as_ref())
        };
        let exec = run_command_with_stdin(
            &chosen.command[0],
            &chosen.command[1..],
            Path::new(&item.folder),
            &child_env,
            Some(brief.as_bytes()),
            timeout_ms,
        );
        let log_path = record_dir.join(format!("{}.log", item.name));
        let log_body = format!("{}{}", exec.stdout(), exec.stderr());
        let _ = fs::write(&log_path, &log_body);
        let progress = fs::read_to_string(Path::new(&item.folder).join("pdd-progress.json"))
            .ok()
            .and_then(|s| serde_json::from_str::<Value>(&s).ok());
        let done_by_progress = progress
            .as_ref()
            .and_then(|p| p.get("status"))
            .and_then(Value::as_str)
            == Some("done");
        if exec.ok() || done_by_progress {
            item.finished = true;
            item.checkpoint = None;
        } else {
            let reason = if exec.timed_out() {
                "timed out".to_string()
            } else if let Some(se) = exec.spawn_error() {
                se.to_string()
            } else {
                format!("exit {}", exec.exit_code().unwrap_or(-1))
            };
            let tail: Vec<Value> = log_body
                .lines()
                .rev()
                .take(20)
                .collect::<Vec<_>>()
                .into_iter()
                .rev()
                .map(|l| Value::String(l.to_string()))
                .collect();
            item.finished = false;
            item.checkpoint = Some(serde_json::json!({
                "reason": reason,
                "progress": progress,
                "log_tail": tail,
            }));
        }
    }

    let build_agents: Vec<&SavedAgentRecord> =
        agents.iter().filter(|a| a.role == "build").collect();
    let mut build_rows_exact = Vec::new();
    let mut all_builds_passed = true;
    let mut not_finished_names = Vec::new();

    for (idx, item) in build_agents.iter().enumerate() {
        let num = idx + 1;
        if !item.finished {
            all_builds_passed = false;
            not_finished_names.push(format!("build-{num}"));
            build_rows_exact.push(ExactValue::Object(vec![
                (
                    "build".to_string(),
                    ExactValue::Int(BigInt::from_u64(num as u64)),
                ),
                (
                    "folder".to_string(),
                    ExactValue::String(item.folder.clone()),
                ),
                ("finished".to_string(), ExactValue::Bool(false)),
                (
                    "checkpoint".to_string(),
                    item.checkpoint
                        .as_ref()
                        .map(ExactValue::from_serde)
                        .unwrap_or(ExactValue::Null),
                ),
                ("cases".to_string(), ExactValue::Null),
                ("stories".to_string(), ExactValue::Array(Vec::new())),
            ]));
            continue;
        }
        let checked = execute_code_test_report(
            cwd,
            &effective_words,
            &CodeTestOptions {
                implementation_root: Some(PathBuf::from(&item.folder)),
                ..CodeTestOptions::default()
            },
            env,
        );
        let (passed, total) = checked
            .report
            .as_ref()
            .map(cases_of_report)
            .unwrap_or((0, 0));
        if total == 0 || passed != total {
            all_builds_passed = false;
        }
        let stories = checked
            .report
            .and_then(|r| r.get("stories").cloned())
            .unwrap_or(ExactValue::Array(Vec::new()));
        build_rows_exact.push(ExactValue::Object(vec![
            (
                "build".to_string(),
                ExactValue::Int(BigInt::from_u64(num as u64)),
            ),
            (
                "folder".to_string(),
                ExactValue::String(item.folder.clone()),
            ),
            ("finished".to_string(), ExactValue::Bool(true)),
            ("checkpoint".to_string(), ExactValue::Null),
            (
                "cases".to_string(),
                ExactValue::Object(vec![
                    (
                        "passed".to_string(),
                        ExactValue::Int(BigInt::from_u64(passed as u64)),
                    ),
                    (
                        "total".to_string(),
                        ExactValue::Int(BigInt::from_u64(total as u64)),
                    ),
                ]),
            ),
            ("stories".to_string(), stories),
        ]));
    }

    let mut decision_lists: Vec<(usize, Option<Vec<ExactValue>>, Option<String>)> = Vec::new();
    for (idx, item) in build_agents.iter().enumerate() {
        let p = Path::new(&item.folder).join("pdd-decisions.json");
        match read_json_exact(&p) {
            Ok(ExactValue::Array(arr)) => {
                let objs: Vec<ExactValue> = arr.into_iter().filter(ExactValue::is_object).collect();
                decision_lists.push((idx + 1, Some(objs), None));
            }
            Ok(_) => decision_lists.push((
                idx + 1,
                None,
                Some("pdd-decisions.json is not an array".to_string()),
            )),
            Err(reason) => decision_lists.push((idx + 1, None, Some(reason))),
        }
    }

    let probe_agent = agents.iter().find(|a| a.role == "probe");
    let probe_read: Option<(Option<Vec<ExactValue>>, Option<String>)> = probe_agent.map(|pa| {
        let p = Path::new(&pa.folder).join("pdd-probes.json");
        match read_json_exact(&p) {
            Ok(ExactValue::Array(arr)) => (
                Some(arr.into_iter().filter(ExactValue::is_object).collect()),
                None,
            ),
            Ok(_) => (None, Some("pdd-probes.json is not an array".to_string())),
            Err(reason) => (None, Some(reason)),
        }
    });

    let comparison_skipped = if effective_builds == 2 && !not_finished_names.is_empty() {
        Some(format!("{} not finished", not_finished_names.join(", ")))
    } else {
        None
    };

    let mut comparison_val = ExactValue::Null;
    let mut keys_diff: HashMap<String, Option<bool>> = HashMap::new();
    let mut agree_ok = true;

    if effective_builds == 2 && comparison_skipped.is_none() {
        let mut inputs_map: Vec<CollectedInput> = Vec::new();
        let mut seen_keys = HashSet::new();
        let mut dropped = Vec::new();
        let mut add_item =
            |source: &str, topic: Option<String>, item: &ExactValue| match admit_input(
                item, &entries,
            ) {
                Ok((entry, input)) => {
                    let k = input_key(&entry.entry_path, &entry.operation, &input);
                    if seen_keys.insert(k.clone()) {
                        inputs_map.push(CollectedInput {
                            key: k,
                            source: source.to_string(),
                            topic,
                            entry,
                            input,
                        });
                    }
                }
                Err(reason) => {
                    dropped.push(ExactValue::Object(vec![
                        ("source".to_string(), ExactValue::String(source.to_string())),
                        (
                            "topic".to_string(),
                            topic.map(ExactValue::String).unwrap_or(ExactValue::Null),
                        ),
                        (
                            "input".to_string(),
                            item.get("input").cloned().unwrap_or(ExactValue::Null),
                        ),
                        ("reason".to_string(), ExactValue::String(reason)),
                    ]));
                }
            };

        for run in &selection.runs {
            let item = ExactValue::Object(vec![
                (
                    "entry_path".to_string(),
                    ExactValue::String(run.entry_path.clone()),
                ),
                (
                    "operation".to_string(),
                    ExactValue::String(run.operation.clone()),
                ),
                ("input".to_string(), run.input.clone()),
            ]);
            add_item("case", None, &item);
        }
        for (_, list_opt, _) in &decision_lists {
            for dec in list_opt.iter().flatten() {
                if let Some(ex) = dec.get("example") {
                    let topic = dec
                        .get("topic")
                        .and_then(ExactValue::as_str)
                        .map(String::from);
                    add_item("decision", topic, ex);
                }
            }
        }
        if let Some((Some(ref plist), _)) = probe_read {
            for pr in plist {
                let topic = pr
                    .get("topic")
                    .and_then(ExactValue::as_str)
                    .map(String::from);
                for inp in pr
                    .get("inputs")
                    .and_then(ExactValue::as_array)
                    .unwrap_or(&[])
                {
                    add_item("probe", topic.clone(), inp);
                }
            }
        }

        let mut http_sessions: HashMap<String, Result<HttpSession, String>> = HashMap::new();
        let mut agreed = 0usize;
        let mut differences = Vec::new();
        let mut inconclusive = Vec::new();

        for item in &inputs_map {
            let mut results = Vec::new();
            let mut infra_reasons = Vec::new();
            for ba in &build_agents {
                let outcome = if item.entry.kind == "cli" {
                    run_cli_step(
                        &item.entry.words,
                        &item.input,
                        Path::new(&ba.folder),
                        &item.entry.binding.env,
                        env,
                        item.entry.binding.timeout_ms,
                    )
                } else if item.entry.kind == "http" {
                    let sk = format!(
                        "{}\0{}\0{}",
                        ba.folder, item.entry.entry_path, item.entry.operation
                    );
                    let sess = http_sessions.entry(sk).or_insert_with(|| {
                        HttpSession::start(&item.entry.binding, Path::new(&ba.folder), env)
                    });
                    match sess {
                        Ok(s) => s.invoke(&item.input, false, None),
                        Err(e) => TransportOutcome::NotRun { reason: e.clone() },
                    }
                } else {
                    TransportOutcome::NotRun {
                        reason: format!(
                            "Unsupported blind-build transport \"{}\".",
                            item.entry.kind
                        ),
                    }
                };
                match outcome {
                    TransportOutcome::NotRun { reason } => {
                        infra_reasons.push(reason.clone());
                        results.push(ExactValue::Object(vec![(
                            "not_run".to_string(),
                            ExactValue::String(reason),
                        )]));
                    }
                    TransportOutcome::Ok { result } => {
                        results.push(normalize_build_output(&result, &ba.folder));
                    }
                    TransportOutcome::Error { error, .. } => {
                        results.push(ExactValue::Object(vec![(
                            "error".to_string(),
                            normalize_build_output(&error, &ba.folder),
                        )]));
                    }
                }
            }

            if !infra_reasons.is_empty() {
                keys_diff.insert(item.key.clone(), None);
                inconclusive.push(ExactValue::Object(vec![
                    (
                        "source".to_string(),
                        ExactValue::String(item.source.clone()),
                    ),
                    (
                        "topic".to_string(),
                        item.topic
                            .clone()
                            .map(ExactValue::String)
                            .unwrap_or(ExactValue::Null),
                    ),
                    (
                        "entry_path".to_string(),
                        ExactValue::String(item.entry.entry_path.clone()),
                    ),
                    (
                        "operation".to_string(),
                        ExactValue::String(item.entry.operation.clone()),
                    ),
                    ("input".to_string(), item.input.clone()),
                    (
                        "reason".to_string(),
                        ExactValue::String(infra_reasons.join("; ")),
                    ),
                    ("results".to_string(), ExactValue::Array(results)),
                ]));
                continue;
            }

            let same = results.iter().all(|r| exact_deep_eq(r, &results[0]));
            keys_diff.insert(item.key.clone(), Some(!same));
            if same {
                agreed += 1;
            } else {
                differences.push(ExactValue::Object(vec![
                    (
                        "source".to_string(),
                        ExactValue::String(item.source.clone()),
                    ),
                    (
                        "topic".to_string(),
                        item.topic
                            .clone()
                            .map(ExactValue::String)
                            .unwrap_or(ExactValue::Null),
                    ),
                    (
                        "entry_path".to_string(),
                        ExactValue::String(item.entry.entry_path.clone()),
                    ),
                    (
                        "operation".to_string(),
                        ExactValue::String(item.entry.operation.clone()),
                    ),
                    ("input".to_string(), item.input.clone()),
                    ("results".to_string(), ExactValue::Array(results)),
                ]));
            }
        }
        for sess in http_sessions.into_values().flatten() {
            let mut s = sess;
            s.close();
        }

        if !differences.is_empty() || !inconclusive.is_empty() {
            agree_ok = false;
        }
        comparison_val = ExactValue::Object(vec![
            (
                "inputs".to_string(),
                ExactValue::Int(BigInt::from_u64(inputs_map.len() as u64)),
            ),
            (
                "agreed".to_string(),
                ExactValue::Int(BigInt::from_u64(agreed as u64)),
            ),
            ("differences".to_string(), ExactValue::Array(differences)),
            ("inconclusive".to_string(), ExactValue::Array(inconclusive)),
            ("dropped".to_string(), ExactValue::Array(dropped)),
        ]);
    }
    if let Some(pa) = probe_agent {
        if !pa.finished {
            agree_ok = false;
        }
    }

    let decisions_exact: Vec<ExactValue> = decision_lists
        .into_iter()
        .map(|(num, list_opt, reason)| {
            ExactValue::Object(vec![
                (
                    "build".to_string(),
                    ExactValue::Int(BigInt::from_u64(num as u64)),
                ),
                (
                    "reason".to_string(),
                    reason.map(ExactValue::String).unwrap_or(ExactValue::Null),
                ),
                (
                    "list".to_string(),
                    list_opt.map(ExactValue::Array).unwrap_or(ExactValue::Null),
                ),
            ])
        })
        .collect();

    let probes_exact = match (probe_agent, probe_read) {
        (Some(pa), Some((list_opt, reason))) => ExactValue::Object(vec![
            ("folder".to_string(), ExactValue::String(pa.folder.clone())),
            ("finished".to_string(), ExactValue::Bool(pa.finished)),
            (
                "checkpoint".to_string(),
                pa.checkpoint
                    .as_ref()
                    .map(ExactValue::from_serde)
                    .unwrap_or(ExactValue::Null),
            ),
            (
                "reason".to_string(),
                reason.map(ExactValue::String).unwrap_or(ExactValue::Null),
            ),
            (
                "list".to_string(),
                list_opt.map(ExactValue::Array).unwrap_or(ExactValue::Null),
            ),
        ]),
        _ => ExactValue::Null,
    };

    let mut report_entries = vec![
        (
            "target".to_string(),
            ExactValue::String("blind-build".to_string()),
        ),
        ("id".to_string(), ExactValue::String(id.clone())),
        (
            "commit".to_string(),
            commit
                .clone()
                .map(ExactValue::String)
                .unwrap_or(ExactValue::Null),
        ),
        (
            "dirty".to_string(),
            dirty.map(ExactValue::Bool).unwrap_or(ExactValue::Null),
        ),
        (
            "agent_runs".to_string(),
            ExactValue::Int(BigInt::from_u64(agent_runs as u64)),
        ),
        ("agent".to_string(), ExactValue::String(chosen.name.clone())),
        (
            "isolation".to_string(),
            ExactValue::String("folder".to_string()),
        ),
        (
            "manifest".to_string(),
            ExactValue::from_serde(&serde_json::to_value(&manifest).unwrap_or(Value::Null)),
        ),
        ("builds".to_string(), ExactValue::Array(build_rows_exact)),
        ("comparison".to_string(), comparison_val),
    ];
    if let Some(ref skipped) = comparison_skipped {
        report_entries.push((
            "comparison_skipped".to_string(),
            ExactValue::String(skipped.clone()),
        ));
    }
    report_entries.push(("decisions".to_string(), ExactValue::Array(decisions_exact)));
    report_entries.push(("probes".to_string(), probes_exact));
    let report = ExactValue::Object(report_entries);

    let saved = SavedBlindState {
        words: effective_words,
        builds: effective_builds,
        agent: chosen.name,
        base: base_dir.to_string_lossy().into_owned(),
        manifest,
        agents,
    };
    let state_text = format!(
        "{}\n",
        serde_json::to_string_pretty(&saved).unwrap_or_default()
    );
    let report_pretty = format!("{}\n", stringify_exact_json_pretty(&report, 2));
    if !write_local_report(&real_root, &["blind-build", &id, "state.json"], &state_text) {
        return 1;
    }
    if !write_local_report(
        &real_root,
        &["blind-build", &id, "report.json"],
        &report_pretty,
    ) {
        return 1;
    }
    if !write_local_report(&real_root, &["blind-build", "latest.json"], &report_pretty) {
        return 1;
    }

    if opts.json {
        let _ = write_stdout_epipe_safe(&format!("{}\n", stringify_exact_json(&report)));
    } else {
        let summary = format!(
            "Blind build {id}: {} build(s)\nManifest: .pdd/blind-build/{id}/manifest.json\nReport: .pdd/blind-build/{id}/report.json\n",
            effective_builds
        );
        let _ = write_stdout_epipe_safe(&summary);
    }

    if commit.is_some() && all_builds_passed && agree_ok {
        0
    } else {
        1
    }
}
