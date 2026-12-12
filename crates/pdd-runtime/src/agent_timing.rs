// Prompt: prompts/cli/agent-timing.prompt.md

//! Reads local coding-agent session logs (Claude Code, Codex, Antigravity) for one repository
//! and turns them into active-time turns: numbers only, never text or code.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use chrono::{DateTime, SecondsFormat, Utc};
use regex::Regex;
use serde_json::{json, Value};

/// A silent gap inside a turn that is longer than this counts as 0 seconds.
pub const MAX_SILENT_GAP_MS: i64 = 5 * 60 * 1000;
/// Only logs changed in the last 7 days are read.
pub const RECENT_WINDOW_MS: i64 = 7 * 24 * 60 * 60 * 1000;
/// At most this many turns are returned (newest first by end time).
pub const MAX_TURNS: usize = 500;
/// A prompt in AGY history matches a transcript prompt within this many milliseconds.
const AGY_HISTORY_MATCH_MS: i64 = 5_000;
/// One log file larger than this is skipped.
const MAX_FILE_BYTES: u64 = 256 * 1024 * 1024;
/// Bytes read from the top of a Codex file to find its folder before a full read.
const CODEX_HEAD_BYTES: usize = 64 * 1024;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Agent {
    ClaudeCode,
    Codex,
    Agy,
}

impl Agent {
    pub fn as_str(self) -> &'static str {
        match self {
            Agent::ClaudeCode => "claude-code",
            Agent::Codex => "codex",
            Agent::Agy => "agy",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Prompt,
    Code,
}

impl Phase {
    pub fn as_str(self) -> &'static str {
        match self {
            Phase::Prompt => "prompt",
            Phase::Code => "code",
        }
    }
}

/// One span of active agent work, ready to upload.
#[derive(Debug, Clone, PartialEq)]
pub struct AgentTurn {
    pub session_id: String,
    pub turn_id: String,
    pub repo_slug: String,
    pub agent: Agent,
    pub phase: Phase,
    pub started_at_ms: i64,
    pub ended_at_ms: i64,
    pub input_tokens: u64,
    pub output_tokens: u64,
}

impl AgentTurn {
    pub fn duration_seconds(&self) -> f64 {
        ((self.ended_at_ms - self.started_at_ms).max(0) as f64) / 1000.0
    }

    pub fn key(&self) -> String {
        format!("{}::{}", self.session_id, self.turn_id)
    }

    /// The JSON shape `POST /v2/runtime/agent-turns` accepts.
    pub fn to_json(&self) -> Value {
        json!({
            "session_id": self.session_id,
            "turn_id": self.turn_id,
            "repo_slug": self.repo_slug,
            "agent": self.agent.as_str(),
            "phase": self.phase.as_str(),
            "started_at": iso_ms(self.started_at_ms),
            "ended_at": iso_ms(self.ended_at_ms),
            "duration_seconds": (self.duration_seconds() * 10.0).round() / 10.0,
            "input_tokens": self.input_tokens,
            "output_tokens": self.output_tokens,
        })
    }
}

/// One turn as read from a log: a person's prompt and the agent steps that answer it.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct RawTurn {
    pub turn_id: String,
    pub prompt_ms: i64,
    pub step_ms: Vec<i64>,
    pub edited: Vec<String>,
    pub input_tokens: u64,
    pub output_tokens: u64,
}

fn iso_ms(ms: i64) -> String {
    DateTime::<Utc>::from_timestamp_millis(ms)
        .map(|dt| dt.to_rfc3339_opts(SecondsFormat::Millis, true))
        .unwrap_or_default()
}

fn parse_ts(value: Option<&Value>) -> Option<i64> {
    let raw = value?.as_str()?;
    DateTime::parse_from_rfc3339(raw.trim())
        .ok()
        .map(|dt| dt.timestamp_millis())
}

// ---------- phase rules ----------

const PROMPT_PATH_PARTS: [&str; 4] = ["prompts/", "user_stories/", "stories/", "tests/runtime/"];
const PROMPT_FILE_NAMES: [&str; 2] = ["architecture.json", ".pddrc"];

/// A changed file counts as prompt work when it is a PDD prompt, Story or runtime test file.
pub fn classify_path(path: &str) -> Phase {
    let p = path.replace('\\', "/");
    let lower = p.to_ascii_lowercase();
    let name = lower.rsplit('/').next().unwrap_or(&lower);
    let in_prompt_dir = PROMPT_PATH_PARTS
        .iter()
        .any(|part| lower.starts_with(part) || lower.contains(&format!("/{part}")));
    if in_prompt_dir || lower.ends_with(".prompt.md") || PROMPT_FILE_NAMES.contains(&name) {
        Phase::Prompt
    } else {
        Phase::Code
    }
}

/// The phase of a turn from the files it changed; `None` when it changed no file.
/// More prompt files than code files means prompt; otherwise code (a tie is code,
/// because prompt edits made together with code are part of building the code).
pub fn turn_phase(edited: &[String]) -> Option<Phase> {
    let unique: HashSet<&str> = edited.iter().map(String::as_str).collect();
    if unique.is_empty() {
        return None;
    }
    let prompt = unique
        .iter()
        .filter(|p| classify_path(p) == Phase::Prompt)
        .count();
    let code = unique.len() - prompt;
    Some(if prompt > code {
        Phase::Prompt
    } else {
        Phase::Code
    })
}

/// The active spans of one turn: its prompt and steps, split where the log is silent for
/// more than 5 minutes. A span with no length is dropped.
pub fn active_segments(turn: &RawTurn) -> Vec<(i64, i64)> {
    let mut times = turn.step_ms.clone();
    times.retain(|t| *t >= turn.prompt_ms);
    times.sort_unstable();
    let mut segments: Vec<(i64, i64)> = Vec::new();
    let mut start = turn.prompt_ms;
    let mut last = turn.prompt_ms;
    for t in times {
        if t - last > MAX_SILENT_GAP_MS {
            if last > start {
                segments.push((start, last));
            }
            start = t;
        }
        last = t;
    }
    if last > start {
        segments.push((start, last));
    }
    segments
}

/// Splits each turn at silent gaps over 5 minutes, gives turns that changed no file the
/// phase of the next turn that did (else the previous one), and drops sessions that never
/// changed a file.
pub fn finish_session(
    session_id: &str,
    agent: Agent,
    repo_slug: &str,
    mut raw: Vec<RawTurn>,
) -> Vec<AgentTurn> {
    raw.sort_by_key(|t| t.prompt_ms);
    let own: Vec<Option<Phase>> = raw.iter().map(|t| turn_phase(&t.edited)).collect();
    let mut out = Vec::new();
    for (i, turn) in raw.iter().enumerate() {
        let phase = own[i]
            .or_else(|| own[i + 1..].iter().flatten().next().copied())
            .or_else(|| own[..i].iter().rev().flatten().next().copied());
        let Some(phase) = phase else { continue };
        for (n, (s, e)) in active_segments(turn).into_iter().enumerate() {
            let turn_id = if n == 0 {
                turn.turn_id.clone()
            } else {
                format!("{}#{}", turn.turn_id, n + 1)
            };
            out.push(AgentTurn {
                session_id: session_id.to_string(),
                turn_id,
                repo_slug: repo_slug.to_string(),
                agent,
                phase,
                started_at_ms: s,
                ended_at_ms: e,
                input_tokens: if n == 0 { turn.input_tokens } else { 0 },
                output_tokens: if n == 0 { turn.output_tokens } else { 0 },
            });
        }
    }
    out
}

// ---------- Claude Code ----------

const CLAUDE_EDIT_TOOLS: [&str; 4] = ["Edit", "Write", "MultiEdit", "NotebookEdit"];

/// Tags that wrap text Claude Code writes for itself, not text a person typed.
const CLAUDE_AGENT_TAGS: [&str; 1] = ["task-notification"];
/// Tags for a person's local `/command` or `!bash` line: not agent work and not a prompt.
const CLAUDE_LOCAL_TAGS: [&str; 9] = [
    "command-name",
    "command-message",
    "command-args",
    "local-command-stdout",
    "local-command-stderr",
    "local-command-caveat",
    "bash-input",
    "bash-stdout",
    "bash-stderr",
];

fn leading_tag(text: &str) -> Option<&str> {
    let rest = text.trim_start().strip_prefix('<')?;
    let end = rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '-' || c == '_'))?;
    Some(&rest[..end])
}

fn claude_string_kind(text: &str) -> ClaudeUserKind {
    if text.trim().is_empty() {
        return ClaudeUserKind::Ignore;
    }
    match leading_tag(text) {
        Some(tag) if CLAUDE_AGENT_TAGS.contains(&tag) => ClaudeUserKind::Step,
        Some(tag) if CLAUDE_LOCAL_TAGS.contains(&tag) => ClaudeUserKind::Ignore,
        // Anything else a person sent, including pasted text in a tag, is a prompt.
        _ => ClaudeUserKind::Prompt,
    }
}

fn claude_text_kind(content: &Value) -> ClaudeUserKind {
    match content {
        Value::String(s) => claude_string_kind(s),
        Value::Array(blocks) => {
            let mut kind = ClaudeUserKind::Ignore;
            for b in blocks {
                match b.get("type").and_then(Value::as_str) {
                    Some("tool_result") => return ClaudeUserKind::Step,
                    Some("text") => {
                        let text = b.get("text").and_then(Value::as_str).unwrap_or("");
                        match claude_string_kind(text) {
                            ClaudeUserKind::Prompt => kind = ClaudeUserKind::Prompt,
                            ClaudeUserKind::Step if !matches!(kind, ClaudeUserKind::Prompt) => {
                                kind = ClaudeUserKind::Step
                            }
                            _ => {}
                        }
                    }
                    Some("image") => kind = ClaudeUserKind::Prompt,
                    _ => {}
                }
            }
            kind
        }
        _ => ClaudeUserKind::Ignore,
    }
}

enum ClaudeUserKind {
    Prompt,
    Step,
    Ignore,
}

/// Reads one Claude Code session log. Tool results are saved as "user" lines; they are agent
/// steps, not prompts.
pub fn parse_claude_session(content: &str) -> Vec<RawTurn> {
    let mut turns: Vec<RawTurn> = Vec::new();
    let mut current: Option<RawTurn> = None;
    let mut seen_usage: HashSet<String> = HashSet::new();
    for line in content.lines() {
        let Ok(rec) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        let Some(ts) = parse_ts(rec.get("timestamp")) else {
            continue;
        };
        let kind = rec.get("type").and_then(Value::as_str).unwrap_or("");
        if rec.get("isMeta").and_then(Value::as_bool) == Some(true) {
            continue;
        }
        let message = rec.get("message");
        match kind {
            "user" => {
                let content = message
                    .and_then(|m| m.get("content"))
                    .unwrap_or(&Value::Null);
                match claude_text_kind(content) {
                    ClaudeUserKind::Prompt => {
                        if let Some(t) = current.take() {
                            turns.push(t);
                        }
                        let id = rec
                            .get("uuid")
                            .and_then(Value::as_str)
                            .map(str::to_string)
                            .unwrap_or_else(|| format!("t-{ts}"));
                        current = Some(RawTurn {
                            turn_id: id,
                            prompt_ms: ts,
                            ..RawTurn::default()
                        });
                    }
                    ClaudeUserKind::Step => {
                        if let Some(t) = current.as_mut() {
                            t.step_ms.push(ts);
                        }
                    }
                    ClaudeUserKind::Ignore => {}
                }
            }
            "assistant" => {
                let Some(t) = current.as_mut() else { continue };
                t.step_ms.push(ts);
                let Some(m) = message else { continue };
                if let Some(blocks) = m.get("content").and_then(Value::as_array) {
                    for b in blocks {
                        if b.get("type").and_then(Value::as_str) != Some("tool_use") {
                            continue;
                        }
                        let name = b.get("name").and_then(Value::as_str).unwrap_or("");
                        let input = b.get("input");
                        if name == "Bash" {
                            if let Some(cmd) =
                                input.and_then(|i| i.get("command")).and_then(Value::as_str)
                            {
                                shell_written_paths(cmd, &mut t.edited);
                            }
                            continue;
                        }
                        if !CLAUDE_EDIT_TOOLS.contains(&name) {
                            continue;
                        }
                        let path = input
                            .and_then(|i| i.get("file_path").or_else(|| i.get("notebook_path")))
                            .and_then(Value::as_str);
                        if let Some(p) = path {
                            t.edited.push(p.to_string());
                        }
                    }
                }
                if let Some(usage) = m.get("usage") {
                    let id = m
                        .get("id")
                        .and_then(Value::as_str)
                        .unwrap_or("")
                        .to_string();
                    if id.is_empty() || seen_usage.insert(id) {
                        let n = |k: &str| usage.get(k).and_then(Value::as_u64).unwrap_or(0);
                        t.input_tokens += n("input_tokens")
                            + n("cache_creation_input_tokens")
                            + n("cache_read_input_tokens");
                        t.output_tokens += n("output_tokens");
                    }
                }
            }
            _ => {}
        }
    }
    if let Some(t) = current {
        turns.push(t);
    }
    turns
}

/// Claude Code names a project folder after the working folder, with every character that
/// is not a letter or a digit replaced by `-` (so `pdd_cloud` becomes `pdd-cloud`).
pub fn claude_project_dir_name(path: &Path) -> String {
    path.to_string_lossy()
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '-' })
        .collect()
}

fn claude_session_cwd(content: &str) -> Option<String> {
    for line in content.lines().take(200) {
        let Ok(rec) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        if let Some(cwd) = rec.get("cwd").and_then(Value::as_str) {
            return Some(cwd.to_string());
        }
    }
    None
}

// ---------- Codex ----------

fn patch_file_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"\*\*\* (?:Update|Add|Delete) File: ([^\n\r\\]+)").expect("valid regex")
    })
}

fn patch_paths(text: &str, out: &mut Vec<String>) {
    for cap in patch_file_re().captures_iter(text) {
        let p = cap[1].trim();
        if !p.is_empty() {
            out.push(p.to_string());
        }
    }
}

fn re(cell: &'static OnceLock<Regex>, pattern: &str) -> &'static Regex {
    cell.get_or_init(|| Regex::new(pattern).expect("valid regex"))
}

fn looks_like_file(token: &str) -> bool {
    let t = token.trim_matches(|c| c == '"' || c == '\'' || c == '`');
    !t.is_empty()
        && t.len() < 300
        && !t.starts_with('-')
        && !t.starts_with("/dev/")
        && !t.contains("://")
        && !t.contains('$')
        && !t.contains('*')
        && (t.contains('/')
            || t.rsplit_once('.')
                .is_some_and(|(stem, ext)| !stem.is_empty() && !ext.is_empty() && ext.len() <= 8))
        && t.chars()
            .all(|c| c.is_ascii_alphanumeric() || "._-/~+@".contains(c))
}

fn push_file(token: &str, out: &mut Vec<String>) {
    let t = token.trim_matches(|c| c == '"' || c == '\'' || c == '`');
    if looks_like_file(t) {
        out.push(t.to_string());
    }
}

/// Files a shell command or script writes: redirections, `tee`, in-place `sed`/`perl`,
/// `cp`/`mv` targets, `apply_patch` patches, and quoted file names in scripts that write files.
pub fn shell_written_paths(command: &str, out: &mut Vec<String>) {
    static REDIRECT: OnceLock<Regex> = OnceLock::new();
    static TEE: OnceLock<Regex> = OnceLock::new();
    static INPLACE: OnceLock<Regex> = OnceLock::new();
    static COPY: OnceLock<Regex> = OnceLock::new();
    static SCRIPT_WRITE: OnceLock<Regex> = OnceLock::new();
    static QUOTED: OnceLock<Regex> = OnceLock::new();
    patch_paths(command, out);
    for cap in re(&REDIRECT, r#"(?:^|[^0-9&><])>>?[ \t]*([^\s;&|<>()]+)"#).captures_iter(command) {
        push_file(&cap[1], out);
    }
    for cap in re(&TEE, r#"\btee\s+(?:-a\s+)?([^\s;&|<>]+)"#).captures_iter(command) {
        push_file(&cap[1], out);
    }
    for line in command.lines() {
        if re(
            &INPLACE,
            r#"\b(?:sed|perl|ruby)\s+(?:-[a-zA-Z]*i|--in-place|-pi)"#,
        )
        .is_match(line)
        {
            // The file names are the plain words after the quoted expression.
            let mut quoted = false;
            let mut quote = ' ';
            let mut word = String::new();
            let mut words = Vec::new();
            for c in line.chars() {
                if quoted {
                    if c == quote {
                        quoted = false;
                    }
                    continue;
                }
                if c == '\'' || c == '"' {
                    quoted = true;
                    quote = c;
                    continue;
                }
                if c.is_whitespace() || ";&|".contains(c) {
                    if !word.is_empty() {
                        words.push(std::mem::take(&mut word));
                    }
                } else {
                    word.push(c);
                }
            }
            if !word.is_empty() {
                words.push(word);
            }
            for w in words.iter().skip(1) {
                push_file(w, out);
            }
        }
        if let Some(cap) = re(
            &COPY,
            r#"(?:^|[;&|]\s*)\s*(?:cp|mv)\s+(?:-\S+\s+)*\S+\s+([^\s;&|]+)\s*$"#,
        )
        .captures(line.trim())
        {
            push_file(&cap[1], out);
        }
    }
    if re(
        &SCRIPT_WRITE,
        r#"write_text\(|write_bytes\(|writeFileSync|appendFileSync|fs\.write|\.write\(|open\([^)]*['"](?:w|a|x|wb|ab|w\+|a\+)['"]"#,
    )
    .is_match(command)
    {
        for cap in re(&QUOTED, r#"['"]([^'"\s]{1,299})['"]"#).captures_iter(command) {
            push_file(&cap[1], out);
        }
    }
}

struct CodexTurn {
    raw: RawTurn,
    cwd: Option<String>,
}

fn codex_user_text(payload: &Value) -> bool {
    if payload.get("type").and_then(Value::as_str) != Some("message")
        || payload.get("role").and_then(Value::as_str) != Some("user")
    {
        return false;
    }
    let text: String = payload
        .get("content")
        .and_then(Value::as_array)
        .map(|blocks| {
            blocks
                .iter()
                .filter_map(|b| b.get("text").and_then(Value::as_str))
                .collect::<Vec<_>>()
                .join(" ")
        })
        .unwrap_or_default();
    let t = text.trim_start();
    !t.is_empty() && !t.starts_with('<')
}

/// Reads one Codex session log and keeps the turns whose working folder is inside `repo_root`.
pub fn parse_codex_session(content: &str, repo_root: &Path) -> Vec<RawTurn> {
    let mut cwd: Option<String> = None;
    let mut current: Option<CodexTurn> = None;
    let mut done: Vec<CodexTurn> = Vec::new();
    let mut counter = 0usize;
    let start_turn = |ts: i64, cwd: &Option<String>, counter: &mut usize, id: Option<&str>| {
        *counter += 1;
        CodexTurn {
            raw: RawTurn {
                turn_id: id
                    .map(str::to_string)
                    .unwrap_or_else(|| format!("turn-{counter}")),
                prompt_ms: ts,
                ..RawTurn::default()
            },
            cwd: cwd.clone(),
        }
    };
    for line in content.lines() {
        let Ok(rec) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        let Some(ts) = parse_ts(rec.get("timestamp")) else {
            continue;
        };
        let kind = rec.get("type").and_then(Value::as_str).unwrap_or("");
        let payload = rec.get("payload").unwrap_or(&Value::Null);
        let ptype = payload.get("type").and_then(Value::as_str).unwrap_or("");
        match (kind, ptype) {
            ("session_meta", _) | ("turn_context", _) => {
                if let Some(c) = payload.get("cwd").and_then(Value::as_str) {
                    cwd = Some(c.to_string());
                    if kind == "turn_context" {
                        if let Some(t) = current.as_mut() {
                            t.cwd = cwd.clone();
                        }
                    }
                }
            }
            ("event_msg", "task_started") => {
                let id = payload.get("turn_id").and_then(Value::as_str);
                match current.as_mut() {
                    // The user message that opened this turn came first: keep its time.
                    Some(t) if t.raw.step_ms.is_empty() => {
                        if let Some(id) = id {
                            t.raw.turn_id = id.to_string();
                        }
                    }
                    _ => {
                        if let Some(t) = current.take() {
                            done.push(t);
                        }
                        current = Some(start_turn(ts, &cwd, &mut counter, id));
                    }
                }
            }
            ("event_msg", "task_complete") | ("event_msg", "turn_aborted") => {
                if let Some(mut t) = current.take() {
                    t.raw.step_ms.push(ts);
                    done.push(t);
                }
            }
            ("event_msg", "user_message") => {
                if current.is_none() {
                    current = Some(start_turn(ts, &cwd, &mut counter, None));
                } else if let Some(t) = current.as_mut() {
                    t.raw.step_ms.push(ts);
                }
            }
            ("response_item", _) if current.is_none() && codex_user_text(payload) => {
                current = Some(start_turn(ts, &cwd, &mut counter, None));
            }
            _ => {
                let Some(t) = current.as_mut() else { continue };
                t.raw.step_ms.push(ts);
                if kind == "response_item" {
                    for key in ["input", "arguments"] {
                        if let Some(text) = payload.get(key).and_then(Value::as_str) {
                            shell_written_paths(&unescape_json_text(text), &mut t.raw.edited);
                        }
                    }
                }
                if kind == "event_msg" && ptype == "item_completed" {
                    let item = payload.get("item").unwrap_or(&Value::Null);
                    match item.get("type").and_then(Value::as_str) {
                        Some("FileChange") => {
                            if let Some(changes) = item.get("changes").and_then(Value::as_object) {
                                t.raw.edited.extend(changes.keys().cloned());
                            }
                        }
                        Some("CommandExecution") => {
                            if let Some(cmd) = item.get("command").and_then(Value::as_str) {
                                shell_written_paths(cmd, &mut t.raw.edited);
                            }
                        }
                        _ => {}
                    }
                }
                if kind == "event_msg" && ptype == "token_count" {
                    let last = payload.get("info").and_then(|i| i.get("last_token_usage"));
                    if let Some(u) = last {
                        t.raw.input_tokens +=
                            u.get("input_tokens").and_then(Value::as_u64).unwrap_or(0);
                        t.raw.output_tokens +=
                            u.get("output_tokens").and_then(Value::as_u64).unwrap_or(0);
                    }
                }
            }
        }
    }
    if let Some(t) = current {
        done.push(t);
    }
    done.into_iter()
        .filter(|t| t.cwd.as_deref().is_some_and(|c| path_inside(repo_root, c)))
        .map(|t| t.raw)
        .collect()
}

/// Tool inputs often hold a JSON string inside a string; turn `\n` and `\"` back into text.
fn unescape_json_text(text: &str) -> String {
    text.replace("\\n", "\n")
        .replace("\\\"", "\"")
        .replace("\\'", "'")
}

fn codex_head_cwd(head: &str) -> Option<String> {
    for line in head.lines() {
        let Ok(rec) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        let kind = rec.get("type").and_then(Value::as_str).unwrap_or("");
        if kind == "session_meta" || kind == "turn_context" {
            if let Some(c) = rec
                .get("payload")
                .and_then(|p| p.get("cwd"))
                .and_then(Value::as_str)
            {
                return Some(c.to_string());
            }
        }
    }
    None
}

// ---------- Antigravity (AGY) ----------

const AGY_EDIT_TOOLS: [&str; 5] = [
    "write_to_file",
    "replace_file_content",
    "multi_replace_file_content",
    "edit_file",
    "create_file",
];

/// Reads one AGY transcript. `workspace_at(ms)` gives the folder AGY recorded for the prompt
/// sent at that time; only turns whose folder is inside `repo_root` are kept.
pub fn parse_agy_transcript(
    content: &str,
    repo_root: &Path,
    workspace_at: &dyn Fn(i64) -> Option<String>,
) -> Vec<RawTurn> {
    let mut turns: Vec<(RawTurn, bool)> = Vec::new();
    for line in content.lines() {
        let Ok(rec) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        let Some(ts) = parse_ts(rec.get("created_at")) else {
            continue;
        };
        let source = rec.get("source").and_then(Value::as_str).unwrap_or("");
        if source.starts_with("USER") {
            let id = rec
                .get("step_index")
                .map(|v| format!("step-{v}"))
                .unwrap_or_else(|| format!("t-{ts}"));
            let inside = workspace_at(ts).is_some_and(|w| path_inside(repo_root, &w));
            turns.push((
                RawTurn {
                    turn_id: id,
                    prompt_ms: ts,
                    ..RawTurn::default()
                },
                inside,
            ));
            continue;
        }
        let Some((t, _)) = turns.last_mut() else {
            continue;
        };
        t.step_ms.push(ts);
        let n = |k: &str| rec.get(k).and_then(Value::as_u64).unwrap_or(0);
        t.input_tokens += n("input_tokens") + n("cache_read_tokens");
        t.output_tokens += n("output_tokens");
        if let Some(calls) = rec.get("tool_calls").and_then(Value::as_array) {
            for call in calls {
                let name = call.get("name").and_then(Value::as_str).unwrap_or("");
                let args = call.get("args");
                if name == "run_command" {
                    if let Some(cmd) = args
                        .and_then(|a| a.get("CommandLine"))
                        .and_then(Value::as_str)
                    {
                        shell_written_paths(cmd, &mut t.edited);
                    }
                    continue;
                }
                if !AGY_EDIT_TOOLS.contains(&name) {
                    continue;
                }
                for key in ["TargetFile", "AbsolutePath", "Path", "file_path"] {
                    if let Some(p) = args.and_then(|a| a.get(key)).and_then(Value::as_str) {
                        t.edited.push(p.to_string());
                        break;
                    }
                }
            }
        }
    }
    turns
        .into_iter()
        .filter(|(_, inside)| *inside)
        .map(|(t, _)| t)
        .collect()
}

/// Prompt times and folders from AGY `history.jsonl` files, sorted by time.
pub fn parse_agy_history(content: &str) -> Vec<(i64, String)> {
    let mut out = Vec::new();
    for line in content.lines() {
        let Ok(rec) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        let Some(ts) = rec.get("timestamp").and_then(Value::as_i64) else {
            continue;
        };
        let Some(ws) = rec.get("workspace").and_then(Value::as_str) else {
            continue;
        };
        let ms = if ts > 1_000_000_000_000 {
            ts
        } else {
            ts * 1000
        };
        out.push((ms, ws.to_string()));
    }
    out.sort();
    out
}

fn nearest_workspace(history: &[(i64, String)], ms: i64) -> Option<String> {
    let idx = history.partition_point(|(t, _)| *t < ms);
    let mut best: Option<&(i64, String)> = None;
    for i in [idx.wrapping_sub(1), idx] {
        if let Some(entry) = history.get(i) {
            if (entry.0 - ms).abs() <= AGY_HISTORY_MATCH_MS
                && best.is_none_or(|b| (entry.0 - ms).abs() < (b.0 - ms).abs())
            {
                best = Some(entry);
            }
        }
    }
    best.map(|(_, w)| w.clone())
}

/// Keeps changed files that belong to the repo: relative paths and absolute paths inside it.
pub fn keep_repo_files(mut raw: Vec<RawTurn>, repo_root: &Path) -> Vec<RawTurn> {
    for t in &mut raw {
        t.edited
            .retain(|p| !Path::new(p).is_absolute() || path_inside(repo_root, p));
    }
    raw
}

// ---------- folders and the scan ----------

/// True when `candidate` is `root` or a folder inside it.
pub fn path_inside(root: &Path, candidate: &str) -> bool {
    let c = Path::new(candidate.trim_end_matches('/'));
    let root_variants = [
        root.to_path_buf(),
        fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf()),
    ];
    let cand_variants = [
        c.to_path_buf(),
        fs::canonicalize(c).unwrap_or_else(|_| c.to_path_buf()),
    ];
    root_variants
        .iter()
        .any(|r| cand_variants.iter().any(|cv| cv.starts_with(r)))
}

/// Where the scan looks and how long it may take.
pub struct ScanInput<'a> {
    pub repo_root: &'a Path,
    pub repo_slug: &'a str,
    pub home: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub now_ms: i64,
    /// Stop reading more files after this long.
    pub budget: Duration,
}

fn mtime_ms(meta: &fs::Metadata) -> i64 {
    meta.modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

fn recent_file(path: &Path, cutoff_ms: i64) -> bool {
    fs::metadata(path)
        .map(|m| m.is_file() && m.len() <= MAX_FILE_BYTES && mtime_ms(&m) >= cutoff_ms)
        .unwrap_or(false)
}

fn read_text(path: &Path) -> Option<String> {
    let bytes = fs::read(path).ok()?;
    Some(String::from_utf8_lossy(&bytes).into_owned())
}

fn read_head(path: &Path, limit: usize) -> Option<String> {
    let mut f = fs::File::open(path).ok()?;
    let mut buf = vec![0u8; limit];
    let n = f.read(&mut buf).ok()?;
    buf.truncate(n);
    Some(String::from_utf8_lossy(&buf).into_owned())
}

fn list_dir(path: &Path) -> Vec<PathBuf> {
    fs::read_dir(path)
        .map(|it| it.flatten().map(|e| e.path()).collect())
        .unwrap_or_default()
}

fn jsonl_files_under(dir: &Path, depth: usize, cutoff_ms: i64, out: &mut Vec<PathBuf>) {
    if depth == 0 {
        return;
    }
    for p in list_dir(dir) {
        if p.is_dir() {
            jsonl_files_under(&p, depth - 1, cutoff_ms, out);
        } else if p.extension().is_some_and(|e| e == "jsonl") && recent_file(&p, cutoff_ms) {
            out.push(p);
        }
    }
}

fn dedupe_dirs(dirs: Vec<PathBuf>) -> Vec<PathBuf> {
    let mut seen = HashSet::new();
    dirs.into_iter()
        .filter(|d| d.is_dir())
        .filter(|d| seen.insert(fs::canonicalize(d).unwrap_or_else(|_| d.clone())))
        .collect()
}

/// Claude Code `projects` folders: every `~/.claude*` account plus `$CLAUDE_CONFIG_DIR`.
pub fn claude_project_roots(home: &Path, env: &BTreeMap<String, String>) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    for p in list_dir(home) {
        let name = p
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        if name.starts_with(".claude") && p.is_dir() {
            roots.push(p.join("projects"));
        }
    }
    if let Some(dir) = env
        .get("CLAUDE_CONFIG_DIR")
        .filter(|s| !s.trim().is_empty())
    {
        roots.push(PathBuf::from(dir).join("projects"));
    }
    dedupe_dirs(roots)
}

/// Codex `sessions` folders: `~/.codex`, `$CODEX_HOME`, and PDD account homes.
pub fn codex_session_roots(home: &Path, env: &BTreeMap<String, String>) -> Vec<PathBuf> {
    let mut roots = vec![home.join(".codex").join("sessions")];
    if let Some(dir) = env.get("CODEX_HOME").filter(|s| !s.trim().is_empty()) {
        roots.push(PathBuf::from(dir).join("sessions"));
    }
    fn find_sessions(dir: &Path, depth: usize, out: &mut Vec<PathBuf>) {
        if depth == 0 {
            return;
        }
        for p in list_dir(dir) {
            if !p.is_dir() {
                continue;
            }
            if p.file_name().is_some_and(|n| n == "sessions") {
                out.push(p);
            } else {
                find_sessions(&p, depth - 1, out);
            }
        }
    }
    let state = home.join(".local").join("state").join("pdd");
    for p in list_dir(&state) {
        let name = p
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        if name.starts_with("codex-") && p.is_dir() {
            find_sessions(&p, 5, &mut roots);
        }
    }
    dedupe_dirs(roots)
}

/// AGY data folders: `~/.gemini/antigravity-cli` and each PDD AGY account home.
pub fn agy_roots(home: &Path) -> Vec<PathBuf> {
    let mut roots = vec![home.join(".gemini").join("antigravity-cli")];
    let runtime = home
        .join(".local")
        .join("state")
        .join("pdd")
        .join("agy-runtime");
    for p in list_dir(&runtime) {
        roots.push(p.join("home").join(".gemini").join("antigravity-cli"));
    }
    dedupe_dirs(roots)
}

/// Scans every known log folder for turns that ran inside `repo_root`.
pub fn scan_agent_turns(input: &ScanInput<'_>) -> Vec<AgentTurn> {
    let started = Instant::now();
    let over_budget = || started.elapsed() > input.budget;
    let cutoff = input.now_ms - RECENT_WINDOW_MS;
    let root = input.repo_root;
    let slug = input.repo_slug;
    let mut out: Vec<AgentTurn> = Vec::new();

    // Claude Code: the exact project folder, plus folders for sub-folders of the repo.
    let mut names = vec![claude_project_dir_name(root)];
    if let Ok(canon) = fs::canonicalize(root) {
        names.push(claude_project_dir_name(&canon));
    }
    names.sort();
    names.dedup();
    'claude: for projects in claude_project_roots(input.home, input.env) {
        for dir in list_dir(&projects) {
            let dname = dir
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_default();
            let exact = names.contains(&dname);
            let prefix = names.iter().any(|n| dname.starts_with(&format!("{n}-")));
            if !exact && !prefix {
                continue;
            }
            let mut files = Vec::new();
            jsonl_files_under(&dir, 1, cutoff, &mut files);
            for f in files {
                if over_budget() {
                    break 'claude;
                }
                let Some(text) = read_text(&f) else { continue };
                if !exact && !claude_session_cwd(&text).is_some_and(|c| path_inside(root, &c)) {
                    continue;
                }
                let sid = format!(
                    "claude:{}",
                    f.file_stem().unwrap_or_default().to_string_lossy()
                );
                let raw = keep_repo_files(parse_claude_session(&text), root);
                out.extend(finish_session(&sid, Agent::ClaudeCode, slug, raw));
            }
        }
    }

    // Codex: any session whose recorded working folder is inside the repo.
    'codex: for sessions in codex_session_roots(input.home, input.env) {
        let mut files = Vec::new();
        jsonl_files_under(&sessions, 5, cutoff, &mut files);
        for f in files {
            if over_budget() {
                break 'codex;
            }
            let Some(head) = read_head(&f, CODEX_HEAD_BYTES) else {
                continue;
            };
            if !codex_head_cwd(&head)
                .is_some_and(|c| path_inside(root, &c) || is_parent_of(&c, root))
            {
                continue;
            }
            let Some(text) = read_text(&f) else { continue };
            let sid = format!(
                "codex:{}",
                f.file_stem().unwrap_or_default().to_string_lossy()
            );
            let raw = keep_repo_files(parse_codex_session(&text, root), root);
            out.extend(finish_session(&sid, Agent::Codex, slug, raw));
        }
    }

    // AGY: transcripts whose prompts AGY recorded with a folder inside the repo.
    let roots = agy_roots(input.home);
    let mut history: Vec<(i64, String)> = Vec::new();
    for r in &roots {
        if let Some(text) = read_text(&r.join("history.jsonl")) {
            history.extend(parse_agy_history(&text));
        }
    }
    history.sort();
    if history.iter().any(|(_, w)| path_inside(root, w)) {
        let mut transcripts: Vec<(i64, PathBuf)> = Vec::new();
        let mut seen = HashSet::new();
        for r in &roots {
            for conv in list_dir(&r.join("brain")) {
                let t = conv
                    .join(".system_generated")
                    .join("logs")
                    .join("transcript.jsonl");
                let Ok(meta) = fs::metadata(&t) else { continue };
                if !meta.is_file() || meta.len() > MAX_FILE_BYTES || mtime_ms(&meta) < cutoff {
                    continue;
                }
                let canon = fs::canonicalize(&t).unwrap_or_else(|_| t.clone());
                if seen.insert(canon) {
                    transcripts.push((mtime_ms(&meta), t));
                }
            }
        }
        transcripts.sort_by_key(|t| std::cmp::Reverse(t.0));
        let lookup = |ms: i64| nearest_workspace(&history, ms);
        for (_, t) in transcripts {
            if over_budget() {
                break;
            }
            let Some(text) = read_text(&t) else { continue };
            let conv = t
                .parent()
                .and_then(Path::parent)
                .and_then(Path::parent)
                .and_then(Path::file_name)
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_default();
            let raw = keep_repo_files(parse_agy_transcript(&text, root, &lookup), root);
            out.extend(finish_session(
                &format!("agy:{conv}"),
                Agent::Agy,
                slug,
                raw,
            ));
        }
    }

    let mut by_key: HashMap<String, AgentTurn> = HashMap::new();
    for t in out {
        if t.ended_at_ms >= cutoff {
            by_key.insert(t.key(), t);
        }
    }
    let mut turns: Vec<AgentTurn> = by_key.into_values().collect();
    turns.sort_by_key(|t| std::cmp::Reverse(t.ended_at_ms));
    turns.truncate(MAX_TURNS);
    turns
}

fn is_parent_of(candidate: &str, root: &Path) -> bool {
    // A Codex session started in a parent folder may still work inside the repo later.
    root.starts_with(Path::new(candidate.trim_end_matches('/')))
}

/// Milliseconds since 1970 for "now".
pub fn now_ms() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as i64)
        .unwrap_or(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ts(sec: i64) -> String {
        iso_ms(1_797_000_000_000 + sec * 1000)
    }
    fn ms(sec: i64) -> i64 {
        1_797_000_000_000 + sec * 1000
    }

    fn claude_prompt(sec: i64, uuid: &str) -> String {
        json!({"type":"user","timestamp":ts(sec),"uuid":uuid,"message":{"role":"user","content":"do it"}}).to_string()
    }
    fn claude_tool_use(sec: i64, tool: &str, path: &str, id: &str) -> String {
        json!({"type":"assistant","timestamp":ts(sec),"message":{"id":id,"role":"assistant","content":[{"type":"tool_use","name":tool,"input":{"file_path":path}}],"usage":{"input_tokens":10,"cache_read_input_tokens":5,"output_tokens":3}}}).to_string()
    }
    fn claude_tool_result(sec: i64) -> String {
        json!({"type":"user","timestamp":ts(sec),"message":{"role":"user","content":[{"type":"tool_result","content":"ok"}]}}).to_string()
    }
    fn claude_text(sec: i64, id: &str) -> String {
        json!({"type":"assistant","timestamp":ts(sec),"message":{"id":id,"role":"assistant","content":[{"type":"text","text":"done"}],"usage":{"input_tokens":10,"output_tokens":3}}}).to_string()
    }

    #[test]
    fn claude_tool_results_do_not_split_a_turn() {
        let log = [
            claude_prompt(0, "p1"),
            claude_tool_use(2, "Edit", "/r/src/a.rs", "m1"),
            claude_tool_result(4),
            claude_tool_use(6, "Read", "/r/src/b.rs", "m2"),
            claude_tool_result(9),
            claude_text(12, "m3"),
            json!({"type":"custom-title","timestamp":ts(80)}).to_string(),
        ]
        .join("\n");
        let raw = parse_claude_session(&log);
        assert_eq!(raw.len(), 1);
        let turns = finish_session("claude:s", Agent::ClaudeCode, "o/r", raw);
        assert_eq!(turns.len(), 1);
        assert_eq!(turns[0].duration_seconds(), 12.0);
        assert_eq!(turns[0].phase, Phase::Code);
        assert_eq!(turns[0].input_tokens, 15 + 15 + 10);
    }

    #[test]
    fn claude_streamed_message_counts_tokens_once() {
        let log = [
            claude_prompt(0, "p1"),
            claude_tool_use(1, "Write", "prompts/a.prompt.md", "same"),
            claude_tool_use(2, "Write", "prompts/b.prompt.md", "same"),
        ]
        .join("\n");
        let raw = parse_claude_session(&log);
        assert_eq!(raw[0].input_tokens, 15);
        assert_eq!(raw[0].output_tokens, 3);
        assert_eq!(turn_phase(&raw[0].edited), Some(Phase::Prompt));
    }

    #[test]
    fn claude_meta_and_command_lines_are_not_prompts() {
        let log = [
            claude_prompt(0, "p1"),
            json!({"type":"user","timestamp":ts(5),"isMeta":true,"message":{"content":"caveat"}}).to_string(),
            json!({"type":"user","timestamp":ts(6),"message":{"content":"<command-name>/clear</command-name>"}}).to_string(),
            claude_tool_use(8, "Edit", "src/a.rs", "m1"),
            json!({"type":"user","timestamp":ts(20),"message":{"content":"<task-notification>done</task-notification>"}}).to_string(),
            claude_text(25, "m2"),
            json!({"type":"user","timestamp":ts(40),"message":{"content":"\n<pasted_content id=\"1\">x</pasted_content>\nfix this"}}).to_string(),
            claude_tool_use(45, "Edit", "src/b.rs", "m3"),
        ]
        .join("\n");
        let raw = parse_claude_session(&log);
        // The task notification continues the first turn; pasted text starts the second.
        assert_eq!(raw.len(), 2);
        assert_eq!(raw[0].step_ms.len(), 3);
        assert_eq!(raw[1].prompt_ms, ms(40));
    }

    #[test]
    fn silent_gap_over_five_minutes_counts_zero() {
        let raw = vec![RawTurn {
            turn_id: "t".into(),
            prompt_ms: ms(0),
            step_ms: vec![ms(10), ms(20), ms(20 + 301), ms(20 + 311)],
            edited: vec!["src/a.rs".into()],
            ..RawTurn::default()
        }];
        let turns = finish_session("s", Agent::ClaudeCode, "o/r", raw);
        assert_eq!(turns.len(), 2);
        assert_eq!(
            turns[0].duration_seconds() + turns[1].duration_seconds(),
            30.0
        );
        assert_eq!(turns[1].turn_id, "t#2");
        // A gap of exactly 5 minutes still counts.
        let raw = vec![RawTurn {
            turn_id: "t".into(),
            prompt_ms: ms(0),
            step_ms: vec![ms(300)],
            edited: vec!["src/a.rs".into()],
            ..RawTurn::default()
        }];
        let turns = finish_session("s", Agent::ClaudeCode, "o/r", raw);
        assert_eq!(turns[0].duration_seconds(), 300.0);
    }

    #[test]
    fn long_turn_is_kept_not_dropped() {
        let steps: Vec<i64> = (1..=150).map(|i| ms(i * 60)).collect();
        let raw = vec![RawTurn {
            turn_id: "t".into(),
            prompt_ms: ms(0),
            step_ms: steps,
            edited: vec!["src/a.rs".into()],
            ..RawTurn::default()
        }];
        let turns = finish_session("s", Agent::Codex, "o/r", raw);
        assert_eq!(turns.len(), 1);
        assert_eq!(turns[0].duration_seconds(), 9000.0);
    }

    #[test]
    fn phase_by_changed_files() {
        assert_eq!(classify_path("prompts/greet.prompt.md"), Phase::Prompt);
        assert_eq!(classify_path("/repo/user_stories/greet.md"), Phase::Prompt);
        assert_eq!(classify_path("tests/runtime/greet.json"), Phase::Prompt);
        assert_eq!(classify_path("docs/x.prompt.md"), Phase::Prompt);
        assert_eq!(classify_path("architecture.json"), Phase::Prompt);
        assert_eq!(classify_path("src/greet.py"), Phase::Code);
        assert_eq!(classify_path("README.md"), Phase::Code);
        assert_eq!(turn_phase(&[]), None);
        assert_eq!(
            turn_phase(&["prompts/a.prompt.md".into(), "src/a.rs".into()]),
            Some(Phase::Code)
        );
        assert_eq!(
            turn_phase(&[
                "prompts/a.prompt.md".into(),
                "user_stories/a.md".into(),
                "src/a.rs".into()
            ]),
            Some(Phase::Prompt)
        );
    }

    #[test]
    fn turns_without_changes_take_the_next_then_previous_phase() {
        let turn = |id: &str, start: i64, edited: &[&str]| RawTurn {
            turn_id: id.into(),
            prompt_ms: ms(start),
            step_ms: vec![ms(start + 5)],
            edited: edited.iter().map(|s| s.to_string()).collect(),
            ..RawTurn::default()
        };
        let raw = vec![
            turn("plan", 0, &[]),
            turn("prompt", 100, &["prompts/a.prompt.md"]),
            turn("chat", 200, &[]),
            turn("code", 300, &["src/a.rs"]),
            turn("after", 400, &[]),
        ];
        let turns = finish_session("s", Agent::ClaudeCode, "o/r", raw);
        let phases: Vec<(&str, Phase)> = turns
            .iter()
            .map(|t| (t.turn_id.as_str(), t.phase))
            .collect();
        assert_eq!(
            phases,
            vec![
                ("plan", Phase::Prompt),
                ("prompt", Phase::Prompt),
                ("chat", Phase::Code),
                ("code", Phase::Code),
                ("after", Phase::Code),
            ]
        );
        // A session that never changes a file is skipped.
        assert!(finish_session("s", Agent::ClaudeCode, "o/r", vec![turn("x", 0, &[])]).is_empty());
    }

    fn codex_line(sec: i64, kind: &str, payload: Value) -> String {
        json!({"timestamp": ts(sec), "type": kind, "payload": payload}).to_string()
    }

    #[test]
    fn codex_user_messages_start_turns_and_patches_set_phase() {
        let log = [
            codex_line(0, "session_meta", json!({"id":"abc","cwd":"/work/repo"})),
            codex_line(1, "response_item", json!({"type":"message","role":"user","content":[{"type":"input_text","text":"<environment_context>x</environment_context>"}]})),
            codex_line(2, "response_item", json!({"type":"message","role":"user","content":[{"type":"input_text","text":"add a line"}]})),
            codex_line(2, "event_msg", json!({"type":"task_started","turn_id":"t1"})),
            codex_line(3, "turn_context", json!({"cwd":"/work/repo"})),
            codex_line(5, "response_item", json!({"type":"custom_tool_call","name":"apply_patch","input":"*** Begin Patch\n*** Update File: prompts/greet.prompt.md\n@@\n+x\n*** End Patch"})),
            codex_line(7, "event_msg", json!({"type":"token_count","info":{"last_token_usage":{"input_tokens":100,"output_tokens":7}}})),
            codex_line(9, "event_msg", json!({"type":"task_complete"})),
            codex_line(60, "event_msg", json!({"type":"task_started","turn_id":"t2"})),
            codex_line(62, "response_item", json!({"type":"function_call","name":"shell","arguments":"{\"command\":[\"apply_patch\",\"*** Begin Patch\\n*** Update File: src/greet.py\\n@@\"]}"})),
            codex_line(66, "event_msg", json!({"type":"task_complete"})),
        ]
        .join("\n");
        let raw = parse_codex_session(&log, Path::new("/work/repo"));
        assert_eq!(raw.len(), 2);
        let turns = finish_session("codex:abc", Agent::Codex, "o/r", raw);
        assert_eq!(turns[0].phase, Phase::Prompt);
        assert_eq!(turns[0].duration_seconds(), 7.0);
        assert_eq!(turns[0].input_tokens, 100);
        assert_eq!(turns[1].phase, Phase::Code);
        assert_eq!(turns[1].duration_seconds(), 6.0);
        // Another folder: nothing.
        assert!(parse_codex_session(&log, Path::new("/work/other")).is_empty());
        assert!(parse_codex_session(&log, Path::new("/work/rep")).is_empty());
    }

    #[test]
    fn agy_turns_match_the_folder_from_history() {
        let log = [
            json!({"step_index":0,"source":"USER_EXPLICIT","type":"USER_INPUT","created_at":ts(0)}).to_string(),
            json!({"step_index":1,"source":"MODEL","type":"PLANNER_RESPONSE","created_at":ts(4),"input_tokens":50,"cache_read_tokens":10,"output_tokens":5,"tool_calls":[{"name":"write_to_file","args":{"TargetFile":"/work/repo/src/a.rs"}}]}).to_string(),
            json!({"step_index":2,"source":"MODEL","type":"GENERIC","created_at":ts(9)}).to_string(),
            json!({"step_index":3,"source":"USER_EXPLICIT","type":"USER_INPUT","created_at":ts(100)}).to_string(),
            json!({"step_index":4,"source":"MODEL","type":"GENERIC","created_at":ts(103)}).to_string(),
        ]
        .join("\n");
        let history = parse_agy_history(&format!(
            "{}\n{}",
            json!({"timestamp": ms(0) + 700, "workspace": "/work/repo"}),
            json!({"timestamp": ms(100) - 400, "workspace": "/elsewhere"})
        ));
        let lookup = |t: i64| nearest_workspace(&history, t);
        let raw = parse_agy_transcript(&log, Path::new("/work/repo"), &lookup);
        assert_eq!(raw.len(), 1);
        let turns = finish_session("agy:c", Agent::Agy, "o/r", raw);
        assert_eq!(turns[0].duration_seconds(), 9.0);
        assert_eq!(turns[0].phase, Phase::Code);
        assert_eq!(turns[0].input_tokens, 60);
    }

    #[test]
    fn claude_folder_name_replaces_every_symbol() {
        assert_eq!(
            claude_project_dir_name(Path::new("/Users/sam/work/pdd_cloud")),
            "-Users-sam-work-pdd-cloud"
        );
        assert_eq!(
            claude_project_dir_name(Path::new("/Users/sam/.config/my.repo")),
            "-Users-sam--config-my-repo"
        );
    }

    #[test]
    fn scan_reads_every_account_folder_for_the_repo() {
        let home = tempfile::tempdir().unwrap();
        let repo = home.path().join("work").join("pdd_cloud");
        fs::create_dir_all(&repo).unwrap();
        let name = claude_project_dir_name(&repo);
        let log = [
            claude_prompt(0, "p1"),
            claude_tool_use(3, "Edit", "src/a.rs", "m1"),
            claude_tool_result(5),
        ]
        .join("\n");
        for account in [".claude", ".claude-work2"] {
            let dir = home.path().join(account).join("projects").join(&name);
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join(format!("{account}.jsonl")), &log).unwrap();
        }
        // A sibling repo whose folder name starts the same must not be read.
        let other = home
            .path()
            .join(".claude")
            .join("projects")
            .join(format!("{name}-tools"));
        fs::create_dir_all(&other).unwrap();
        let other_log = format!(
            "{}\n{}",
            json!({"type":"user","timestamp":ts(0),"uuid":"x","cwd":"/elsewhere/pdd_cloud-tools","message":{"content":"hi"}}),
            claude_tool_use(3, "Edit", "src/a.rs", "m9")
        );
        fs::write(other.join("o.jsonl"), other_log).unwrap();
        let env = BTreeMap::new();
        let input = ScanInput {
            repo_root: &repo,
            repo_slug: "promptdriven/pdd_cloud",
            home: home.path(),
            env: &env,
            now_ms: ms(60),
            budget: Duration::from_secs(10),
        };
        let turns = scan_agent_turns(&input);
        assert_eq!(turns.len(), 2);
        assert!(turns
            .iter()
            .all(|t| t.repo_slug == "promptdriven/pdd_cloud"));
        let json = turns[0].to_json();
        assert_eq!(json["phase"], "code");
        assert_eq!(json["agent"], "claude-code");
        assert_eq!(json["duration_seconds"], 5.0);
    }

    #[test]
    fn shell_commands_that_write_files_are_seen() {
        let mut out = Vec::new();
        shell_written_paths(
            "python3 - <<'PY'\nfrom pathlib import Path\npath = Path('prompts/greet.prompt.md')\nwith path.open('ab') as f:\n    f.write(b'x')\nPY\ngit diff",
            &mut out,
        );
        assert!(
            out.contains(&"prompts/greet.prompt.md".to_string()),
            "{out:?}"
        );
        let mut out = Vec::new();
        shell_written_paths(
            "sed -i '' 's/Hello/Hi/' src/greet.py && echo ok > /tmp/x.log",
            &mut out,
        );
        assert!(out.contains(&"src/greet.py".to_string()), "{out:?}");
        assert!(out.contains(&"/tmp/x.log".to_string()));
        let mut out = Vec::new();
        shell_written_paths(
            "cat a.txt | tee -a notes/log.md; cp src/a.rs src/b.rs",
            &mut out,
        );
        assert!(
            out.contains(&"notes/log.md".to_string()) && out.contains(&"src/b.rs".to_string()),
            "{out:?}"
        );
        let mut out = Vec::new();
        shell_written_paths(
            "cat prompts/a.prompt.md\nrg -n Hello src/\ngit status 2>&1",
            &mut out,
        );
        assert!(out.is_empty(), "reading is not writing: {out:?}");
        // Files outside the repo do not decide the phase.
        let raw = keep_repo_files(
            vec![RawTurn {
                edited: vec!["/tmp/x.log".into(), "src/a.rs".into()],
                ..RawTurn::default()
            }],
            Path::new("/work/repo"),
        );
        assert_eq!(raw[0].edited, vec!["src/a.rs".to_string()]);
    }

    /// Opt-in accuracy report on this machine's real logs. Prints numbers only.
    /// Run: PDD_TIMING_LAB=<repo> cargo test -p pdd-runtime --lib agent_timing::tests::accuracy_report -- --ignored --nocapture
    #[test]
    #[ignore]
    fn accuracy_report() {
        let home = PathBuf::from(std::env::var("HOME").unwrap());
        let env: BTreeMap<String, String> = std::env::vars().collect();
        let now = now_ms();
        if let Ok(lab) = std::env::var("PDD_TIMING_LAB") {
            let lab = PathBuf::from(lab);
            let input = ScanInput {
                repo_root: &lab,
                repo_slug: "promptdriven/timing-lab",
                home: &home,
                env: &env,
                now_ms: now,
                budget: Duration::from_secs(60),
            };
            let mut turns = scan_agent_turns(&input);
            turns.sort_by_key(|t| (t.agent.as_str(), t.started_at_ms));
            for t in &turns {
                println!(
                    "LAB {} {} start={} secs={:.1}",
                    t.agent.as_str(),
                    t.phase.as_str(),
                    iso_ms(t.started_at_ms),
                    t.duration_seconds()
                );
            }
        }
        let cutoff = SystemTime::now() - Duration::from_secs(7 * 86400);
        let mut claude: Vec<(SystemTime, PathBuf)> = Vec::new();
        for proj in list_dir(&home.join(".claude").join("projects")) {
            for f in list_dir(&proj) {
                if f.extension().is_some_and(|e| e == "jsonl") {
                    if let Ok(m) = fs::metadata(&f).and_then(|m| m.modified()) {
                        if m > cutoff {
                            claude.push((m, f));
                        }
                    }
                }
            }
        }
        claude.sort();
        let start = claude.len().saturating_sub(120);
        let (mut n, mut active, mut kept, mut kept_prompt) = (0usize, 0i64, 0i64, 0i64);
        for (_, f) in &claude[start..] {
            let Some(text) = read_text(f) else { continue };
            let raw = parse_claude_session(&text);
            n += raw.len();
            for t in &raw {
                for (s, e) in active_segments(t) {
                    active += e - s;
                }
            }
            for t in finish_session("s", Agent::ClaudeCode, "o/r", raw) {
                kept += t.ended_at_ms - t.started_at_ms;
                if t.phase == Phase::Prompt {
                    kept_prompt += t.ended_at_ms - t.started_at_ms;
                }
            }
        }
        println!(
            "CLAUDE files={} turns={} active_h={:.2} kept_after_phase_h={:.2} prompt_h={:.2}",
            claude.len() - start,
            n,
            active as f64 / 3.6e6,
            kept as f64 / 3.6e6,
            kept_prompt as f64 / 3.6e6
        );
        let mut codex = Vec::new();
        jsonl_files_under(
            &home.join(".codex").join("sessions"),
            6,
            now - RECENT_WINDOW_MS,
            &mut codex,
        );
        let (mut cn, mut cactive, mut ckept, mut cprompt, mut cedit) =
            (0usize, 0i64, 0i64, 0i64, 0usize);
        for f in &codex {
            let Some(text) = read_text(f) else { continue };
            let raw = parse_codex_session(&text, Path::new("/"));
            cn += raw.len();
            cedit += raw.iter().filter(|t| !t.edited.is_empty()).count();
            for t in &raw {
                for (s, e) in active_segments(t) {
                    cactive += e - s;
                }
            }
            for t in finish_session("s", Agent::Codex, "o/r", raw) {
                ckept += t.ended_at_ms - t.started_at_ms;
                if t.phase == Phase::Prompt {
                    cprompt += t.ended_at_ms - t.started_at_ms;
                }
            }
        }
        println!("CODEX files={} turns={} turns_with_edits={} active_h={:.2} kept_after_phase_h={:.2} prompt_h={:.2}", codex.len(), cn, cedit, cactive as f64 / 3.6e6, ckept as f64 / 3.6e6, cprompt as f64 / 3.6e6);
    }
}
