// Prompt: prompts/cli/agent-timing.prompt.md

//! Reads local coding-agent session logs (Claude Code, Codex, Antigravity) for one repository
//! and turns them into active-time turns: numbers only, never text, code or file names.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::io::Read;
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use chrono::{DateTime, SecondsFormat, Utc};
use regex::Regex;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

/// A silent gap inside a turn that is longer than this counts as 0 seconds.
pub const MAX_SILENT_GAP_MS: i64 = 5 * 60 * 1000;
/// A turn whose phase is borrowed from an earlier turn is final only after the session has
/// been quiet this long, because a later turn may still change files.
pub const SESSION_QUIET_MS: i64 = 60 * 60 * 1000;
/// Only logs changed in the last 7 days are read.
pub const RECENT_WINDOW_MS: i64 = 7 * 24 * 60 * 60 * 1000;
/// At most this many turns are returned (newest first by end time).
pub const MAX_TURNS: usize = 500;
/// One log file larger than this is skipped.
pub const MAX_FILE_BYTES: u64 = 64 * 1024 * 1024;
/// A prompt in AGY history matches a transcript prompt within this many milliseconds.
const AGY_HISTORY_MATCH_MS: i64 = 5_000;
/// Bytes read from the top of a Codex file to find its first working folder.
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
    /// The log's own session id (kept local; only a hash is uploaded).
    pub session_id: String,
    /// The log's own turn id, plus `#2`, `#3` for later parts (kept local; only a hash is uploaded).
    pub turn_id: String,
    pub repo_slug: String,
    pub agent: Agent,
    pub phase: Phase,
    pub started_at_ms: i64,
    pub ended_at_ms: i64,
    pub input_tokens: u64,
    pub output_tokens: u64,
}

fn short_hash(parts: &[&str]) -> String {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p.as_bytes());
        h.update([0u8]);
    }
    hex::encode(h.finalize())[..24].to_string()
}

impl AgentTurn {
    pub fn duration_seconds(&self) -> f64 {
        ((self.ended_at_ms - self.started_at_ms).max(0) as f64) / 1000.0
    }

    /// The session id that leaves the machine: a hash, never the log's raw id.
    pub fn public_session_id(&self) -> String {
        format!("s-{}", short_hash(&[self.agent.as_str(), &self.session_id]))
    }

    /// The turn id that leaves the machine: a hash, never the log's raw id.
    pub fn public_turn_id(&self) -> String {
        format!(
            "t-{}",
            short_hash(&[self.agent.as_str(), &self.session_id, &self.turn_id])
        )
    }

    /// The key that marks this turn as sent.
    pub fn key(&self) -> String {
        format!("{}::{}", self.public_session_id(), self.public_turn_id())
    }

    /// The JSON shape `POST /v2/runtime/agent-turns` accepts.
    pub fn to_json(&self) -> Value {
        json!({
            "session_id": self.public_session_id(),
            "turn_id": self.public_turn_id(),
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
    /// The working folder the log records for this turn, when it records one.
    pub cwd: Option<String>,
    pub prompt_ms: i64,
    pub step_ms: Vec<i64>,
    /// Changed files as the log names them (relative to `cwd` or absolute).
    pub edited: Vec<String>,
    pub input_tokens: u64,
    pub output_tokens: u64,
}

pub fn iso_ms(ms: i64) -> String {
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

const PROMPT_DIRS: [&str; 4] = ["prompts/", "user_stories/", "stories/", "tests/runtime/"];
const PROMPT_FILE_NAMES: [&str; 2] = ["architecture.json", ".pddrc"];

/// A changed file (as a path inside the repository) is prompt work when it is a PDD prompt,
/// Story or runtime test file.
pub fn classify_path(repo_relative: &str) -> Phase {
    let lower = repo_relative.replace('\\', "/").to_ascii_lowercase();
    let name = lower.rsplit('/').next().unwrap_or(&lower);
    let in_prompt_dir = PROMPT_DIRS
        .iter()
        .any(|dir| lower.starts_with(dir) || lower.contains(&format!("/{dir}")));
    if in_prompt_dir || lower.ends_with(".prompt.md") || PROMPT_FILE_NAMES.contains(&name) {
        Phase::Prompt
    } else {
        Phase::Code
    }
}

/// The phase of a turn from the repository files it changed; `None` when it changed none.
/// More prompt files than code files means prompt; otherwise code (a tie is code, because
/// prompt edits made together with code are part of building the code).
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

/// Turns raw turns (whose `edited` paths are already inside the repository) into final turns.
///
/// - A silent gap over 5 minutes splits a turn; later parts get `#2`, `#3`.
/// - A turn that changed no file takes the phase of the next turn that did, else the previous.
/// - A session that never changed a file gives nothing.
/// - Not final yet, so left for a later run: a part that ended less than 5 minutes before
///   `now_ms` (it may still grow), and a borrowed-from-earlier phase while the session was
///   active in the last 60 minutes (a later turn may still change files).
pub fn finish_session(
    session_id: &str,
    agent: Agent,
    repo_slug: &str,
    mut raw: Vec<RawTurn>,
    now_ms: i64,
) -> Vec<AgentTurn> {
    raw.sort_by_key(|t| t.prompt_ms);
    let own: Vec<Option<Phase>> = raw.iter().map(|t| turn_phase(&t.edited)).collect();
    let session_last = raw
        .iter()
        .flat_map(|t| t.step_ms.iter().copied().chain([t.prompt_ms]))
        .max()
        .unwrap_or(i64::MIN);
    let session_quiet = session_last <= now_ms - SESSION_QUIET_MS;
    let open_after = now_ms - MAX_SILENT_GAP_MS;
    let mut out = Vec::new();
    for (i, turn) in raw.iter().enumerate() {
        let decided = own[i].or_else(|| own[i + 1..].iter().flatten().next().copied());
        let phase = match decided {
            Some(p) => p,
            None if session_quiet => match own[..i].iter().rev().flatten().next() {
                Some(p) => *p,
                None => continue,
            },
            None => continue,
        };
        for (n, (s, e)) in active_segments(turn).into_iter().enumerate() {
            if e > open_after {
                continue;
            }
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

// ---------- paths ----------

fn lexical_normalize(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in path.components() {
        match c {
            Component::ParentDir => {
                out.pop();
            }
            Component::CurDir => {}
            other => out.push(other.as_os_str()),
        }
    }
    out
}

/// The real location of `path`: symlinks resolved when it (or its folder) exists.
/// Symlinks are followed before `..` is applied: the longest part of the path that exists is
/// resolved by the system, and only the part that does not exist yet is joined as written.
fn real_location(path: &Path) -> PathBuf {
    let parts: Vec<Component> = path.components().collect();
    for i in (1..=parts.len()).rev() {
        let prefix: PathBuf = parts[..i].iter().collect();
        if let Ok(mut real) = fs::canonicalize(&prefix) {
            for c in &parts[i..] {
                match c {
                    Component::ParentDir => {
                        real.pop();
                    }
                    Component::CurDir => {}
                    other => real.push(other.as_os_str()),
                }
            }
            return real;
        }
    }
    lexical_normalize(path)
}

/// The repository root as given and with symlinks resolved.
pub struct RepoRoot {
    raw: PathBuf,
    real: PathBuf,
}

impl RepoRoot {
    pub fn new(root: &Path) -> Self {
        RepoRoot {
            raw: lexical_normalize(root),
            real: fs::canonicalize(root).unwrap_or_else(|_| lexical_normalize(root)),
        }
    }

    /// True when `folder` is the repository or a folder inside it, after resolving symlinks.
    pub fn contains_folder(&self, folder: &str) -> bool {
        let p = Path::new(folder.trim());
        if !p.is_absolute() {
            return false;
        }
        let real = real_location(p);
        real.starts_with(&self.real)
            || (real == lexical_normalize(p) && real.starts_with(&self.raw))
    }

    /// `path` (relative to `cwd`, or absolute) as a path inside the repository, or `None` when
    /// it resolves outside it or cannot be placed.
    pub fn relative_file(&self, cwd: Option<&str>, path: &str) -> Option<String> {
        let p = Path::new(path.trim());
        let abs = if p.is_absolute() {
            p.to_path_buf()
        } else {
            Path::new(cwd?).join(p)
        };
        let real = real_location(&abs);
        let rel = real.strip_prefix(&self.real).ok().or_else(|| {
            // Only trust the unresolved root when nothing on the way was a symlink.
            (real == lexical_normalize(&abs)).then(|| real.strip_prefix(&self.raw).ok())?
        })?;
        let s = rel.to_string_lossy().replace('\\', "/");
        (!s.is_empty()).then_some(s)
    }

    /// True when the repository is inside `folder` (a session started in a parent folder).
    pub fn is_inside_folder(&self, folder: &str) -> bool {
        let p = Path::new(folder.trim());
        p.is_absolute() && (self.real.starts_with(real_location(p)) || self.raw.starts_with(p))
    }
}

/// True when `candidate` is `root` or a folder inside it (symlinks resolved).
pub fn path_inside(root: &Path, candidate: &str) -> bool {
    RepoRoot::new(root).contains_folder(candidate)
}

/// Keeps only turns whose recorded working folder is inside the repository, and only the
/// changed files that resolve inside it, as repository-relative paths.
pub fn turns_in_repo(raw: Vec<RawTurn>, root: &RepoRoot) -> Vec<RawTurn> {
    raw.into_iter()
        .filter(|t| t.cwd.as_deref().is_some_and(|c| root.contains_folder(c)))
        .map(|mut t| {
            let cwd = t.cwd.clone();
            t.edited = t
                .edited
                .iter()
                .filter_map(|p| root.relative_file(cwd.as_deref(), p))
                .collect();
            t
        })
        .collect()
}

// ---------- shell commands that write files ----------

fn re(cell: &'static OnceLock<Regex>, pattern: &str) -> &'static Regex {
    cell.get_or_init(|| Regex::new(pattern).expect("valid regex"))
}

fn looks_like_file(t: &str) -> bool {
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

fn patch_paths(text: &str, out: &mut Vec<String>) {
    static PATCH: OnceLock<Regex> = OnceLock::new();
    for cap in re(&PATCH, r"\*\*\* (?:Update|Add|Delete) File: ([^\n\r\\]+)").captures_iter(text) {
        let p = cap[1].trim();
        if !p.is_empty() {
            out.push(p.to_string());
        }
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

/// Tool inputs often hold a JSON string inside a string; turn `\n` and `\"` back into text.
fn unescape_json_text(text: &str) -> String {
    text.replace("\\n", "\n")
        .replace("\\\"", "\"")
        .replace("\\'", "'")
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

enum ClaudeUserKind {
    Prompt,
    Step,
    Ignore,
}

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

/// Reads one Claude Code session log. Tool results are saved as "user" lines; they are agent
/// steps, not prompts. Each turn keeps the working folder its prompt line records.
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
        if rec.get("isMeta").and_then(Value::as_bool) == Some(true) {
            continue;
        }
        let kind = rec.get("type").and_then(Value::as_str).unwrap_or("");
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
                            cwd: rec.get("cwd").and_then(Value::as_str).map(str::to_string),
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
/// is not a letter or a digit replaced by `-` (so `pdd_cloud` becomes `pdd-cloud`). Different
/// folders can share a name (`app_core`, `app-core`), so the folder name only narrows the search.
pub fn claude_project_dir_name(path: &Path) -> String {
    path.to_string_lossy()
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '-' })
        .collect()
}

// ---------- Codex ----------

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

/// Reads one Codex session log. Each turn keeps its own working folder: the folder the
/// session recorded last before or during that turn.
pub fn parse_codex_session(content: &str) -> Vec<RawTurn> {
    let mut cwd: Option<String> = None;
    let mut current: Option<RawTurn> = None;
    let mut done: Vec<RawTurn> = Vec::new();
    let mut counter = 0usize;
    let start_turn =
        |ts: i64, cwd: &Option<String>, counter: &mut usize, id: Option<&str>| -> RawTurn {
            *counter += 1;
            RawTurn {
                turn_id: id
                    .map(str::to_string)
                    .unwrap_or_else(|| format!("turn-{counter}")),
                cwd: cwd.clone(),
                prompt_ms: ts,
                ..RawTurn::default()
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
                    if let Some(t) = current.as_mut() {
                        t.cwd = cwd.clone();
                    }
                }
            }
            ("event_msg", "task_started") => {
                let id = payload.get("turn_id").and_then(Value::as_str);
                match current.as_mut() {
                    // The user message that opened this turn came first: keep its time.
                    Some(t) if t.step_ms.is_empty() => {
                        if let Some(id) = id {
                            t.turn_id = id.to_string();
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
                    t.step_ms.push(ts);
                    done.push(t);
                }
            }
            ("event_msg", "user_message") => {
                if current.is_none() {
                    current = Some(start_turn(ts, &cwd, &mut counter, None));
                } else if let Some(t) = current.as_mut() {
                    t.step_ms.push(ts);
                }
            }
            ("response_item", _) if current.is_none() && codex_user_text(payload) => {
                current = Some(start_turn(ts, &cwd, &mut counter, None));
            }
            _ => {
                let Some(t) = current.as_mut() else { continue };
                t.step_ms.push(ts);
                if kind == "response_item" {
                    for key in ["input", "arguments"] {
                        if let Some(text) = payload.get(key).and_then(Value::as_str) {
                            shell_written_paths(&unescape_json_text(text), &mut t.edited);
                        }
                    }
                }
                if kind == "event_msg" && ptype == "item_completed" {
                    let item = payload.get("item").unwrap_or(&Value::Null);
                    match item.get("type").and_then(Value::as_str) {
                        Some("FileChange") => {
                            if let Some(changes) = item.get("changes").and_then(Value::as_object) {
                                t.edited.extend(changes.keys().cloned());
                            }
                        }
                        Some("CommandExecution") => {
                            if let Some(cmd) = item.get("command").and_then(Value::as_str) {
                                shell_written_paths(cmd, &mut t.edited);
                            }
                        }
                        _ => {}
                    }
                }
                if kind == "event_msg" && ptype == "token_count" {
                    let last = payload.get("info").and_then(|i| i.get("last_token_usage"));
                    if let Some(u) = last {
                        t.input_tokens +=
                            u.get("input_tokens").and_then(Value::as_u64).unwrap_or(0);
                        t.output_tokens +=
                            u.get("output_tokens").and_then(Value::as_u64).unwrap_or(0);
                    }
                }
            }
        }
    }
    if let Some(t) = current {
        done.push(t);
    }
    done
}

/// The working folders recorded in the first lines of a Codex log (`session_meta` and
/// `turn_context`), as plain text (JSON escapes such as Windows `\\` undone).
pub fn codex_head_cwds(head: &str) -> Vec<String> {
    let mut out = Vec::new();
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
                out.push(c.to_string());
            }
        }
    }
    out
}

/// A Codex log is worth reading in full only when a folder in its first lines is the
/// repository, a folder inside it, or a folder that holds it.
pub fn codex_candidate(head: &str, root: &RepoRoot) -> bool {
    codex_head_cwds(head)
        .iter()
        .any(|c| root.contains_folder(c) || root.is_inside_folder(c))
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
/// sent at that time, or `None` when that is unknown or not certain.
pub fn parse_agy_transcript(
    content: &str,
    workspace_at: &dyn Fn(i64) -> Option<String>,
) -> Vec<RawTurn> {
    let mut turns: Vec<RawTurn> = Vec::new();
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
            turns.push(RawTurn {
                turn_id: id,
                cwd: workspace_at(ts),
                prompt_ms: ts,
                ..RawTurn::default()
            });
            continue;
        }
        let Some(t) = turns.last_mut() else { continue };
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

/// The folder AGY recorded for a prompt sent at `ms`: every history entry within 5 seconds
/// must name the same folder, otherwise the answer is `None`.
pub fn workspace_for(history: &[(i64, String)], ms: i64) -> Option<String> {
    let lo = history.partition_point(|(t, _)| *t < ms - AGY_HISTORY_MATCH_MS);
    let near: Vec<&String> = history[lo..]
        .iter()
        .take_while(|(t, _)| *t <= ms + AGY_HISTORY_MATCH_MS)
        .map(|(_, w)| w)
        .collect();
    let first = near.first()?;
    near.iter().all(|w| w == first).then(|| (*first).clone())
}

// ---------- folders and the scan ----------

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

/// A log file worth reading: recent enough and not larger than the size limit.
fn recent_file(path: &Path, cutoff_ms: i64) -> Option<i64> {
    let m = fs::metadata(path).ok()?;
    (m.is_file() && m.len() <= MAX_FILE_BYTES && mtime_ms(&m) >= cutoff_ms).then(|| mtime_ms(&m))
}

fn read_text(path: &Path) -> Option<String> {
    let f = fs::File::open(path).ok()?;
    let mut bytes = Vec::new();
    f.take(MAX_FILE_BYTES).read_to_end(&mut bytes).ok()?;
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

/// Recent `.jsonl` files under `dir`, newest first.
fn jsonl_files_under(dir: &Path, depth: usize, cutoff_ms: i64, out: &mut Vec<(i64, PathBuf)>) {
    if depth == 0 {
        return;
    }
    for p in list_dir(dir) {
        if p.is_dir() {
            jsonl_files_under(&p, depth - 1, cutoff_ms, out);
        } else if p.extension().is_some_and(|e| e == "jsonl") {
            if let Some(m) = recent_file(&p, cutoff_ms) {
                out.push((m, p));
            }
        }
    }
}

fn newest_first(mut files: Vec<(i64, PathBuf)>) -> Vec<PathBuf> {
    files.sort_by_key(|(m, _)| std::cmp::Reverse(*m));
    files.into_iter().map(|(_, p)| p).collect()
}

fn dedupe_dirs(dirs: Vec<PathBuf>) -> Vec<PathBuf> {
    let mut seen = HashSet::new();
    dirs.into_iter()
        .filter(|d| d.is_dir())
        .filter(|d| seen.insert(fs::canonicalize(d).unwrap_or_else(|_| d.clone())))
        .collect()
}

fn file_name_string(p: &Path) -> String {
    p.file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default()
}

/// Claude Code `projects` folders: every `~/.claude*` account plus `$CLAUDE_CONFIG_DIR`.
pub fn claude_project_roots(home: &Path, env: &BTreeMap<String, String>) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    for p in list_dir(home) {
        if file_name_string(&p).starts_with(".claude") && p.is_dir() {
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
        if file_name_string(&p).starts_with("codex-") && p.is_dir() {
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

/// Scans every known log folder for turns that ran inside `repo_root`, newest logs first.
pub fn scan_agent_turns(input: &ScanInput<'_>) -> Vec<AgentTurn> {
    let started = Instant::now();
    let over_budget = || started.elapsed() > input.budget;
    let cutoff = input.now_ms - RECENT_WINDOW_MS;
    let root = RepoRoot::new(input.repo_root);
    let slug = input.repo_slug;
    let now = input.now_ms;
    let mut out: Vec<AgentTurn> = Vec::new();

    // Claude Code: folders whose name matches the repository or one of its sub-folders. The
    // name only narrows the search; each turn's recorded working folder decides.
    let names: HashSet<String> = [root.raw.as_path(), root.real.as_path()]
        .iter()
        .map(|p| claude_project_dir_name(p))
        .collect();
    let mut claude_files = Vec::new();
    for projects in claude_project_roots(input.home, input.env) {
        for dir in list_dir(&projects) {
            let dname = file_name_string(&dir);
            if names
                .iter()
                .any(|n| dname == *n || dname.starts_with(&format!("{n}-")))
            {
                jsonl_files_under(&dir, 1, cutoff, &mut claude_files);
            }
        }
    }
    for f in newest_first(claude_files) {
        if over_budget() {
            break;
        }
        let Some(text) = read_text(&f) else { continue };
        let raw = turns_in_repo(parse_claude_session(&text), &root);
        let sid = format!("claude:{}", file_name_string(&f));
        out.extend(finish_session(&sid, Agent::ClaudeCode, slug, raw, now));
    }

    // Codex: sessions that ran inside the repository at the start or in any later turn.
    let mut codex_files = Vec::new();
    for sessions in codex_session_roots(input.home, input.env) {
        jsonl_files_under(&sessions, 5, cutoff, &mut codex_files);
    }
    for f in newest_first(codex_files) {
        if over_budget() {
            break;
        }
        // Decide from the first lines only, so unrelated big logs do not use the budget.
        if !read_head(&f, CODEX_HEAD_BYTES).is_some_and(|h| codex_candidate(&h, &root)) {
            continue;
        }
        let Some(text) = read_text(&f) else { continue };
        let raw = turns_in_repo(parse_codex_session(&text), &root);
        let sid = format!("codex:{}", file_name_string(&f));
        out.extend(finish_session(&sid, Agent::Codex, slug, raw, now));
    }

    // AGY: transcripts whose prompts AGY recorded, without doubt, in a folder inside the repo.
    let roots = agy_roots(input.home);
    let mut history: Vec<(i64, String)> = Vec::new();
    for r in &roots {
        let h = r.join("history.jsonl");
        if recent_file(&h, 0).is_some() {
            if let Some(text) = read_text(&h) {
                history.extend(parse_agy_history(&text));
            }
        }
    }
    history.sort();
    if history.iter().any(|(_, w)| root.contains_folder(w)) {
        let mut transcripts: Vec<(i64, PathBuf)> = Vec::new();
        let mut seen = HashSet::new();
        for r in &roots {
            for conv in list_dir(&r.join("brain")) {
                let t = conv
                    .join(".system_generated")
                    .join("logs")
                    .join("transcript.jsonl");
                let Some(m) = recent_file(&t, cutoff) else {
                    continue;
                };
                if seen.insert(fs::canonicalize(&t).unwrap_or_else(|_| t.clone())) {
                    transcripts.push((m, t));
                }
            }
        }
        let lookup = |ms: i64| workspace_for(&history, ms);
        for t in newest_first(transcripts) {
            if over_budget() {
                break;
            }
            let Some(text) = read_text(&t) else { continue };
            let conv = t
                .parent()
                .and_then(Path::parent)
                .and_then(Path::parent)
                .map(file_name_string)
                .unwrap_or_default();
            let raw = turns_in_repo(parse_agy_transcript(&text, &lookup), &root);
            out.extend(finish_session(
                &format!("agy:{conv}"),
                Agent::Agy,
                slug,
                raw,
                now,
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

    const LATER: i64 = 10 * 24 * 60 * 60; // seconds: long after every fixture

    fn ts(sec: i64) -> String {
        iso_ms(1_797_000_000_000 + sec * 1000)
    }
    fn ms(sec: i64) -> i64 {
        1_797_000_000_000 + sec * 1000
    }

    fn claude_prompt(sec: i64, uuid: &str, cwd: &str) -> String {
        json!({"type":"user","timestamp":ts(sec),"uuid":uuid,"cwd":cwd,"message":{"role":"user","content":"do it"}}).to_string()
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
    fn raw(id: &str, start: i64, steps: &[i64], edited: &[&str]) -> RawTurn {
        RawTurn {
            turn_id: id.into(),
            cwd: Some("/work/repo".into()),
            prompt_ms: ms(start),
            step_ms: steps.iter().map(|s| ms(*s)).collect(),
            edited: edited.iter().map(|s| s.to_string()).collect(),
            ..RawTurn::default()
        }
    }

    #[test]
    fn claude_tool_results_do_not_split_a_turn() {
        let log = [
            claude_prompt(0, "p1", "/work/repo"),
            claude_tool_use(2, "Edit", "/work/repo/src/a.rs", "m1"),
            claude_tool_result(4),
            claude_tool_use(6, "Read", "/work/repo/src/b.rs", "m2"),
            claude_tool_result(9),
            claude_text(12, "m3"),
            json!({"type":"custom-title","timestamp":ts(80)}).to_string(),
        ]
        .join("\n");
        let parsed = parse_claude_session(&log);
        assert_eq!(parsed.len(), 1);
        let kept = turns_in_repo(parsed, &RepoRoot::new(Path::new("/work/repo")));
        let turns = finish_session("claude:s", Agent::ClaudeCode, "o/r", kept, ms(LATER));
        assert_eq!(turns.len(), 1);
        assert_eq!(turns[0].duration_seconds(), 12.0);
        assert_eq!(turns[0].phase, Phase::Code);
        assert_eq!(turns[0].input_tokens, 15 + 15 + 10);
    }

    #[test]
    fn claude_streamed_message_counts_tokens_once() {
        let log = [
            claude_prompt(0, "p1", "/work/repo"),
            claude_tool_use(1, "Write", "prompts/a.prompt.md", "same"),
            claude_tool_use(2, "Write", "prompts/b.prompt.md", "same"),
        ]
        .join("\n");
        let parsed = parse_claude_session(&log);
        assert_eq!(parsed[0].input_tokens, 15);
        assert_eq!(parsed[0].output_tokens, 3);
        assert_eq!(turn_phase(&parsed[0].edited), Some(Phase::Prompt));
    }

    #[test]
    fn claude_meta_command_notification_and_pasted_text() {
        let log = [
            claude_prompt(0, "p1", "/work/repo"),
            json!({"type":"user","timestamp":ts(5),"isMeta":true,"message":{"content":"caveat"}}).to_string(),
            json!({"type":"user","timestamp":ts(6),"message":{"content":"<command-name>/clear</command-name>"}}).to_string(),
            claude_tool_use(8, "Edit", "src/a.rs", "m1"),
            json!({"type":"user","timestamp":ts(20),"message":{"content":"<task-notification>done</task-notification>"}}).to_string(),
            claude_text(25, "m2"),
            json!({"type":"user","timestamp":ts(40),"cwd":"/work/repo","message":{"content":"\n<pasted_content id=\"1\">x</pasted_content>\nfix this"}}).to_string(),
            claude_tool_use(45, "Edit", "src/b.rs", "m3"),
        ]
        .join("\n");
        let parsed = parse_claude_session(&log);
        // The task notification continues the first turn; pasted text starts the second.
        assert_eq!(parsed.len(), 2);
        assert_eq!(parsed[0].step_ms.len(), 3);
        assert_eq!(parsed[1].prompt_ms, ms(40));
    }

    #[test]
    fn claude_folder_name_is_shared_so_the_recorded_folder_decides() {
        // `app_core` and `app-core` share the Claude folder name `-x-app-core`.
        assert_eq!(
            claude_project_dir_name(Path::new("/x/app_core")),
            claude_project_dir_name(Path::new("/x/app-core"))
        );
        let log = [
            claude_prompt(0, "p1", "/x/app-core"),
            claude_tool_use(3, "Edit", "/x/app-core/src/a.rs", "m1"),
            claude_prompt(10, "p2", "/x/app_core"),
            claude_tool_use(13, "Edit", "/x/app_core/src/a.rs", "m2"),
        ]
        .join("\n");
        let kept = turns_in_repo(
            parse_claude_session(&log),
            &RepoRoot::new(Path::new("/x/app_core")),
        );
        assert_eq!(kept.len(), 1);
        assert_eq!(kept[0].turn_id, "p2");
        // A turn whose log records no folder is skipped.
        let no_cwd = format!(
            "{}\n{}",
            json!({"type":"user","timestamp":ts(0),"uuid":"p","message":{"content":"hi"}}),
            claude_tool_use(3, "Edit", "/x/app_core/src/a.rs", "m")
        );
        assert!(turns_in_repo(
            parse_claude_session(&no_cwd),
            &RepoRoot::new(Path::new("/x/app_core"))
        )
        .is_empty());
    }

    #[test]
    fn silent_gap_over_five_minutes_counts_zero() {
        let turns = finish_session(
            "s",
            Agent::ClaudeCode,
            "o/r",
            vec![raw("t", 0, &[10, 20, 321, 331], &["src/a.rs"])],
            ms(LATER),
        );
        assert_eq!(turns.len(), 2);
        assert_eq!(
            turns[0].duration_seconds() + turns[1].duration_seconds(),
            30.0
        );
        assert_eq!(turns[1].turn_id, "t#2");
        // A gap of exactly 5 minutes still counts.
        let turns = finish_session(
            "s",
            Agent::ClaudeCode,
            "o/r",
            vec![raw("t", 0, &[300], &["src/a.rs"])],
            ms(LATER),
        );
        assert_eq!(turns[0].duration_seconds(), 300.0);
    }

    #[test]
    fn long_turn_is_kept_not_dropped() {
        let steps: Vec<i64> = (1..=150).map(|i| i * 60).collect();
        let turns = finish_session(
            "s",
            Agent::Codex,
            "o/r",
            vec![raw("t", 0, &steps, &["src/a.rs"])],
            ms(LATER),
        );
        assert_eq!(turns.len(), 1);
        assert_eq!(turns[0].duration_seconds(), 9000.0);
    }

    #[test]
    fn phase_by_changed_files() {
        assert_eq!(classify_path("prompts/greet.prompt.md"), Phase::Prompt);
        assert_eq!(classify_path("user_stories/greet.md"), Phase::Prompt);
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
        let session = vec![
            raw("plan", 0, &[5], &[]),
            raw("prompt", 100, &[105], &["prompts/a.prompt.md"]),
            raw("chat", 200, &[205], &[]),
            raw("code", 300, &[305], &["src/a.rs"]),
            raw("after", 400, &[405], &[]),
        ];
        let turns = finish_session("s", Agent::ClaudeCode, "o/r", session.clone(), ms(LATER));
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
        assert!(finish_session(
            "s",
            Agent::ClaudeCode,
            "o/r",
            vec![raw("x", 0, &[5], &[])],
            ms(LATER)
        )
        .is_empty());
    }

    #[test]
    fn open_turns_and_undecided_phases_wait_for_a_later_run() {
        let session = vec![
            raw("prompt", 0, &[5], &["prompts/a.prompt.md"]),
            raw("chat", 100, &[105], &[]),
            raw("open", 400, &[700], &["src/a.rs"]),
        ];
        // 2 minutes after the last step the last turn may still grow, so it waits. "chat"
        // takes its phase from that later turn, which is already decided, so it goes now.
        let now = ms(700 + 120);
        let ids: Vec<String> = finish_session("s", Agent::Codex, "o/r", session, now)
            .into_iter()
            .map(|t| t.turn_id)
            .collect();
        assert_eq!(ids, vec!["prompt", "chat"]);
        // A no-change turn with only an earlier phase waits until the session is quiet for 60 minutes.
        let session = vec![
            raw("prompt", 0, &[5], &["prompts/a.prompt.md"]),
            raw("chat", 100, &[105], &[]),
        ];
        let recent = finish_session("s", Agent::Codex, "o/r", session.clone(), ms(105 + 600));
        assert_eq!(recent.len(), 1);
        let quiet = finish_session("s", Agent::Codex, "o/r", session, ms(105 + 3601));
        assert_eq!(quiet.len(), 2);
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
            codex_line(62, "event_msg", json!({"type":"item_completed","item":{"type":"FileChange","changes":{"/work/repo/src/greet.py":{"type":"update"}}}})),
            codex_line(66, "event_msg", json!({"type":"task_complete"})),
        ]
        .join("\n");
        let parsed = parse_codex_session(&log);
        assert_eq!(parsed.len(), 2);
        let kept = turns_in_repo(parsed, &RepoRoot::new(Path::new("/work/repo")));
        let turns = finish_session("codex:abc", Agent::Codex, "o/r", kept, ms(LATER));
        assert_eq!(turns[0].phase, Phase::Prompt);
        assert_eq!(turns[0].duration_seconds(), 7.0);
        assert_eq!(turns[0].input_tokens, 100);
        assert_eq!(turns[1].phase, Phase::Code);
        assert_eq!(turns[1].duration_seconds(), 6.0);
        assert!(turns_in_repo(
            parse_codex_session(&log),
            &RepoRoot::new(Path::new("/work/rep"))
        )
        .is_empty());
    }

    #[test]
    fn codex_session_that_moves_into_the_repo_keeps_those_turns() {
        let log = [
            codex_line(0, "session_meta", json!({"id":"abc","cwd":"/elsewhere"})),
            codex_line(1, "event_msg", json!({"type":"task_started","turn_id":"out"})),
            codex_line(3, "event_msg", json!({"type":"item_completed","item":{"type":"FileChange","changes":{"/elsewhere/a.rs":{}}}})),
            codex_line(5, "event_msg", json!({"type":"task_complete"})),
            codex_line(10, "event_msg", json!({"type":"task_started","turn_id":"in"})),
            codex_line(10, "turn_context", json!({"cwd":"/work/repo/sub"})),
            codex_line(12, "event_msg", json!({"type":"item_completed","item":{"type":"CommandExecution","command":"sed -i 's/a/b/' x.py"}})),
            codex_line(15, "event_msg", json!({"type":"task_complete"})),
        ]
        .join("\n");
        let kept = turns_in_repo(
            parse_codex_session(&log),
            &RepoRoot::new(Path::new("/work/repo")),
        );
        assert_eq!(kept.len(), 1);
        assert_eq!(kept[0].turn_id, "in");
        // The relative file is placed against that turn's folder.
        assert_eq!(kept[0].edited, vec!["sub/x.py".to_string()]);
    }

    #[test]
    fn files_outside_the_repo_never_set_the_phase() {
        let dir = tempfile::tempdir().unwrap();
        let repo = dir.path().join("repo");
        let outside = dir.path().join("outside");
        fs::create_dir_all(repo.join("src")).unwrap();
        fs::create_dir_all(outside.join("prompts")).unwrap();
        fs::write(outside.join("prompts").join("a.prompt.md"), "x").unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink(outside.join("prompts"), repo.join("prompts")).unwrap();
        let root = RepoRoot::new(&repo);
        let cwd = repo.join("src").to_string_lossy().into_owned();
        assert_eq!(
            root.relative_file(Some(&cwd), "main.rs").as_deref(),
            Some("src/main.rs")
        );
        assert_eq!(root.relative_file(Some(&cwd), "../../outside/x.rs"), None);
        assert_eq!(root.relative_file(None, "src/main.rs"), None);
        #[cfg(unix)]
        assert_eq!(
            root.relative_file(Some(&repo.to_string_lossy()), "prompts/a.prompt.md"),
            None,
            "a symlink that leads outside the repo does not count"
        );
    }

    #[test]
    fn symlinks_are_followed_before_dot_dot() {
        let dir = tempfile::tempdir().unwrap();
        let repo = dir.path().join("repo");
        let outside = dir.path().join("outside");
        fs::create_dir_all(&repo).unwrap();
        fs::create_dir_all(outside.join("sub")).unwrap();
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(outside.join("sub"), repo.join("link")).unwrap();
            let root = RepoRoot::new(&repo);
            let cwd = repo.to_string_lossy().into_owned();
            // `link/..` is `outside`, not the repo, so this edit is outside the repo.
            assert_eq!(root.relative_file(Some(&cwd), "link/../x.rs"), None);
            assert_eq!(
                root.relative_file(Some(&cwd), "src/../x.rs").as_deref(),
                Some("x.rs")
            );
        }
    }

    #[test]
    fn codex_logs_are_chosen_from_their_first_lines() {
        let root = RepoRoot::new(Path::new("/work/repo"));
        let head = |cwd: &str| codex_line(0, "session_meta", json!({"id":"a","cwd":cwd}));
        assert!(codex_candidate(&head("/work/repo/sub"), &root));
        assert!(
            codex_candidate(&head("/work"), &root),
            "a parent folder may move into the repo"
        );
        assert!(!codex_candidate(&head("/elsewhere"), &root));
        assert!(!codex_candidate("not json", &root));
        // JSON-escaped Windows paths come back as plain text.
        let win = r#"{"timestamp":"2026-12-12T00:00:00Z","type":"session_meta","payload":{"cwd":"C:\\Users\\ana\\repo"}}"#;
        assert_eq!(codex_head_cwds(win), vec![r"C:\Users\ana\repo".to_string()]);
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
    }

    #[test]
    fn agy_turns_need_one_certain_folder_from_history() {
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
        let lookup = |t: i64| workspace_for(&history, t);
        let kept = turns_in_repo(
            parse_agy_transcript(&log, &lookup),
            &RepoRoot::new(Path::new("/work/repo")),
        );
        assert_eq!(kept.len(), 1);
        let turns = finish_session("agy:c", Agent::Agy, "o/r", kept, ms(LATER));
        assert_eq!(turns[0].duration_seconds(), 9.0);
        assert_eq!(turns[0].phase, Phase::Code);
        assert_eq!(turns[0].input_tokens, 60);
        // Two prompts in different folders within 5 seconds: no certain folder, no turn.
        let both = parse_agy_history(&format!(
            "{}\n{}",
            json!({"timestamp": ms(0) + 700, "workspace": "/work/repo"}),
            json!({"timestamp": ms(0) + 1500, "workspace": "/elsewhere"})
        ));
        assert_eq!(workspace_for(&both, ms(0)), None);
    }

    #[test]
    fn uploaded_ids_are_hashes_not_raw_ids() {
        let t = finish_session(
            "claude:4b2f-session.jsonl",
            Agent::ClaudeCode,
            "o/r",
            vec![raw("8c1e-uuid", 0, &[5], &["src/a.rs"])],
            ms(LATER),
        )
        .remove(0);
        let json = t.to_json();
        let sid = json["session_id"].as_str().unwrap();
        let tid = json["turn_id"].as_str().unwrap();
        assert!(sid.starts_with("s-") && sid.len() == 26 && !sid.contains("4b2f"));
        assert!(tid.starts_with("t-") && tid.len() == 26 && !tid.contains("8c1e"));
        assert_eq!(t.key(), format!("{sid}::{tid}"));
    }

    #[test]
    fn scan_reads_every_account_folder_for_the_repo() {
        // Real file times are "now", so the log times are an hour ago.
        let now = now_ms();
        let at = |sec: i64| iso_ms(now - 3_600_000 + sec * 1000);
        let prompt = |sec: i64, uuid: &str, cwd: &str| {
            json!({"type":"user","timestamp":at(sec),"uuid":uuid,"cwd":cwd,"message":{"role":"user","content":"do it"}}).to_string()
        };
        let edit = |sec: i64, id: &str| {
            json!({"type":"assistant","timestamp":at(sec),"message":{"id":id,"role":"assistant","content":[{"type":"tool_use","name":"Edit","input":{"file_path":"src/a.rs"}}]}}).to_string()
        };
        let result = |sec: i64| {
            json!({"type":"user","timestamp":at(sec),"message":{"role":"user","content":[{"type":"tool_result","content":"ok"}]}}).to_string()
        };
        let home = tempfile::tempdir().unwrap();
        let repo = home.path().join("work").join("pdd_cloud");
        fs::create_dir_all(&repo).unwrap();
        let real_repo = fs::canonicalize(&repo).unwrap();
        let repo_s = real_repo.to_string_lossy().into_owned();
        let name = claude_project_dir_name(&real_repo);
        let log = [prompt(0, "p1", &repo_s), edit(3, "m1"), result(5)].join("\n");
        for account in [".claude", ".claude-work2"] {
            let dir = home.path().join(account).join("projects").join(&name);
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join(format!("{account}.jsonl")), &log).unwrap();
        }
        // A sibling folder whose name starts the same is read, but its turns ran elsewhere.
        let other = home
            .path()
            .join(".claude")
            .join("projects")
            .join(format!("{name}-tools"));
        fs::create_dir_all(&other).unwrap();
        let other_log = [prompt(0, "x", &format!("{repo_s}-tools")), edit(3, "m9")].join("\n");
        fs::write(other.join("o.jsonl"), other_log).unwrap();
        let env = BTreeMap::new();
        let input = ScanInput {
            repo_root: &repo,
            repo_slug: "promptdriven/pdd_cloud",
            home: home.path(),
            env: &env,
            now_ms: now,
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

    /// Opt-in accuracy report on this machine's real logs. Prints numbers only.
    /// Run: PDD_TIMING_LAB=<repo> cargo test -p pdd-runtime --lib agent_timing::tests::accuracy_report -- --ignored --nocapture
    #[test]
    #[ignore]
    fn accuracy_report() {
        let home = PathBuf::from(std::env::var("HOME").unwrap());
        let env: BTreeMap<String, String> = std::env::vars().collect();
        // PDD_TIMING_NOW_MS lets the lab check look at the logs "later", when every turn is final.
        let now = std::env::var("PDD_TIMING_NOW_MS")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(now_ms);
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
        let cutoff = now - RECENT_WINDOW_MS;
        let mut claude = Vec::new();
        for proj in list_dir(&home.join(".claude").join("projects")) {
            jsonl_files_under(&proj, 1, cutoff, &mut claude);
        }
        claude.sort();
        let start = claude.len().saturating_sub(120);
        let (mut n, mut active, mut kept) = (0usize, 0i64, 0i64);
        for (_, f) in &claude[start..] {
            let Some(text) = read_text(f) else { continue };
            let parsed = parse_claude_session(&text);
            n += parsed.len();
            for t in &parsed {
                for (s, e) in active_segments(t) {
                    active += e - s;
                }
            }
            // All rules, per session and folder (as a scan of that folder would apply them).
            let mut by_cwd: BTreeMap<String, Vec<RawTurn>> = BTreeMap::new();
            for t in parsed {
                if let Some(cwd) = t.cwd.clone() {
                    by_cwd.entry(cwd).or_default().push(t);
                }
            }
            for (cwd, group) in by_cwd {
                let in_repo = turns_in_repo(group, &RepoRoot::new(Path::new(&cwd)));
                for a in finish_session("s", Agent::ClaudeCode, "o/r", in_repo, now) {
                    kept += a.ended_at_ms - a.started_at_ms;
                }
            }
        }
        println!(
            "CLAUDE files={} turns={} active_h={:.2} kept_after_rules_h={:.2}",
            claude.len() - start,
            n,
            active as f64 / 3.6e6,
            kept as f64 / 3.6e6
        );
        let mut codex = Vec::new();
        jsonl_files_under(&home.join(".codex").join("sessions"), 6, cutoff, &mut codex);
        let (mut cn, mut cactive, mut cedit) = (0usize, 0i64, 0usize);
        for (_, f) in &codex {
            let Some(text) = read_text(f) else { continue };
            let parsed = parse_codex_session(&text);
            cn += parsed.len();
            cedit += parsed.iter().filter(|t| !t.edited.is_empty()).count();
            for t in &parsed {
                for (s, e) in active_segments(t) {
                    cactive += e - s;
                }
            }
        }
        println!(
            "CODEX files={} turns={} turns_with_edits={} active_h={:.2}",
            codex.len(),
            cn,
            cedit,
            cactive as f64 / 3.6e6
        );
    }
}
