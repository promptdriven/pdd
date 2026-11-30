// Prompt: prompts/pdd-core/files.prompt.md

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::core::discovery::{
    detect_fence_open, extract_markdown_link_targets, extract_runtime_interface_blocks,
    is_fence_close, parse_prompt_metadata, prose_sha256, strip_runtime_interface_blocks,
    FenceState, OrphanInfo,
};
use crate::core::paths::resolve_relative_repo_path;
use crate::core::scenario_preflight::{sort_and_dedup_refusals, PreflightRefusal};

const PROMPT_PROSE_LINE_LIMIT: usize = 500;
const PROMPT_PROSE_ELEVATED_LIMIT: usize = 1_000;
const STORY_STEP_LIMIT: usize = 15;
const STORY_LINE_LIMIT: usize = 1_000;
const STORY_CLOSURE_PROMPT_LIMIT: usize = 6;
const STORY_CLOSURE_CONTRACT_BYTES_LIMIT: usize = 48 * 1024;
const TEST_SCHEMA: &str = "prompt-runtime.program-scenario.v1";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FoundStory {
    pub path: String,
    pub title: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FoundTest {
    pub path: String,
    pub files: Vec<String>,
    #[serde(rename = "storyPaths")]
    pub story_paths: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FoundTestsView {
    #[serde(rename = "discoveryVisible")]
    pub discovery_visible: Vec<String>,
    pub visible: Vec<String>,
    pub stories: Vec<FoundStory>,
    pub tests: Vec<FoundTest>,
    pub orphans: Vec<OrphanInfo>,
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReadPromptInterface {
    #[serde(default)]
    pub kind: Option<String>,
    #[serde(default)]
    pub calls: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReadPromptError {
    pub code: String,
    pub message: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReadPromptResult {
    pub text: Option<String>,
    pub blocks: Option<Vec<String>>,
    pub interface: Option<ReadPromptInterface>,
    pub error: Option<ReadPromptError>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TestPreflightPortResult {
    pub entry_paths: Vec<String>,
    pub refusals: Vec<PreflightRefusal>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProjectPromptEntry {
    pub path: String,
    pub has_interface: Option<bool>,
    pub native_only: bool,
    pub stories: Vec<String>,
    pub tests: Vec<String>,
    pub references: Vec<String>,
    pub refusals: Vec<PreflightRefusal>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProjectStoryEntry {
    pub path: String,
    pub title: Option<String>,
    pub tests: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProjectTestEntry {
    pub path: String,
    pub files: Vec<String>,
    pub stories: Vec<String>,
    pub prompts: Vec<String>,
    pub refusals: Vec<PreflightRefusal>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProjectFilesView {
    pub schema_version: String,
    pub prompts: Vec<ProjectPromptEntry>,
    pub stories: Vec<ProjectStoryEntry>,
    pub tests: Vec<ProjectTestEntry>,
    pub orphans: Vec<OrphanInfo>,
    pub refusals: Vec<PreflightRefusal>,
    pub warnings: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunProjectFilesResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

pub trait FilesPorts {
    fn resolve_root(&mut self, cwd: &str) -> Option<String>;
    fn find_tests(&mut self, root: &str) -> Result<Option<FoundTestsView>, String>;
    fn read_prompt(&mut self, path: &str) -> Option<ReadPromptResult>;
    fn prompt_markdown_targets(&mut self, path: &str) -> Vec<String>;
    fn prompt_refusal(&mut self, path: &str) -> Option<PreflightRefusal>;
    fn prompt_schema_refusals(&mut self, path: &str) -> Vec<PreflightRefusal>;
    fn preflight(&mut self, path: &str) -> Option<TestPreflightPortResult>;
    fn read_text(&mut self, _path: &str) -> Option<String> {
        None
    }
}

pub fn evaluate_prompt_interface_refusal(path: &str, raw_text: &str) -> Option<PreflightRefusal> {
    let blocks = extract_runtime_interface_blocks(raw_text);
    let has_frontmatter = raw_text.starts_with("---\n") || raw_text.starts_with("---\r\n");
    if has_frontmatter {
        if !blocks.is_empty() {
            return Some(PreflightRefusal::simple(
                path,
                "pdd-two-interfaces",
                "interface",
                format!("{path} has more than one Runtime interface declaration. Keep one."),
            ));
        }
        return None;
    }
    if blocks.is_empty() {
        return None;
    }
    if blocks.len() > 1 {
        return Some(PreflightRefusal::simple(
            path,
            "pdd-two-interfaces",
            "interface",
            format!("{path} has more than one Runtime interface declaration. Keep one."),
        ));
    }
    let val: Value = match serde_json::from_str(&blocks[0]) {
        Ok(v) => v,
        Err(_) => {
            return Some(PreflightRefusal::simple(
                path,
                "invalid-json",
                "interface",
                format!("The Runtime interface of {path} is not valid JSON."),
            ));
        }
    };
    let Some(obj) = val.as_object() else {
        return Some(PreflightRefusal::simple(
            path,
            "invalid-json",
            "interface",
            format!("The Runtime interface of {path} is not valid JSON."),
        ));
    };
    let status = obj.get("status").and_then(Value::as_str);
    if status != Some("approved") && status != Some("draft") {
        let shown = match obj.get("status") {
            None => "undefined".to_string(),
            Some(v) => serde_json::to_string(v).unwrap_or_else(|_| "undefined".to_string()),
        };
        return Some(PreflightRefusal {
            path: path.to_string(),
            code: "interface-unapproved".to_string(),
            section: "interface".to_string(),
            message: format!("{path} has status {shown}. Use \"draft\" or \"approved\"."),
            hint: None,
            step: None,
        });
    }
    let expected_sha = prose_sha256(raw_text);
    if obj.get("prose_sha256").and_then(Value::as_str) != Some(expected_sha.as_str()) {
        if status == Some("draft") {
            return Some(PreflightRefusal {
                path: path.to_string(),
                code: "interface-stale".to_string(),
                section: "interface".to_string(),
                message: format!("{path} has a prose_sha256 that is not current."),
                hint: Some(format!(
                    "pdd: {path} is a draft whose prose_sha256 is not current."
                )),
                step: None,
            });
        }
        return Some(PreflightRefusal {
            path: path.to_string(),
            code: "interface-stale".to_string(),
            section: "interface".to_string(),
            message: format!("{path} changed after its interface was approved."),
            hint: Some(
                "pdd: the text changed after approval: update the prompt and ask the person to approve it again."
                    .to_string(),
            ),
            step: None,
        });
    }
    None
}

pub fn evaluate_prompt_schema_refusals(path: &str, raw_text: &str) -> Vec<PreflightRefusal> {
    let blocks = extract_runtime_interface_blocks(raw_text);
    if blocks.len() != 1 {
        return Vec::new();
    }
    let Ok(Value::Object(obj)) = serde_json::from_str::<Value>(&blocks[0]) else {
        return Vec::new();
    };
    if obj.get("kind").and_then(Value::as_str) == Some("native-only") {
        return Vec::new();
    }
    let mut out = Vec::new();
    if !obj.get("limits").is_some_and(Value::is_object) {
        out.push(PreflightRefusal {
            path: path.to_string(),
            code: "invalid-interface".to_string(),
            section: "/limits".to_string(),
            message: format!("{path} /limits has no limits object."),
            hint: Some("Add \"limits\": {\"max_steps\": 1, \"max_model_calls\": 1}.".to_string()),
            step: None,
        });
    }
    out
}

fn strip_frontmatter_for_count(text: &str) -> &str {
    let body_start = if text.starts_with("---\n") {
        4
    } else if text.starts_with("---\r\n") {
        5
    } else {
        return text;
    };
    let mut pos = body_start;
    while pos <= text.len() {
        let nl = text[pos..].find('\n').map(|o| pos + o);
        let end = nl.unwrap_or(text.len());
        let line = text[pos..end].strip_suffix('\r').unwrap_or(&text[pos..end]);
        if line == "---" {
            return match nl {
                Some(n) => &text[n + 1..],
                None => "",
            };
        }
        let Some(n) = nl else {
            break;
        };
        pos = n + 1;
    }
    text
}

fn prompt_prose_warning_line(prompt_path: &str, prompt_text: &str) -> Option<String> {
    let no_fm = strip_frontmatter_for_count(prompt_text);
    let prose = strip_runtime_interface_blocks(no_fm);
    let trimmed = prose.trim_end();
    let prose_lines = if trimmed.is_empty() {
        0
    } else {
        trimmed.lines().count()
    };
    if prose_lines > PROMPT_PROSE_ELEVATED_LIMIT {
        return Some(format!(
            "Warning: oversized prompt (elevated): {prompt_path} has {prose_lines} prose lines (limit: {PROMPT_PROSE_LINE_LIMIT}; elevated above {PROMPT_PROSE_ELEVATED_LIMIT}). Split the module into focused contracts or mark native-only YAML frontmatter (kind: native-only) with deterministic code tests."
        ));
    }
    if prose_lines > PROMPT_PROSE_LINE_LIMIT {
        return Some(format!(
            "Warning: oversized prompt: {prompt_path} has {prose_lines} prose lines (limit: {PROMPT_PROSE_LINE_LIMIT}). Keep prompt prose focused on WHAT, WHY and failure boundaries; let shared $contract schemas own field inventories."
        ));
    }
    None
}

fn text_line_count(text: &str) -> usize {
    if text.is_empty() {
        return 0;
    }
    let trimmed = text
        .strip_suffix("\r\n")
        .or_else(|| text.strip_suffix('\n'))
        .unwrap_or(text);
    if trimmed.is_empty() {
        0
    } else {
        trimmed.split('\n').count()
    }
}

fn story_complexity_warning_line(
    test_path: &str,
    story_path: Option<&str>,
    doc: &Value,
    raw_text: &str,
) -> Option<String> {
    let obj = doc.as_object()?;
    if let Some(sv) = obj.get("schema_version") {
        if sv.as_str() != Some(TEST_SCHEMA) {
            return None;
        }
    }
    let steps = obj
        .get("steps")
        .and_then(Value::as_array)
        .map(Vec::len)
        .unwrap_or(0);
    let lines = text_line_count(raw_text);
    let mut reasons = Vec::new();
    if steps > STORY_STEP_LIMIT {
        reasons.push(format!(
            "{steps} scenario steps (limit: {STORY_STEP_LIMIT})"
        ));
    }
    if lines > STORY_LINE_LIMIT {
        reasons.push(format!("{lines} lines (limit: {STORY_LINE_LIMIT})"));
    }
    if reasons.is_empty() {
        return None;
    }
    let story_label = story_path
        .or_else(|| {
            obj.get("story_path")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
        })
        .unwrap_or(test_path);
    Some(format!(
        "Warning: oversized Story: {story_label} ({test_path}) has {}. Keep prompt scenarios focused on policy and authority boundaries and move multi-step state-machine or wire-protocol sequences to native tests (see the pdd skill references stories.md and verification.md, or run pdd help prompting).",
        reasons.join(" and ")
    ))
}

fn resolve_context_target(
    raw: &str,
    from_path: &str,
    visible: &BTreeSet<String>,
) -> Option<String> {
    let trimmed = raw
        .trim()
        .split('#')
        .next()
        .unwrap_or("")
        .trim_start_matches('<')
        .trim_end_matches('>');
    if trimmed.is_empty()
        || trimmed.starts_with('/')
        || trimmed.starts_with("//")
        || trimmed.contains('\\')
        || trimmed.contains("://")
        || trimmed.to_ascii_lowercase().starts_with("mailto:")
    {
        return None;
    }
    if let Some(rel) = resolve_relative_repo_path(from_path, trimmed) {
        if visible.contains(&rel) {
            return Some(rel);
        }
    }
    let root_rel = trimmed.trim_start_matches("./");
    if visible.contains(root_rel) {
        return Some(root_rel.to_string());
    }
    None
}

fn extract_contract_refs_for_closure(
    text: &str,
    from_path: &str,
    visible: &BTreeSet<String>,
) -> Vec<String> {
    let mut targets: BTreeSet<String> = BTreeSet::new();
    let mut try_add = |raw: &str, require_contract_dir: bool| {
        let Some(resolved) = resolve_context_target(raw, from_path, visible) else {
            return;
        };
        if resolved.ends_with(".prompt.md")
            || resolved.starts_with("user_stories/")
            || resolved.starts_with("tests/")
            || resolved.starts_with("test/")
        {
            return;
        }
        let lower = resolved.to_ascii_lowercase();
        if !lower.ends_with(".md") && !lower.ends_with(".json") {
            return;
        }
        if require_contract_dir
            && !(lower.starts_with("contracts/") || lower.contains("/contracts/"))
        {
            return;
        }
        targets.insert(resolved);
    };

    // 1. `"$contract": "..."` anywhere in text
    for c in extract_contract_refs_from_prompt(text) {
        try_add(&c, false);
    }

    // 2. Markdown links under ## Dependencies (any .md/.json) + bare backticked filenames under ## Dependencies
    //    + Markdown links anywhere in prose under contracts/
    let no_fm = strip_frontmatter_for_count(text);
    let prose = strip_runtime_interface_blocks(no_fm);
    let mut fence: Option<FenceState> = None;
    let mut in_deps = false;
    for line in prose.lines() {
        if let Some(open) = fence {
            if is_fence_close(line, open) {
                fence = None;
            }
            continue;
        }
        if let Some((f, _)) = detect_fence_open(line) {
            fence = Some(f);
            continue;
        }
        let trimmed = line.trim_start();
        if let Some(h2) = trimmed.strip_prefix("##") {
            if h2.starts_with([' ', '\t']) {
                in_deps = h2.trim().eq_ignore_ascii_case("dependencies");
                continue;
            }
        }
        if trimmed.starts_with("# ") {
            in_deps = false;
            continue;
        }
        for target in extract_markdown_link_targets(line) {
            if in_deps {
                try_add(&target, false);
            } else {
                try_add(&target, true);
            }
        }
        if in_deps {
            // Bare list-item backticked path shorthand: `- `contracts/foo.md`: ...`
            let mut rest = trimmed;
            if let Some(after_bullet) = rest
                .strip_prefix("- ")
                .or_else(|| rest.strip_prefix("* "))
                .or_else(|| rest.strip_prefix("+ "))
            {
                rest = after_bullet.trim_start();
            } else {
                let digits = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
                if digits > 0
                    && (rest[digits..].starts_with(". ") || rest[digits..].starts_with(") "))
                {
                    rest = rest[digits + 2..].trim_start();
                } else {
                    rest = "";
                }
            }
            if let Some(after_bt) = rest.strip_prefix('`') {
                if let Some(end_bt) = after_bt.find('`') {
                    let cand = &after_bt[..end_bt];
                    if !cand.is_empty() && !cand.contains(' ') {
                        try_add(cand, false);
                    }
                }
            }
        }
    }

    targets.into_iter().collect()
}

fn parse_pdd_boundary(story_text: &str) -> Option<Vec<String>> {
    let mut fence: Option<FenceState> = None;
    let mut in_boundary = false;
    let mut paths = Vec::new();
    for line in story_text.lines() {
        if let Some(open) = fence {
            if is_fence_close(line, open) {
                fence = None;
                if in_boundary {
                    return Some(paths);
                }
            } else if in_boundary {
                let t = line.trim();
                if !t.is_empty() && !t.starts_with('#') {
                    paths.push(t.to_string());
                }
            }
            continue;
        }
        if let Some((f, info)) = detect_fence_open(line) {
            fence = Some(f);
            in_boundary = info.eq_ignore_ascii_case("pdd-boundary");
        }
    }
    None
}

fn collect_mocked_ports_and_prompt_targets(
    doc_sim: Option<&Value>,
    step_overrides: Option<&Value>,
) -> (BTreeSet<String>, Vec<String>) {
    let mut mocked_ops = BTreeSet::new();
    let mut prompt_targets = Vec::new();
    let inspect_sim = |val: &Value, mocked: &mut BTreeSet<String>, targets: &mut Vec<String>| {
        if let Some(obj) = val.as_object() {
            for (k, v) in obj {
                if k.contains('.') {
                    mocked.insert(k.clone());
                }
                if let Some(vo) = v.as_object() {
                    if let Some(tp) = vo.get("prompt_path").and_then(Value::as_str) {
                        targets.push(tp.to_string());
                    }
                    if let Some(tp) = vo.get("target").and_then(Value::as_str) {
                        if tp.ends_with(".prompt.md") {
                            targets.push(tp.to_string());
                        }
                    }
                }
            }
        } else if let Some(arr) = val.as_array() {
            for item in arr {
                if let Some(io) = item.as_object() {
                    if let Some(op) = io.get("operation").and_then(Value::as_str) {
                        mocked.insert(op.to_string());
                    }
                }
            }
        }
    };
    if let Some(s) = doc_sim {
        inspect_sim(s, &mut mocked_ops, &mut prompt_targets);
    }
    if let Some(ov) = step_overrides {
        inspect_sim(ov, &mut mocked_ops, &mut prompt_targets);
    }
    (mocked_ops, prompt_targets)
}

fn extract_prompt_calls_for_closure(
    prompt_path: &str,
    prompt_text: &str,
    visible: &BTreeSet<String>,
) -> Vec<(String, Option<String>)> {
    let blocks = extract_runtime_interface_blocks(prompt_text);
    if !blocks.is_empty() {
        let mut calls = Vec::new();
        if let Ok(Value::Object(obj)) = serde_json::from_str::<Value>(&blocks[0]) {
            if let Some(arr) = obj.get("calls").and_then(Value::as_array) {
                for c in arr {
                    if let Some(co) = c.as_object() {
                        if let Some(target) = co.get("target").and_then(Value::as_str) {
                            let op = co
                                .get("operation")
                                .and_then(Value::as_str)
                                .map(str::to_string);
                            calls.push((target.to_string(), op));
                        }
                    }
                }
            }
        }
        return calls;
    }
    let meta = parse_prompt_metadata(prompt_path, prompt_text, visible);
    if meta.native_only {
        return Vec::new();
    }
    // Plain prose calls: check ## Calls first, else ## Dependencies
    let no_fm = strip_frontmatter_for_count(prompt_text);
    let prose = strip_runtime_interface_blocks(no_fm);
    let mut fence: Option<FenceState> = None;
    let mut in_calls = false;
    let mut saw_calls_heading = false;
    let mut calls_raw = String::new();
    let mut call_targets = Vec::new();
    for line in prose.lines() {
        if let Some(open) = fence {
            if is_fence_close(line, open) {
                fence = None;
            }
            continue;
        }
        if let Some((f, _)) = detect_fence_open(line) {
            fence = Some(f);
            continue;
        }
        let trimmed = line.trim_start();
        if let Some(h2) = trimmed.strip_prefix("##") {
            if h2.starts_with([' ', '\t']) {
                in_calls = h2.trim().eq_ignore_ascii_case("calls");
                if in_calls {
                    saw_calls_heading = true;
                }
                continue;
            }
        }
        if trimmed.starts_with("# ") {
            in_calls = false;
            continue;
        }
        if in_calls {
            calls_raw.push_str(line);
            calls_raw.push('\n');
            for target in extract_markdown_link_targets(line) {
                if let Some(res) = resolve_context_target(&target, prompt_path, visible) {
                    if res.ends_with(".prompt.md") {
                        call_targets.push((res, None));
                    }
                }
            }
        }
    }
    if saw_calls_heading {
        if !call_targets.is_empty() {
            return call_targets;
        }
        let stripped = calls_raw
            .trim()
            .trim_matches(|c: char| matches!(c, '-' | '*' | '+' | '.'))
            .trim()
            .to_ascii_lowercase();
        if stripped == "none" || stripped == "no calls" {
            return Vec::new();
        }
    }
    let mut dep_calls = Vec::new();
    for dep in meta.dependencies {
        if dep.exists && dep.is_prompt {
            if let Some(rp) = dep.resolved_path {
                dep_calls.push((rp, None));
            }
        }
    }
    dep_calls
}

fn story_closure_warning_line<P: FilesPorts>(
    test_path: &str,
    story_path: Option<&str>,
    doc: &Value,
    visible: &BTreeSet<String>,
    prompt_texts: &mut BTreeMap<String, String>,
    ports: &mut P,
) -> Option<String> {
    let obj = doc.as_object()?;
    if let Some(sv) = obj.get("schema_version") {
        if sv.as_str() != Some(TEST_SCHEMA) {
            return None;
        }
    }
    let steps = obj.get("steps").and_then(Value::as_array)?;
    if steps.is_empty() {
        return None;
    }
    let effective_story_path = story_path.or_else(|| {
        obj.get("story_path")
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
    });
    let boundary: Option<Vec<String>> = effective_story_path
        .and_then(|sp| ports.read_text(sp))
        .and_then(|st| parse_pdd_boundary(&st));

    let top_entry_path = obj
        .get("entry_path")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty());
    let mut story_prompts: BTreeSet<String> = BTreeSet::new();
    for step in steps {
        let Some(so) = step.as_object() else { continue };
        let Some(entry_path) = so
            .get("entry_path")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .or(top_entry_path)
        else {
            continue;
        };
        let (mocked_ops, sim_prompt_targets) = collect_mocked_ports_and_prompt_targets(
            obj.get("simulation"),
            so.get("simulation_overrides"),
        );
        let mut step_seen: BTreeSet<String> = BTreeSet::new();
        let mut pending: VecDeque<String> = VecDeque::new();
        pending.push_back(entry_path.to_string());
        if let Some(ref b) = boundary {
            for bp in b {
                pending.push_back(bp.clone());
            }
        } else {
            for st in sim_prompt_targets {
                pending.push_back(st);
            }
        }
        while let Some(current) = pending.pop_front() {
            if current.is_empty() || !step_seen.insert(current.clone()) {
                continue;
            }
            story_prompts.insert(current.clone());
            if let Some(ref b) = boundary {
                if !b.contains(&current) {
                    continue;
                }
            }
            let text_opt = if let Some(t) = prompt_texts.get(&current) {
                Some(t.clone())
            } else if let Some(t) = ports.read_text(&current) {
                prompt_texts.insert(current.clone(), t.clone());
                Some(t)
            } else {
                None
            };
            let Some(text) = text_opt else { continue };
            for (target, op) in extract_prompt_calls_for_closure(&current, &text, visible) {
                if boundary.is_none() && target != entry_path {
                    if let Some(ref op_name) = op {
                        if mocked_ops.contains(op_name) {
                            continue;
                        }
                    }
                }
                pending.push_back(target);
            }
        }
    }

    let mut seen_contracts: BTreeSet<String> = BTreeSet::new();
    let mut contract_queue: VecDeque<String> = VecDeque::new();
    for pp in &story_prompts {
        if let Some(text) = prompt_texts.get(pp) {
            for cref in extract_contract_refs_for_closure(text, pp, visible) {
                contract_queue.push_back(cref);
            }
        }
    }
    if let Ok(doc_str) = serde_json::to_string(doc) {
        for cref in extract_contract_refs_for_closure(&doc_str, test_path, visible) {
            contract_queue.push_back(cref);
        }
    }

    let mut contract_bytes = 0usize;
    while let Some(cp) = contract_queue.pop_front() {
        if !seen_contracts.insert(cp.clone()) {
            continue;
        }
        let Some(content) = ports.read_text(&cp) else {
            continue;
        };
        contract_bytes += content.len();
        if cp.ends_with(".md") {
            for nested in extract_contract_refs_for_closure(&content, &cp, visible) {
                contract_queue.push_back(nested);
            }
        }
    }

    let prompt_count = story_prompts.len();
    if prompt_count <= STORY_CLOSURE_PROMPT_LIMIT
        && contract_bytes <= STORY_CLOSURE_CONTRACT_BYTES_LIMIT
    {
        return None;
    }
    let mut reasons = Vec::new();
    if prompt_count > STORY_CLOSURE_PROMPT_LIMIT {
        reasons.push(format!(
            "{prompt_count} prompts in closure (limit: {STORY_CLOSURE_PROMPT_LIMIT})"
        ));
    }
    if contract_bytes > STORY_CLOSURE_CONTRACT_BYTES_LIMIT {
        let kib_raw = format!("{:.1}", (contract_bytes as f64) / 1024.0);
        let kib = kib_raw.strip_suffix(".0").unwrap_or(&kib_raw);
        reasons.push(format!("{kib} KiB of referenced contracts (limit: 48 KiB)"));
    }
    let story_label = effective_story_path.unwrap_or(test_path);
    Some(format!(
        "Warning: large Story closure: {story_label} ({test_path}) reaches {}. Narrow the Story with a ```pdd-boundary block, mock downstream ports in simulation, or split shared contracts to reduce prefill tokens and stay under the 64 KiB contract cap.",
        reasons.join(" and ")
    ))
}

fn extract_step_entry_paths(raw: &str) -> Vec<(usize, String)> {
    let Ok(Value::Object(obj)) = serde_json::from_str::<Value>(raw) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    if let Some(steps) = obj.get("steps").and_then(Value::as_array) {
        for (idx, st) in steps.iter().enumerate() {
            if let Some(ep) = st.get("entry_path").and_then(Value::as_str) {
                if !ep.is_empty() {
                    out.push((idx, ep.to_string()));
                }
            }
        }
    }
    out
}

pub fn inspect_project_files<P: FilesPorts>(
    root: &str,
    ports: &mut P,
) -> Result<ProjectFilesView, String> {
    let found = match ports.find_tests(root)? {
        Some(f) => f,
        None => FoundTestsView {
            discovery_visible: Vec::new(),
            visible: Vec::new(),
            stories: Vec::new(),
            tests: Vec::new(),
            orphans: Vec::new(),
            warnings: Vec::new(),
        },
    };

    let visible_set: BTreeSet<String> = found.visible.iter().cloned().collect();
    let mut discovery_prompts: Vec<String> = found.discovery_visible.clone();
    discovery_prompts.sort();
    discovery_prompts.dedup();

    let mut prompt_entries: BTreeMap<String, ProjectPromptEntry> = BTreeMap::new();
    let mut prompt_graph: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut prompt_texts: BTreeMap<String, String> = BTreeMap::new();
    let mut prompt_refusals_by_path: BTreeMap<String, Vec<PreflightRefusal>> = BTreeMap::new();
    let mut global_refusals: Vec<PreflightRefusal> = Vec::new();
    let mut size_warnings: Vec<String> = Vec::new();

    for p_path in &discovery_prompts {
        let read_res = ports.read_prompt(p_path);
        let mut p_refusals = Vec::new();
        let mut references_set = BTreeSet::new();
        let mut contract_refs = BTreeSet::new();
        let (has_interface, native_only) = match read_res {
            None => {
                p_refusals.push(PreflightRefusal::simple(
                    p_path,
                    "source-unreadable",
                    "read",
                    "Prompt file could not be read",
                ));
                (None, false)
            }
            Some(ref r) if r.error.is_some() => {
                let err = r.error.as_ref().unwrap();
                p_refusals.push(PreflightRefusal::simple(
                    p_path,
                    &err.code,
                    "read",
                    &err.message,
                ));
                (None, false)
            }
            Some(ref r) => {
                if let Some(raw_text) = r.text.as_deref() {
                    prompt_texts.insert(p_path.clone(), raw_text.to_string());
                }
                let meta = r
                    .text
                    .as_deref()
                    .map(|t| parse_prompt_metadata(p_path, t, &visible_set));

                let has_if = if let Some(blocks) = &r.blocks {
                    Some(blocks.len() == 1)
                } else {
                    Some(meta.as_ref().map(|m| m.has_interface).unwrap_or(false))
                };

                let is_native = r.interface.as_ref().and_then(|i| i.kind.as_deref())
                    == Some("native-only")
                    || meta.as_ref().map(|m| m.native_only).unwrap_or(false);

                if let Some(iface) = &r.interface {
                    for c in &iface.calls {
                        references_set.insert(c.clone());
                    }
                }
                if let Some(m) = &meta {
                    for c in &m.interface_calls {
                        references_set.insert(c.clone());
                    }
                }
                if has_if != Some(true) {
                    for t in ports.prompt_markdown_targets(p_path) {
                        references_set.insert(t);
                    }
                }
                if let Some(raw_text) = r.text.as_deref() {
                    for cref in extract_contract_refs_from_prompt(raw_text) {
                        contract_refs.insert(cref);
                    }
                }
                if let Some(pr) = ports.prompt_refusal(p_path) {
                    p_refusals.push(pr);
                }
                for sr in ports.prompt_schema_refusals(p_path) {
                    p_refusals.push(sr);
                }
                (has_if, is_native)
            }
        };

        // Preserve insertion order for per-prompt refusals (interface before /limits)
        dedup_refusals_preserve_order(&mut p_refusals);
        prompt_refusals_by_path.insert(p_path.clone(), p_refusals.clone());
        global_refusals.extend(p_refusals.clone());

        let graph_vec: Vec<String> = references_set.into_iter().collect();
        prompt_graph.insert(p_path.clone(), graph_vec);
        let references: Vec<String> = contract_refs.into_iter().collect();
        prompt_entries.insert(
            p_path.clone(),
            ProjectPromptEntry {
                path: p_path.clone(),
                has_interface,
                native_only,
                stories: Vec::new(),
                tests: Vec::new(),
                references,
                refusals: p_refusals,
            },
        );
    }

    let mut story_tests_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut test_entries: Vec<ProjectTestEntry> = Vec::new();

    let mut sorted_tests = found.tests.clone();
    sorted_tests.sort_by(|a, b| a.path.cmp(&b.path));

    for t in &sorted_tests {
        let mut t_files = t.files.clone();
        t_files.sort();
        t_files.dedup();
        let mut t_stories = t.story_paths.clone();
        t_stories.sort();
        t_stories.dedup();

        for sp in &t_stories {
            story_tests_map
                .entry(sp.clone())
                .or_default()
                .insert(t.path.clone());
        }

        let mut t_refusals = Vec::new();
        let mut closure = BTreeSet::new();
        let mut queue = VecDeque::new();

        if let Some(pf) = ports.preflight(&t.path) {
            t_refusals.extend(pf.refusals);
            for ep in pf.entry_paths {
                if visible_set.contains(&ep) && closure.insert(ep.clone()) {
                    queue.push_back(ep);
                }
            }
        }

        while let Some(curr) = queue.pop_front() {
            let neighbors: Vec<String> = if let Some(cached) = prompt_graph.get(&curr) {
                cached.clone()
            } else {
                let fetched = ports.prompt_markdown_targets(&curr);
                prompt_graph.insert(curr.clone(), fetched.clone());
                fetched
            };
            for next in neighbors {
                if visible_set.contains(&next)
                    && next.to_ascii_lowercase().ends_with(".prompt.md")
                    && closure.insert(next.clone())
                {
                    queue.push_back(next);
                }
            }
        }

        let t_prompts: Vec<String> = closure.into_iter().collect();
        for p in &t_prompts {
            if let Some(pe) = prompt_entries.get_mut(p) {
                pe.tests.push(t.path.clone());
                pe.stories.extend(t_stories.clone());
            }
        }

        // Propagate prompt freshness/schema refusals to this test + collect Story size/closure warnings
        if let Some(raw_test) = ports.read_text(&t.path) {
            let step_entries = extract_step_entry_paths(&raw_test);
            let mut reported_step_prompts: BTreeSet<String> = BTreeSet::new();
            for (step_idx, ep) in &step_entries {
                if !reported_step_prompts.insert(ep.clone()) {
                    continue;
                }
                if let Some(prefs) = prompt_refusals_by_path.get(ep) {
                    for pr in prefs {
                        t_refusals.push(PreflightRefusal {
                            path: t.path.clone(),
                            code: pr.code.clone(),
                            section: format!("steps[{step_idx}]"),
                            message: pr.message.clone(),
                            hint: pr.hint.clone(),
                            step: Some(step_idx + 1),
                        });
                    }
                }
            }
            for p in &t_prompts {
                if let Some(ptxt) = prompt_texts.get(p) {
                    if let Some(pw) = prompt_prose_warning_line(p, ptxt) {
                        size_warnings.push(pw);
                    }
                }
                if reported_step_prompts.contains(p) {
                    continue;
                }
                if let Some(prefs) = prompt_refusals_by_path.get(p) {
                    for pr in prefs {
                        t_refusals.push(PreflightRefusal {
                            path: t.path.clone(),
                            code: pr.code.clone(),
                            section: pr.section.clone(),
                            message: pr.message.clone(),
                            hint: pr.hint.clone(),
                            step: None,
                        });
                    }
                }
            }
            // Match runtime-preflight.mjs L2477-2497: full call + ## Dependencies context closure
            // checks freshness on every reachable native-only prompt (even across embedded-interface prompts).
            let mut full_visited: BTreeSet<String> = BTreeSet::new();
            let mut full_q: VecDeque<String> = VecDeque::new();
            for (_, ep) in &step_entries {
                if visible_set.contains(ep) && full_visited.insert(ep.clone()) {
                    full_q.push_back(ep.clone());
                }
            }
            while let Some(cur) = full_q.pop_front() {
                if let Some(neighbors) = prompt_graph.get(&cur) {
                    for next in neighbors {
                        if visible_set.contains(next)
                            && next.to_ascii_lowercase().ends_with(".prompt.md")
                            && full_visited.insert(next.clone())
                        {
                            full_q.push_back(next.clone());
                        }
                    }
                }
                for next in ports.prompt_markdown_targets(&cur) {
                    if visible_set.contains(&next)
                        && next.to_ascii_lowercase().ends_with(".prompt.md")
                        && full_visited.insert(next.clone())
                    {
                        full_q.push_back(next);
                    }
                }
            }
            for np in &full_visited {
                let is_native = prompt_entries.get(np).is_some_and(|pe| pe.native_only);
                if !is_native || reported_step_prompts.contains(np) {
                    continue;
                }
                if let Some(prefs) = prompt_refusals_by_path.get(np) {
                    for pr in prefs {
                        t_refusals.push(PreflightRefusal {
                            path: t.path.clone(),
                            code: pr.code.clone(),
                            section: pr.section.clone(),
                            message: pr.message.clone(),
                            hint: pr.hint.clone(),
                            step: None,
                        });
                    }
                }
            }
            if let Ok(doc) = serde_json::from_str::<Value>(&raw_test) {
                let single_story = if t_stories.len() == 1 {
                    Some(t_stories[0].as_str())
                } else {
                    None
                };
                if let Some(sw) =
                    story_complexity_warning_line(&t.path, single_story, &doc, &raw_test)
                {
                    size_warnings.push(sw);
                }
                if let Some(cw) = story_closure_warning_line(
                    &t.path,
                    single_story,
                    &doc,
                    &visible_set,
                    &mut prompt_texts,
                    ports,
                ) {
                    size_warnings.push(cw);
                }
            }
        }

        dedup_refusals_preserve_order(&mut t_refusals);
        global_refusals.extend(t_refusals.clone());

        test_entries.push(ProjectTestEntry {
            path: t.path.clone(),
            files: t_files,
            stories: t_stories,
            prompts: t_prompts,
            refusals: t_refusals,
        });
    }

    let mut prompts_vec: Vec<ProjectPromptEntry> = prompt_entries.into_values().collect();
    for pe in &mut prompts_vec {
        pe.stories.sort();
        pe.stories.dedup();
        pe.tests.sort();
        pe.tests.dedup();
    }
    prompts_vec.sort_by(|a, b| a.path.cmp(&b.path));

    let mut stories_vec: Vec<ProjectStoryEntry> = found
        .stories
        .iter()
        .map(|s| ProjectStoryEntry {
            path: s.path.clone(),
            title: s.title.clone(),
            tests: story_tests_map
                .get(&s.path)
                .map(|set| set.iter().cloned().collect())
                .unwrap_or_default(),
        })
        .collect();
    stories_vec.sort_by(|a, b| a.path.cmp(&b.path));

    let mut orphans = found.orphans;
    orphans.sort_by(|a, b| a.path.cmp(&b.path));

    let mut seen_warn = BTreeSet::new();
    let mut warnings = Vec::new();
    for w in found.warnings.into_iter().chain(size_warnings) {
        if seen_warn.insert(w.clone()) {
            warnings.push(w);
        }
    }

    sort_and_dedup_refusals(&mut global_refusals);

    Ok(ProjectFilesView {
        schema_version: "pdd.files.v1".to_string(),
        prompts: prompts_vec,
        stories: stories_vec,
        tests: test_entries,
        orphans,
        refusals: global_refusals,
        warnings,
    })
}

fn dedup_refusals_preserve_order(refusals: &mut Vec<PreflightRefusal>) {
    let mut seen = BTreeSet::new();
    refusals.retain(|r| {
        seen.insert((
            r.path.clone(),
            r.code.clone(),
            r.section.clone(),
            r.message.clone(),
        ))
    });
}

pub fn format_files_human(view: &ProjectFilesView) -> String {
    let mut out = String::new();
    for p in &view.prompts {
        out.push_str(&format!("Prompt: {}", p.path));
        if p.has_interface.is_none() {
            out.push_str(" (unreadable)");
        } else if p.native_only {
            out.push_str(" (native-only)");
        }
        out.push('\n');
    }
    for s in &view.stories {
        let t_str = if s.tests.is_empty() {
            "none".to_string()
        } else {
            s.tests.join(", ")
        };
        out.push_str(&format!("Story: {}; tests: {t_str}\n", s.path));
    }
    for t in &view.tests {
        out.push_str(&format!(
            "Test: {}; Stories: {}; prompts: {}\n",
            t.files.join(", "),
            t.stories.join(", "),
            t.prompts.join(", ")
        ));
    }
    for o in &view.orphans {
        out.push_str(&o.line);
        out.push('\n');
    }
    for r in &view.refusals {
        out.push_str(&format!(
            "{}: {} {} {}\n",
            r.path, r.code, r.section, r.message
        ));
    }
    for w in &view.warnings {
        out.push_str(w);
        out.push('\n');
    }
    out
}

pub fn run_project_files<P: FilesPorts>(
    cwd: &str,
    json: bool,
    ports: &mut P,
) -> RunProjectFilesResult {
    let Some(root) = ports.resolve_root(cwd) else {
        return RunProjectFilesResult {
            exit_code: 2,
            stdout: String::new(),
            stderr: "pdd files works in a Git repository.\n".to_string(),
        };
    };

    let view = match inspect_project_files(&root, ports) {
        Ok(v) => v,
        Err(msg) => {
            let mut stderr = msg;
            if !stderr.ends_with('\n') {
                stderr.push('\n');
            }
            return RunProjectFilesResult {
                exit_code: 4,
                stdout: String::new(),
                stderr,
            };
        }
    };

    if json {
        let stdout = format!(
            "{}\n",
            serde_json::to_string(&view).unwrap_or_else(|_| "{}".to_string())
        );
        RunProjectFilesResult {
            exit_code: 0,
            stdout,
            stderr: String::new(),
        }
    } else {
        RunProjectFilesResult {
            exit_code: 0,
            stdout: format_files_human(&view),
            stderr: String::new(),
        }
    }
}

fn extract_contract_refs_from_prompt(text: &str) -> Vec<String> {
    let mut out = BTreeSet::new();
    let needle = "\"$contract\"";
    let mut pos = 0;
    while let Some(idx) = text[pos..].find(needle) {
        let after_key = pos + idx + needle.len();
        let rest = text[after_key..].trim_start();
        if let Some(after_colon) = rest.strip_prefix(':') {
            let val_rest = after_colon.trim_start();
            if let Some(after_q) = val_rest.strip_prefix('"') {
                if let Some(end_q) = after_q.find('"') {
                    let raw = &after_q[..end_q];
                    let path_part = raw.split('#').next().unwrap_or("").trim();
                    if !path_part.is_empty() && !path_part.contains("://") {
                        out.insert(path_part.trim_start_matches("./").to_string());
                    }
                }
            }
        }
        pos = after_key;
    }
    out.into_iter().collect()
}
