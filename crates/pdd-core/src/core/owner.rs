// Prompt: prompts/pdd-core/owner.prompt.md

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::core::discovery::{
    detect_fence_open, is_fence_close, normalize_text, sha256_hex, FenceState,
};
use crate::core::paths::{
    canonical_repo_path_checked, is_implicit_unowned_excluded, is_test_owned_path,
    is_test_prompt_path, resolve_user_path,
};

pub const HEAD_MAX_BYTES: usize = 4_096;
pub const MAX_HEADER_LINE_CHARS: usize = 1_100;
pub const MAX_BINDINGS_BYTES: usize = 65_536;
pub const MAX_CLAIMS_BYTES: usize = 65_536;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RawHeaderEntry {
    pub prompt: String,
    pub sha256: Option<String>,
    pub line: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HeaderHashState {
    pub expected: Option<String>,
    pub state: String,
    pub legacy: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OwnerHeaderInfo {
    pub prompt: String,
    pub sha256: Option<String>,
    pub expected: Option<String>,
    pub state: String,
    pub legacy: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OwnerEntry {
    pub path: String,
    pub owner: Option<String>,
    pub owners: Vec<String>,
    pub source: Option<String>,
    pub certain: bool,
    pub note: String,
    pub headers: Vec<OwnerHeaderInfo>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolveOwnersResult {
    pub schema_version: String,
    pub files: Vec<OwnerEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HeadInput {
    pub path: String,
    pub content: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PromptInput {
    pub path: String,
    pub content: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunOwnerResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedBindings {
    pub ok: bool,
    pub modules: BTreeMap<String, Vec<Option<String>>>,
}

pub trait OwnerPorts {
    fn git_files(&mut self, root: &str) -> Option<Vec<String>>;
    fn read_head(&mut self, path: &str) -> Option<String>;
    /// Distinguish absent (`None`), unreadable (`Some(None)`), and readable (`Some(Some(content))`).
    fn read_head_status(&mut self, path: &str) -> Option<Option<String>> {
        Some(self.read_head(path))
    }
    fn read_bindings(&mut self) -> Option<Option<String>> {
        // Default: None means absent; Some(None) means unreadable; Some(Some(s)) means content
        None
    }
    fn read_prompt_head(&mut self, path: &str) -> Option<String> {
        self.read_head(path)
    }
    fn cwd_rel(&self) -> &str {
        ""
    }
    fn repo_root_override(&self) -> Option<&str> {
        None
    }
}

fn utf8_prefix_at_most(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}

fn is_64_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

fn parse_optional_sha_and_closing(rest: &str) -> Option<Option<String>> {
    let mut s = rest.trim_start();
    let mut sha: Option<String> = None;

    if let Some(after_paren) = s.strip_prefix('(') {
        let trimmed = after_paren.trim_start();
        if let Some(after_key) = strip_ascii_prefix_ci(trimmed, "sha256:") {
            let h_rest = after_key.trim_start();
            let close_idx = h_rest.find(')')?;
            let hash_str = h_rest[..close_idx].trim();
            if !is_64_hex(hash_str) {
                return None;
            }
            sha = Some(hash_str.to_ascii_lowercase());
            s = h_rest[close_idx + 1..].trim_start();
        }
    } else if let Some(after_eq) = strip_ascii_prefix_ci(s, "sha256=") {
        let token = after_eq
            .split(|c: char| {
                c.is_whitespace() || c == '.' || c == '*' || c == '-' || c == '"' || c == '\''
            })
            .next()
            .unwrap_or("");
        if !is_64_hex(token) {
            return None;
        }
        sha = Some(token.to_ascii_lowercase());
        s = after_eq[token.len()..].trim_start();
    }

    if let Some(after_dot) = s.strip_prefix('.') {
        s = after_dot.trim_start();
    }

    // Optional closing comment delimiter
    for closer in ["*/}", "*/", "-->", "\"\"\"", "'''"] {
        if let Some(after_close) = s.strip_prefix(closer) {
            s = after_close.trim_start();
            break;
        }
    }

    if s.is_empty() {
        Some(sha)
    } else {
        None
    }
}

fn strip_ascii_prefix_ci<'a>(s: &'a str, prefix: &str) -> Option<&'a str> {
    let pb = prefix.as_bytes();
    if s.as_bytes()
        .get(..pb.len())
        .is_some_and(|head| head.eq_ignore_ascii_case(pb))
    {
        Some(&s[pb.len()..])
    } else {
        None
    }
}

fn parse_prompt_target_from_tail(tail: &str) -> Option<(String, Option<String>)> {
    let s = tail.trim_start();
    if s.is_empty() {
        return None;
    }
    let lower = s.to_ascii_lowercase();
    let suffix_pos = lower.find(".prompt.md")?;
    let path_end = suffix_pos + ".prompt.md".len();
    let candidate = &s[..path_end];
    if candidate.contains(char::is_whitespace) {
        return None;
    }
    let canon = canonical_repo_path_checked(candidate).ok()?;
    let after = &s[path_end..];
    let sha = parse_optional_sha_and_closing(after)?;
    Some((canon, sha))
}

fn strip_comment_prefix(trimmed: &str) -> Option<&str> {
    for prefix in [
        "{/*", "<!--", "\"\"\"", "'''", "//", "/*", "--", "#", ";", "*",
    ] {
        if let Some(rest) = trimmed.strip_prefix(prefix) {
            return Some(rest.trim_start());
        }
    }
    None
}

fn parse_header_line(line: &str) -> Option<(String, Option<String>)> {
    let trimmed = line.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(body) = strip_comment_prefix(trimmed) {
        if let Some(tail) = strip_ascii_prefix_ci(body, "Prompt:") {
            if let Some(res) = parse_prompt_target_from_tail(tail) {
                return Some(res);
            }
        }
        if let Some(tail) = strip_ascii_prefix_ci(body, "Generated from ") {
            if let Some(res) = parse_prompt_target_from_tail(tail) {
                return Some(res);
            }
        }
    }
    if let Some(tail) = strip_ascii_prefix_ci(trimmed, "Generated from ") {
        if let Some(res) = parse_prompt_target_from_tail(tail) {
            return Some(res);
        }
    }
    None
}

pub fn header_entries(content: &str, truncated: bool) -> Vec<RawHeaderEntry> {
    let is_over = content.len() > HEAD_MAX_BYTES || truncated;
    let slice = utf8_prefix_at_most(content, HEAD_MAX_BYTES);
    let effective = if is_over {
        match slice.rfind('\n') {
            Some(pos) => &slice[..pos],
            None => "",
        }
    } else {
        slice
    };
    let norm = normalize_text(effective);
    let lines: Vec<&str> = norm.lines().collect();

    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut start_idx = 0usize;

    // Optional YAML frontmatter on line 1
    if lines.first().map(|l| l.trim()) == Some("---") {
        let mut close_idx = None;
        for (idx, l) in lines.iter().enumerate().skip(1) {
            if l.trim() == "---" {
                close_idx = Some(idx);
                break;
            }
        }
        if let Some(end_idx) = close_idx {
            for (offset, l) in lines[1..end_idx].iter().enumerate() {
                if l.chars().count() > MAX_HEADER_LINE_CHARS {
                    continue;
                }
                let t = l.trim();
                if let Some(rest) = strip_ascii_prefix_ci(t, "prompt:") {
                    let unquoted = rest.trim().trim_matches('"').trim_matches('\'');
                    if let Some((canon, sha)) = parse_prompt_target_from_tail(unquoted) {
                        if seen.insert(canon.clone()) {
                            out.push(RawHeaderEntry {
                                prompt: canon,
                                sha256: sha,
                                line: offset + 2,
                            });
                        }
                    }
                }
            }
            start_idx = end_idx + 1;
        }
    }

    let mut fence: Option<FenceState> = None;
    for (idx, line) in lines.iter().enumerate().skip(start_idx) {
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
        if line.chars().count() > MAX_HEADER_LINE_CHARS {
            continue;
        }
        if let Some((prompt, sha256)) = parse_header_line(line) {
            if seen.insert(prompt.clone()) {
                out.push(RawHeaderEntry {
                    prompt,
                    sha256,
                    line: idx + 1,
                });
            }
        }
    }
    out
}

pub fn prompt_header_hash(content: &str) -> String {
    // Preserve leading UTF-8 BOM byte-for-byte to match JS TextDecoder('utf-8', { ignoreBOM: true })
    let text = content;
    // Match JS src/file-owner.mjs::promptHeaderHash:
    // keep raw text byte-for-byte except JSON inside `<details><summary>Runtime interface</summary> ... ```json ... ``` ... </details>`
    // where `status` and `prose_sha256` keys are stripped.
    if !text.contains("Runtime interface") || !text.contains("```json") {
        return sha256_hex(text.as_bytes());
    }
    let mut out = String::with_capacity(text.len());
    let mut at = 0usize;
    let bytes = text.as_bytes();
    while let Some(rel_details) = text[at..].find("<details>") {
        let d_start = at + rel_details;
        let Some(rel_close) = text[d_start..].find("</details>") else {
            break;
        };
        let d_end = d_start + rel_close + "</details>".len();
        let block = &text[d_start..d_end];
        if block.contains("<summary>Runtime interface</summary>") {
            if let Some(j_marker) = block.find("```json") {
                let after_marker = j_marker + "```json".len();
                if let Some(nl_rel) = block[after_marker..].find('\n') {
                    let json_start_in_block = after_marker + nl_rel + 1;
                    if let Some(fence_end_rel) = block[json_start_in_block..].find("\n```") {
                        let json_end_in_block = json_start_in_block + fence_end_rel;
                        let abs_json_start = d_start + json_start_in_block;
                        let abs_json_end = d_start + json_end_in_block;
                        let json_raw = &text[abs_json_start..abs_json_end];
                        if let Ok(Value::Object(mut obj)) = serde_json::from_str::<Value>(json_raw)
                        {
                            obj.remove("status");
                            obj.remove("prose_sha256");
                            if let Ok(compact) = serde_json::to_string(&Value::Object(obj)) {
                                out.push_str(&text[at..abs_json_start]);
                                out.push_str(&compact);
                                at = abs_json_end;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        out.push_str(&text[at..d_end]);
        at = d_end;
    }
    let _ = bytes;
    out.push_str(&text[at..]);
    sha256_hex(out.as_bytes())
}

pub fn header_hash_state(hash: Option<&str>, prompt_content: Option<&str>) -> HeaderHashState {
    let expected = prompt_content.map(prompt_header_hash);
    let Some(h) = hash else {
        return HeaderHashState {
            expected,
            state: "none".to_string(),
            legacy: false,
        };
    };
    let Some(pc) = prompt_content else {
        return HeaderHashState {
            expected: None,
            state: "unknown".to_string(),
            legacy: false,
        };
    };
    let exp = expected.unwrap();
    if h.eq_ignore_ascii_case(&exp) {
        return HeaderHashState {
            expected: Some(exp),
            state: "current".to_string(),
            legacy: false,
        };
    }
    let raw_sha = sha256_hex(pc.as_bytes());
    if h.eq_ignore_ascii_case(&raw_sha) {
        return HeaderHashState {
            expected: Some(exp),
            state: "current".to_string(),
            legacy: true,
        };
    }
    HeaderHashState {
        expected: Some(exp),
        state: "stale".to_string(),
        legacy: false,
    }
}

pub fn prompt_claims(prompt_content: &str) -> Vec<String> {
    let prefix = utf8_prefix_at_most(prompt_content, MAX_CLAIMS_BYTES);
    let norm = normalize_text(prefix);
    let lines: Vec<&str> = norm.lines().collect();
    let mut i = 0usize;

    if lines.first().map(|l| l.trim()) == Some("---") {
        if let Some(end) = lines.iter().skip(1).position(|l| l.trim() == "---") {
            i = end + 2;
        }
    }

    while i < lines.len() {
        let t = lines[i].trim();
        if t.is_empty() || t.starts_with("# ") {
            i += 1;
        } else {
            break;
        }
    }

    let mut paragraph = String::new();
    while i < lines.len() {
        let t = lines[i].trim();
        if t.is_empty() || t.starts_with('#') {
            break;
        }
        if !paragraph.is_empty() {
            paragraph.push(' ');
        }
        paragraph.push_str(t);
        i += 1;
    }

    // First sentence respecting backticks
    let mut sentence = String::new();
    let mut in_bt = false;
    let chars: Vec<char> = paragraph.chars().collect();
    let mut ci = 0;
    while ci < chars.len() {
        let c = chars[ci];
        sentence.push(c);
        if c == '`' {
            in_bt = !in_bt;
        } else if !in_bt && (c == '.' || c == '!' || c == '?') {
            let next_is_boundary = ci + 1 == chars.len() || chars[ci + 1].is_whitespace();
            if next_is_boundary {
                break;
            }
        }
        ci += 1;
    }

    let mut claims = Vec::new();
    let mut seen = BTreeSet::new();
    let mut parts = sentence.split('`');
    let _outside = parts.next();
    while let Some(code_span) = parts.next() {
        let candidate = code_span.trim().trim_end_matches('.');
        if !candidate.to_ascii_lowercase().ends_with(".prompt.md")
            && (candidate.contains('/') || candidate.contains('.'))
            && canonical_repo_path_checked(candidate).is_ok()
            && seen.insert(candidate.to_string())
        {
            claims.push(candidate.to_string());
        }
        let _outside = parts.next();
    }
    claims
}

pub fn parse_bindings_json(raw: Option<&str>) -> ParsedBindings {
    let Some(text) = raw else {
        return ParsedBindings {
            ok: true,
            modules: BTreeMap::new(),
        };
    };
    if text.len() > MAX_BINDINGS_BYTES {
        return ParsedBindings {
            ok: false,
            modules: BTreeMap::new(),
        };
    }
    let parsed: Value = match serde_json::from_str(text) {
        Ok(v) => v,
        Err(_) => {
            return ParsedBindings {
                ok: false,
                modules: BTreeMap::new(),
            };
        }
    };
    let Some(obj) = parsed.as_object() else {
        return ParsedBindings {
            ok: false,
            modules: BTreeMap::new(),
        };
    };
    if obj.get("schema_version").and_then(Value::as_str) != Some("pdd.bindings.v1") {
        return ParsedBindings {
            ok: false,
            modules: BTreeMap::new(),
        };
    }
    let Some(arr) = obj.get("modules").and_then(Value::as_array) else {
        return ParsedBindings {
            ok: false,
            modules: BTreeMap::new(),
        };
    };
    let mut modules: BTreeMap<String, Vec<Option<String>>> = BTreeMap::new();
    for item in arr {
        let Some(entry) = item.as_object() else {
            continue;
        };
        let Some(mod_path) = entry.get("module").and_then(Value::as_str) else {
            continue;
        };
        let Ok(canon_mod) = canonical_repo_path_checked(mod_path) else {
            continue;
        };
        let prompt_opt = match entry.get("prompt") {
            None | Some(Value::Null) => None,
            Some(Value::String(p)) => match canonical_repo_path_checked(p) {
                Ok(cp) => Some(cp),
                Err(_) => {
                    return ParsedBindings {
                        ok: false,
                        modules: BTreeMap::new(),
                    };
                }
            },
            Some(_) => {
                return ParsedBindings {
                    ok: false,
                    modules: BTreeMap::new(),
                };
            }
        };
        modules.entry(canon_mod).or_default().push(prompt_opt);
    }
    ParsedBindings { ok: true, modules }
}

fn mirrored_prompt_hint(path: &str, visible_prompts: &[String]) -> Option<(&'static str, String)> {
    if is_implicit_unowned_excluded(path, &[]) {
        return None;
    }
    let base = path.rsplit('/').next().unwrap_or(path);
    let stem = match base.rfind('.') {
        Some(idx) if idx > 0 => &base[..idx],
        _ => base,
    };
    let stem_lower = stem.to_ascii_lowercase();
    for p in visible_prompts {
        let p_base = p.rsplit('/').next().unwrap_or(p);
        let p_stem = p_base
            .strip_suffix(".prompt.md")
            .unwrap_or(p_base)
            .to_ascii_lowercase();
        if p_stem == stem_lower || p_stem.replace('-', "_") == stem_lower.replace('-', "_") {
            return Some(("file name", p.clone()));
        }
    }
    None
}

pub fn resolve_owners(
    paths: &[String],
    all_paths: &[String],
    bindings: Option<&str>,
    bindings_unreadable: bool,
    heads: &[HeadInput],
    prompts: &[PromptInput],
) -> ResolveOwnersResult {
    let all_set: BTreeSet<String> = all_paths.iter().cloned().collect();
    let visible_prompts: Vec<String> = all_set
        .iter()
        .filter(|p| p.to_ascii_lowercase().ends_with(".prompt.md"))
        .cloned()
        .collect();

    let parsed_bindings = if bindings_unreadable {
        ParsedBindings {
            ok: false,
            modules: BTreeMap::new(),
        }
    } else {
        parse_bindings_json(bindings)
    };

    let mut heads_map: BTreeMap<&str, Option<&str>> = BTreeMap::new();
    for h in heads {
        heads_map.insert(h.path.as_str(), h.content.as_deref());
    }

    let mut prompt_map: BTreeMap<&str, &str> = BTreeMap::new();
    let mut prose_claims_by_file: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for p in prompts {
        prompt_map.insert(p.path.as_str(), p.content.as_str());
        for claimed in prompt_claims(&p.content) {
            prose_claims_by_file
                .entry(claimed)
                .or_default()
                .push(p.path.clone());
        }
    }
    for v in prose_claims_by_file.values_mut() {
        v.sort();
        v.dedup();
    }

    let mut files = Vec::new();
    for path in paths {
        let mut owners = Vec::new();
        let mut seen = BTreeSet::new();
        let mut has_binding_entry = false;
        let mut has_binding_prompt = false;

        if let Some(b_list) = parsed_bindings.modules.get(path) {
            has_binding_entry = true;
            for p in b_list.iter().flatten() {
                has_binding_prompt = true;
                if seen.insert(p.clone()) {
                    owners.push(p.clone());
                }
            }
        }

        let head_opt = heads_map.get(path.as_str()).copied().flatten();
        let head_unreadable = heads_map
            .get(path.as_str())
            .map(|v| v.is_none())
            .unwrap_or(false);

        let raw_headers = match head_opt {
            Some(content) => header_entries(content, false),
            None => Vec::new(),
        };

        let mut header_infos = Vec::new();
        for rh in raw_headers {
            let p_content = prompt_map.get(rh.prompt.as_str()).copied();
            let hs = header_hash_state(rh.sha256.as_deref(), p_content);
            if seen.insert(rh.prompt.clone()) {
                owners.push(rh.prompt.clone());
            }
            header_infos.push(OwnerHeaderInfo {
                prompt: rh.prompt,
                sha256: rh.sha256,
                expected: hs.expected,
                state: hs.state,
                legacy: hs.legacy,
            });
        }

        let owner = owners.first().cloned();
        let first_is_bound = owner.as_ref().is_some_and(|first| {
            parsed_bindings
                .modules
                .get(path)
                .is_some_and(|list| list.iter().flatten().any(|p| p == first))
        });
        let source = if !owners.is_empty() {
            Some(if first_is_bound { "binding" } else { "header" }.to_string())
        } else if has_binding_entry {
            Some("binding".to_string())
        } else {
            None
        };

        let missing_prompts: Vec<String> = owners
            .iter()
            .filter(|p| !all_set.contains(*p))
            .cloned()
            .collect();
        let empty_binding_note = has_binding_entry && !has_binding_prompt;
        let (certain, note) = if !missing_prompts.is_empty() {
            let mut notes: Vec<String> = missing_prompts
                .iter()
                .map(|mp| format!("names {mp}, which is not a Git-visible prompt"))
                .collect();
            if empty_binding_note {
                notes.push("pdd-bindings.json declares it with no prompt".to_string());
            }
            (false, notes.join("; "))
        } else if owners.is_empty() && !parsed_bindings.ok {
            (
                false,
                "pdd-bindings.json could not be read, so a binding may be missing".to_string(),
            )
        } else if !has_binding_prompt && head_unreadable {
            (
                false,
                "the file could not be read, so a header may be missing".to_string(),
            )
        } else if !owners.is_empty() && empty_binding_note {
            (
                true,
                "pdd-bindings.json declares it with no prompt".to_string(),
            )
        } else if owners.is_empty() {
            let advisory = if let Some(claiming) = prose_claims_by_file.get(path) {
                format!(
                    "named only in the opening sentence of {}; add a // Prompt: header or a pdd-bindings.json entry",
                    claiming.join(", ")
                )
            } else if let Some((kind, mirrored)) = mirrored_prompt_hint(path, &visible_prompts) {
                format!(
                    "matched by {kind} to {mirrored}; add a // Prompt: header or a pdd-bindings.json entry"
                )
            } else {
                String::new()
            };
            (true, advisory)
        } else {
            (true, String::new())
        };

        files.push(OwnerEntry {
            path: path.clone(),
            owner,
            owners,
            source,
            certain,
            note,
            headers: header_infos,
        });
    }

    ResolveOwnersResult {
        schema_version: "pdd.owner.v1".to_string(),
        files,
    }
}

pub fn find_test_prompt_violations(entries: &[OwnerEntry]) -> (Vec<String>, Vec<String>) {
    let mut errors = Vec::new();
    let mut warnings = Vec::new();
    for entry in entries {
        if is_test_prompt_path(&entry.path) {
            errors.push(format!(
                "Error: misplaced test prompt: {} (tests must not have .prompt.md owners).",
                entry.path
            ));
        }
        for owner in &entry.owners {
            if is_test_prompt_path(owner) {
                errors.push(format!(
                    "Error: misplaced test prompt: {} is owned by test prompt {owner}.",
                    entry.path
                ));
            } else if is_test_owned_path(&entry.path) {
                warnings.push(format!(
                    "Warning: misplaced prompt owner: test file {} is owned by {owner}.",
                    entry.path
                ));
            }
        }
    }
    (errors, warnings)
}

pub fn format_owner_human(result: &ResolveOwnersResult) -> String {
    let mut out = String::new();
    for f in &result.files {
        if !f.owners.is_empty() {
            let src = f.source.as_deref().unwrap_or("header");
            if f.certain {
                out.push_str(&format!("{}: {} ({src})\n", f.path, f.owners.join(", ")));
            } else {
                out.push_str(&format!(
                    "{}: {} ({src}, not certain: treat as owned)\n",
                    f.path,
                    f.owners.join(", ")
                ));
            }
        } else if f.certain {
            out.push_str(&format!("{}: no owner\n", f.path));
        } else {
            out.push_str(&format!(
                "{}: no owner (not certain: treat as owned)\n",
                f.path
            ));
        }
        if !f.note.is_empty() {
            out.push_str(&format!("  {}\n", f.note));
        }
        for h in &f.headers {
            if h.state == "stale" {
                out.push_str(&format!("  stale header hash for {}\n", h.prompt));
            } else if h.legacy {
                out.push_str(&format!("  legacy raw header hash for {}\n", h.prompt));
            }
        }
    }
    out
}

pub fn run_owner<P: OwnerPorts>(
    cwd: &str,
    paths: &[String],
    json: bool,
    ports: &mut P,
) -> RunOwnerResult {
    if paths.is_empty() {
        return RunOwnerResult {
            exit_code: 2,
            stdout: String::new(),
            stderr: "pdd-core owner requires at least one PATH argument.\n".to_string(),
        };
    }

    let cwd_rel = ports.cwd_rel().to_string();
    let root_override = ports.repo_root_override().map(str::to_string);
    let mut resolved_paths = Vec::with_capacity(paths.len());
    for raw in paths {
        let res = crate::core::paths::resolve_user_path_with_root(
            root_override.as_deref(),
            &cwd_rel,
            raw,
        );
        if !res.ok {
            return RunOwnerResult {
                exit_code: 2,
                stdout: String::new(),
                stderr: format!("{}\n", res.error.unwrap_or_default()),
            };
        }
        resolved_paths.push(res.path.unwrap());
    }

    let Some(all_paths) = ports.git_files(cwd) else {
        return RunOwnerResult {
            exit_code: 2,
            stdout: String::new(),
            stderr: "pdd owner works inside a Git repository.\n".to_string(),
        };
    };

    let (bindings_text, bindings_unreadable) = match ports.read_bindings() {
        None => (None, false),
        Some(None) => (None, true),
        Some(Some(s)) => (Some(s), false),
    };

    let mut heads = Vec::with_capacity(resolved_paths.len());
    for p in &resolved_paths {
        if let Some(content) = ports.read_head_status(p) {
            heads.push(HeadInput {
                path: p.clone(),
                content,
            });
        }
    }

    let mut prompts = Vec::new();
    for p in &all_paths {
        if p.to_ascii_lowercase().ends_with(".prompt.md") {
            if let Some(c) = ports.read_prompt_head(p) {
                prompts.push(PromptInput {
                    path: p.clone(),
                    content: c,
                });
            }
        }
    }

    let resolved = resolve_owners(
        &resolved_paths,
        &all_paths,
        bindings_text.as_deref(),
        bindings_unreadable,
        &heads,
        &prompts,
    );

    let (errors, warnings) = find_test_prompt_violations(&resolved.files);
    let mut stderr = String::new();
    for e in &errors {
        stderr.push_str(e);
        stderr.push('\n');
    }
    for w in &warnings {
        stderr.push_str(w);
        stderr.push('\n');
    }

    let stdout = if json {
        format!("{}\n", serde_json::to_string(&resolved).unwrap())
    } else {
        format_owner_human(&resolved)
    };

    let exit_code = if errors.is_empty() { 0 } else { 1 };
    RunOwnerResult {
        exit_code,
        stdout,
        stderr,
    }
}

pub fn resolve_user_path_for_owner(typed: &str) -> Result<String, String> {
    let r = resolve_user_path("", typed);
    if r.ok {
        Ok(r.path.unwrap())
    } else {
        Err(r.error.unwrap())
    }
}
