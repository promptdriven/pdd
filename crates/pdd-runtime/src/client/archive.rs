//! Pure-Rust POSIX ustar TAR builder, multipart/form-data encoder, interface projection,
//! and strict source capture with Short JSON overlay compilation.

use crate::client::auth::sha256_hex;
use crate::client::clauses::{build_clause_table, PromptClause};
use crate::client::contract_refs::{collect_contract_seed_sim_refs, expand_source, ExpandFormat};
use crate::client::js_json::stringify_value_js_pretty;
use pdd_core::discovery::contract_sections::{project_contract, uses_section_tools};
use pdd_core::discovery::markdown_refs::{
    contract_alias_references, markdown_context_references_with_skips, markdown_section_references,
};
use pdd_core::discovery::preflight::partial_test_refusal;
use pdd_core::discovery::{discover_project, read_prompt, select_tests};
use pdd_core::prompt_meta::interface_blocks;
use pdd_core::scenario::{
    compile_scenario_text, extract_story_criteria, needs_scenario_compile, V1_SCENARIO_SCHEMA,
};
use pdd_core::workspace::load_workspace_policy;
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::{git_files, resolve_commit};
use pdd_infra::path::{is_blocked_secret_path, is_canonical_repo_path, join_posix, posix_dirname};
use pdd_infra::subprocess::run_direct_command;
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use uuid::Uuid;

#[derive(Debug, Clone)]
pub struct CapturedFile {
    path: String,
    bytes: Vec<u8>,
    sha256: String,
}

impl CapturedFile {
    pub fn new(path: impl Into<String>, bytes: Vec<u8>) -> Self {
        let sha256 = sha256_hex(&bytes);
        Self {
            path: path.into(),
            bytes,
            sha256,
        }
    }

    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn sha256(&self) -> &str {
        &self.sha256
    }

    pub fn size(&self) -> usize {
        self.bytes.len()
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct CapturedFileMeta {
    pub path: String,
    pub bytes: usize,
    pub sha256: String,
}

#[derive(Debug, Clone)]
pub(crate) struct SourceRecovery {
    root: PathBuf,
    files: Arc<[CapturedFile]>,
    extras: Arc<Mutex<BTreeMap<String, CapturedFile>>>,
    manifest_path: Option<PathBuf>,
}

impl SourceRecovery {
    pub(crate) fn exclude_manifest(&mut self, path: &Path) {
        self.manifest_path = path.canonicalize().ok();
    }

    pub(crate) fn add_missing(&self, path: &str, sent: &HashSet<String>) -> bool {
        if sent.contains(path)
            || !is_canonical_repo_path(path)
            || is_blocked_secret_path(&path.to_ascii_lowercase())
            || self.files.iter().any(|file| file.path() == path)
        {
            return false;
        }
        let mut extras = self.extras.lock().unwrap_or_else(|e| e.into_inner());
        if extras.contains_key(path) {
            return true;
        }
        if self.manifest_path.as_ref().is_some_and(|manifest| {
            self.root.join(path).canonicalize().ok().as_ref() == Some(manifest)
        }) || !load_workspace_policy(&self.root).is_ok_and(|policy| policy.allows(path))
            || !git_files(&self.root).is_ok_and(|paths| paths.iter().any(|p| p == path))
        {
            return false;
        }
        let ReadStatus::Ok(bytes) =
            read_regular_bytes(&self.root, path, DEFAULT_MAX_FILE_BYTES, false)
        else {
            return false;
        };
        if std::str::from_utf8(&bytes).is_err() || bytes.contains(&0) {
            return false;
        }
        extras.insert(path.to_string(), CapturedFile::new(path, bytes));
        true
    }

    pub(crate) fn archive_with_extras(
        &self,
        body: &mut Value,
    ) -> (Option<Vec<u8>>, HashSet<String>) {
        let extras = self.extras.lock().unwrap_or_else(|e| e.into_inner());
        if extras.is_empty() {
            return (None, HashSet::new());
        }
        let tar = build_tar_entries(self.files.iter().chain(extras.values()));
        body["source_sha256"] = Value::String(sha256_hex(&tar));
        if let Some(commit) = body.get("source_commit").and_then(Value::as_str) {
            let paths: Vec<_> = extras.keys().cloned().collect();
            let head = git_head_blob_oids(&self.root, commit, &paths);
            let mut dirty = body
                .get("dirty_files")
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default();
            dirty.extend(
                extras
                    .values()
                    .filter(|extra| {
                        head.get(extra.path()) != Some(&git_blob_oid(extra.bytes(), commit))
                    })
                    .map(|extra| Value::String(extra.path().to_string())),
            );
            if !dirty.is_empty() {
                dirty.sort_by(|a, b| a.as_str().cmp(&b.as_str()));
                dirty.dedup();
                body["source_dirty"] = Value::Bool(true);
                body["dirty_files"] = Value::Array(dirty);
            }
        }
        (Some(tar), extras.keys().cloned().collect())
    }

    pub(crate) fn extra_paths(&self) -> HashSet<String> {
        self.extras
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .keys()
            .cloned()
            .collect()
    }

    pub(crate) fn has_extra(&self) -> bool {
        !self
            .extras
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct NotCheckedCriterion {
    pub criterion_id: String,
    pub text: String,
    pub reason: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedCriterionPlan {
    pub criteria: Vec<(String, String)>,
    pub not_checked: Vec<NotCheckedCriterion>,
    pub checked: usize,
}

#[derive(Debug, Clone)]
pub struct CapturedSource {
    pub(crate) recovery: SourceRecovery,
    tar_bytes: Vec<u8>,
    sha256: String,
    source_commit: Option<String>,
    dirty_files: Vec<String>,
    source_dirty: bool,
    warnings: Vec<String>,
    clauses: Vec<PromptClause>,
    raw_prompt_hashes: BTreeMap<String, String>,
    criterion_plans: BTreeMap<String, CapturedCriterionPlan>,
}

impl CapturedSource {
    pub fn sources(&self) -> &[CapturedFile] {
        &self.recovery.files
    }

    pub fn tar_bytes(&self) -> &[u8] {
        &self.tar_bytes
    }

    pub fn sha256(&self) -> &str {
        &self.sha256
    }

    pub(crate) fn effective_sha256(&self) -> String {
        let mut body = serde_json::json!({});
        self.recovery.archive_with_extras(&mut body);
        body.get("source_sha256")
            .and_then(Value::as_str)
            .unwrap_or(self.sha256())
            .to_string()
    }

    pub fn source_commit(&self) -> Option<&str> {
        self.source_commit.as_deref()
    }

    pub fn dirty_files(&self) -> &[String] {
        &self.dirty_files
    }

    pub fn source_dirty(&self) -> bool {
        self.source_dirty
    }

    pub fn warnings(&self) -> &[String] {
        &self.warnings
    }

    pub fn clauses(&self) -> &[PromptClause] {
        &self.clauses
    }

    pub fn raw_prompt_hashes(&self) -> &BTreeMap<String, String> {
        &self.raw_prompt_hashes
    }

    pub fn criterion_plans(&self) -> &BTreeMap<String, CapturedCriterionPlan> {
        &self.criterion_plans
    }

    pub fn total_bytes(&self) -> usize {
        self.sources().iter().map(|f| f.bytes.len()).sum()
    }

    pub fn file_metas(&self) -> Vec<CapturedFileMeta> {
        self.sources()
            .iter()
            .map(|f| CapturedFileMeta {
                path: f.path.clone(),
                bytes: f.bytes.len(),
                sha256: f.sha256.clone(),
            })
            .collect()
    }
}

#[derive(Debug, Clone)]
pub struct CaptureError {
    exit_code: i32,
    code: String,
    message: String,
}

impl CaptureError {
    pub fn new(exit_code: i32, code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            exit_code,
            code: code.into(),
            message: message.into(),
        }
    }

    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

#[derive(Debug, Clone, Copy)]
struct JsonToken<'a> {
    start: usize,
    end: usize,
    text: &'a str,
}

fn tokenize_json_bytes(body: &str) -> Vec<JsonToken<'_>> {
    let bytes = body.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut out = Vec::new();
    while i < len {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if matches!(b, b'{' | b'}' | b'[' | b']' | b',' | b':') {
            out.push(JsonToken {
                start: i,
                end: i + 1,
                text: &body[i..i + 1],
            });
            i += 1;
            continue;
        }
        if b == b'"' {
            let start = i;
            i += 1;
            while i < len {
                if bytes[i] == b'\\' {
                    i += 1;
                    if i < len {
                        let ch_len = body[i..].chars().next().map_or(1, char::len_utf8);
                        i += ch_len;
                    }
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            out.push(JsonToken {
                start,
                end: i,
                text: &body[start..i],
            });
            continue;
        }
        let start = i;
        while i < len {
            let c = bytes[i];
            if c.is_ascii_whitespace()
                || matches!(c, b'{' | b'}' | b'[' | b']' | b',' | b':' | b'"')
            {
                break;
            }
            i += 1;
        }
        out.push(JsonToken {
            start,
            end: i,
            text: &body[start..i],
        });
    }
    out
}

fn skip_json_value(tokens: &[JsonToken<'_>], pos: usize) -> Option<(usize, usize)> {
    let first = tokens.get(pos)?;
    if first.text != "{" && first.text != "[" {
        return Some((first.end, pos + 1));
    }
    let mut depth = 0usize;
    for (idx, tok) in tokens.iter().enumerate().skip(pos) {
        if tok.text == "{" || tok.text == "[" {
            depth += 1;
        } else if tok.text == "}" || tok.text == "]" {
            depth -= 1;
            if depth == 0 {
                return Some((tok.end, idx + 1));
            }
        }
    }
    None
}

struct JsonObjMember {
    key: String,
    key_start: usize,
    val_pos: usize,
    end: usize,
    comma_before: Option<usize>,
    comma_after: Option<usize>,
}

fn scan_json_object_members(tokens: &[JsonToken<'_>], pos: usize) -> Option<Vec<JsonObjMember>> {
    let mut members = Vec::new();
    let mut cur = pos + 1;
    let mut comma_before: Option<usize> = None;
    while cur < tokens.len() && tokens[cur].text != "}" {
        let key_tok = tokens.get(cur)?;
        if !key_tok.text.starts_with('"') || tokens.get(cur + 1).map(|t| t.text) != Some(":") {
            return None;
        }
        let val_pos = cur + 2;
        let (end, next_pos) = skip_json_value(tokens, val_pos)?;
        let after = tokens.get(next_pos)?;
        let key: String = serde_json::from_str(key_tok.text).ok()?;
        let comma_after = (after.text == ",").then_some(after.start);
        members.push(JsonObjMember {
            key,
            key_start: key_tok.start,
            val_pos,
            end,
            comma_before,
            comma_after,
        });
        if after.text != "," {
            break;
        }
        comma_before = Some(after.start);
        cur = next_pos + 1;
    }
    Some(members)
}

fn scan_json_array_items(tokens: &[JsonToken<'_>], pos: usize) -> Option<Vec<usize>> {
    let mut items = Vec::new();
    let mut cur = pos + 1;
    while cur < tokens.len() && tokens[cur].text != "]" {
        let (_end, next_pos) = skip_json_value(tokens, cur)?;
        let after = tokens.get(next_pos)?;
        items.push(cur);
        if after.text != "," {
            break;
        }
        cur = next_pos + 1;
    }
    Some(items)
}

fn json_member_remove_span(member: &JsonObjMember) -> (usize, usize) {
    if let Some(cb) = member.comma_before {
        (cb, member.end)
    } else if let Some(ca) = member.comma_after {
        (member.key_start, ca + 1)
    } else {
        (member.key_start, member.end)
    }
}

/// Keep PDD's declaration classification (`kind: "full" | "partial"`) and local
/// `entries[].implementation` bindings local using exact token-offset splicing,
/// preserving all other JSON whitespace and number spellings byte-for-byte
/// (`runtime-preflight.mjs::executableInterfaceText`).
pub fn executable_interface_text(prompt_text: &str) -> String {
    let blocks = interface_blocks(prompt_text);
    if blocks.len() != 1 {
        return prompt_text.to_string();
    }
    let blk = &blocks[0];
    let body = &prompt_text[blk.json_start()..blk.json_end()];
    let Ok(val) = serde_json::from_str::<Value>(body) else {
        return prompt_text.to_string();
    };
    let Some(obj) = val.as_object() else {
        return prompt_text.to_string();
    };
    if let Some(kind_val) = obj.get("kind") {
        if !matches!(kind_val.as_str(), Some("full" | "partial")) {
            return prompt_text.to_string();
        }
    }
    let has_local_kind = obj.contains_key("kind");
    let entries = obj
        .get("entries")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    if entries.iter().any(|entry| {
        entry
            .as_object()
            .and_then(|o| o.get("implementation"))
            .is_some_and(|imp| !pdd_core::discovery::valid_local_implementation(imp))
    }) {
        return prompt_text.to_string();
    }
    let has_implementation = entries.iter().any(|entry| {
        entry
            .as_object()
            .and_then(|o| o.get("implementation"))
            .is_some_and(pdd_core::discovery::valid_local_implementation)
    });
    if !has_local_kind && !has_implementation {
        return prompt_text.to_string();
    }

    let tokens = tokenize_json_bytes(body);
    if tokens.first().map(|t| t.text) != Some("{") {
        return prompt_text.to_string();
    }
    let Some(root_members) = scan_json_object_members(&tokens, 0) else {
        return prompt_text.to_string();
    };
    let mut spans: Vec<(usize, usize)> = Vec::new();
    if has_local_kind {
        let kind_members: Vec<&JsonObjMember> =
            root_members.iter().filter(|m| m.key == "kind").collect();
        if kind_members.len() != 1
            || !tokens
                .get(kind_members[0].val_pos)
                .is_some_and(|t| t.text.starts_with('"'))
        {
            return prompt_text.to_string();
        }
        spans.push(json_member_remove_span(kind_members[0]));
    }
    if has_implementation {
        let entries_members: Vec<&JsonObjMember> =
            root_members.iter().filter(|m| m.key == "entries").collect();
        if entries_members.len() != 1
            || tokens.get(entries_members[0].val_pos).map(|t| t.text) != Some("[")
        {
            return prompt_text.to_string();
        }
        let Some(item_positions) = scan_json_array_items(&tokens, entries_members[0].val_pos)
        else {
            return prompt_text.to_string();
        };
        for item_pos in item_positions {
            if tokens.get(item_pos).map(|t| t.text) != Some("{") {
                continue;
            }
            let Some(entry_members) = scan_json_object_members(&tokens, item_pos) else {
                return prompt_text.to_string();
            };
            let impl_members: Vec<&JsonObjMember> = entry_members
                .iter()
                .filter(|m| m.key == "implementation")
                .collect();
            if impl_members.len() > 1 {
                return prompt_text.to_string();
            }
            if impl_members.len() == 1 {
                spans.push(json_member_remove_span(impl_members[0]));
            }
        }
    }
    if spans.is_empty() {
        return prompt_text.to_string();
    }
    spans.sort_by_key(|a| std::cmp::Reverse(a.0));
    let mut projected = body.to_string();
    for (start, end) in spans {
        projected.replace_range(start..end, "");
    }
    format!(
        "{}{}{}",
        &prompt_text[..blk.json_start()],
        projected,
        &prompt_text[blk.json_end()..]
    )
}

fn pax_record(key: &str, value: &str) -> Vec<u8> {
    let body = format!(" {key}={value}\n");
    let mut length = body.len() + 1;
    loop {
        let candidate = format!("{length}{body}");
        if candidate.len() == length {
            return candidate.into_bytes();
        }
        length += 1;
    }
}

fn write_tar_header_raw(buf: &mut Vec<u8>, name: &str, size: u64, typeflag: u8) {
    let mut header = [0u8; 512];
    let name_bytes = name.as_bytes();
    let copy_len = name_bytes.len().min(100);
    header[..copy_len].copy_from_slice(&name_bytes[..copy_len]);

    header[100..108].copy_from_slice(b"0000600\0");
    header[108..116].copy_from_slice(b"0000000\0");
    header[116..124].copy_from_slice(b"0000000\0");
    let size_str = format!("{size:011o}\0");
    header[124..136].copy_from_slice(&size_str.as_bytes()[..12]);
    header[136..148].copy_from_slice(b"00000000000\0");
    header[148..156].fill(b' ');
    header[156] = typeflag;
    header[257..263].copy_from_slice(b"ustar\0");
    header[263..265].copy_from_slice(b"00");
    header[329..337].copy_from_slice(b"0000000\0");
    header[337..345].copy_from_slice(b"0000000\0");

    let chksum: u32 = header.iter().map(|&b| b as u32).sum();
    let chk_str = format!("{chksum:06o}\0 ");
    header[148..156].copy_from_slice(chk_str.as_bytes());
    buf.extend_from_slice(&header);
}

fn write_tar_header(buf: &mut Vec<u8>, name: &str, size: u64, typeflag: u8) {
    let needs_pax = name.len() > 100 || !name.bytes().all(|b| (0x20..=0x7e).contains(&b));
    if needs_pax {
        let record = pax_record("path", name);
        write_tar_header_raw(buf, "PaxHeader", record.len() as u64, b'x');
        buf.extend_from_slice(&record);
        let pad = (512 - (record.len() % 512)) % 512;
        buf.resize(buf.len() + pad, 0);
        let sanitized: String = name
            .chars()
            .map(|c| {
                if (0x20..=0x7e).contains(&(c as u32)) {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        let tail = if sanitized.len() > 100 {
            &sanitized[sanitized.len() - 100..]
        } else {
            &sanitized
        };
        write_tar_header_raw(buf, tail, size, typeflag);
    } else {
        write_tar_header_raw(buf, name, size, typeflag);
    }
}

/// Build a deterministic POSIX ustar TAR archive from captured files.
pub fn build_tar_archive(files: &[CapturedFile]) -> Vec<u8> {
    build_tar_entries(files)
}

fn build_tar_entries<'a>(files: impl IntoIterator<Item = &'a CapturedFile>) -> Vec<u8> {
    let mut sorted: Vec<&CapturedFile> = files.into_iter().collect();
    sorted.sort_by(|a, b| a.path.cmp(&b.path));

    let mut out = Vec::new();
    for file in sorted {
        write_tar_header(&mut out, &file.path, file.bytes.len() as u64, b'0');
        out.extend_from_slice(&file.bytes);
        let rem = file.bytes.len() % 512;
        if rem != 0 {
            out.resize(out.len() + (512 - rem), 0);
        }
    }
    out.resize(out.len() + 1024, 0);
    out
}

/// Build a `multipart/form-data` request body carrying `request` (JSON) and `source` (TAR).
/// Split `clause_table` into its own `multipart/form-data` part when inline request JSON
/// exceeds 60,000 bytes (`@promptdriven/runtime-client@1.2.3` PR #164).
pub const INLINE_REQUEST_CLAUSE_SPLIT_BYTES: usize = 60_000;

pub fn build_multipart_request(request_json: &Value, tar_bytes: &[u8]) -> (String, Vec<u8>) {
    let boundary = format!("----pdd-boundary-{}", Uuid::new_v4().simple());
    let full_bytes = serde_json::to_vec(request_json).unwrap_or_else(|_| b"{}".to_vec());
    let (req_bytes, clause_bytes) = if full_bytes.len() > INLINE_REQUEST_CLAUSE_SPLIT_BYTES {
        if let Some(obj) = request_json.as_object() {
            if let Some(ct) = obj.get("clause_table").filter(|v| !v.is_null()) {
                let mut rest = obj.clone();
                rest.remove("clause_table");
                let r = serde_json::to_vec(&Value::Object(rest)).unwrap_or_else(|_| b"{}".to_vec());
                let c = serde_json::to_vec(ct).unwrap_or_else(|_| b"null".to_vec());
                (r, Some(c))
            } else {
                (full_bytes, None)
            }
        } else {
            (full_bytes, None)
        }
    } else {
        (full_bytes, None)
    };
    let extra_clause_len = clause_bytes.as_ref().map_or(0, |b| b.len() + 192);
    let mut body = Vec::with_capacity(req_bytes.len() + extra_clause_len + tar_bytes.len() + 512);

    body.extend_from_slice(format!("--{boundary}\r\n").as_bytes());
    body.extend_from_slice(
        b"Content-Disposition: form-data; name=\"request\"; filename=\"request.json\"\r\n",
    );
    body.extend_from_slice(b"Content-Type: application/json\r\n\r\n");
    body.extend_from_slice(&req_bytes);
    body.extend_from_slice(b"\r\n");

    if let Some(cbytes) = clause_bytes {
        body.extend_from_slice(format!("--{boundary}\r\n").as_bytes());
        body.extend_from_slice(
            b"Content-Disposition: form-data; name=\"clause_table\"; filename=\"clause_table.json\"\r\n",
        );
        body.extend_from_slice(b"Content-Type: application/json\r\n\r\n");
        body.extend_from_slice(&cbytes);
        body.extend_from_slice(b"\r\n");
    }

    body.extend_from_slice(format!("--{boundary}\r\n").as_bytes());
    body.extend_from_slice(
        b"Content-Disposition: form-data; name=\"source\"; filename=\"source.tar\"\r\n",
    );
    body.extend_from_slice(b"Content-Type: application/x-tar\r\n\r\n");
    body.extend_from_slice(tar_bytes);
    body.extend_from_slice(b"\r\n");

    body.extend_from_slice(format!("--{boundary}--\r\n").as_bytes());
    (format!("multipart/form-data; boundary={boundary}"), body)
}

/// Build a `multipart/form-data` payload for batched `POST /v1/blobs` (`blob-sync-v1`).
pub fn build_multipart_blobs(items: &[(&str, &[u8])]) -> (String, Vec<u8>) {
    let boundary = format!("----pdd-blob-boundary-{}", Uuid::new_v4().simple());
    let total_bytes: usize = items.iter().map(|(_, b)| b.len() + 192).sum();
    let mut body = Vec::with_capacity(total_bytes + 64);
    for (digest, bytes) in items {
        body.extend_from_slice(format!("--{boundary}\r\n").as_bytes());
        body.extend_from_slice(
            format!("Content-Disposition: form-data; name=\"{digest}\"; filename=\"{digest}\"\r\n")
                .as_bytes(),
        );
        body.extend_from_slice(b"Content-Type: application/octet-stream\r\n\r\n");
        body.extend_from_slice(bytes);
        body.extend_from_slice(b"\r\n");
    }
    body.extend_from_slice(format!("--{boundary}--\r\n").as_bytes());
    (format!("multipart/form-data; boundary={boundary}"), body)
}

fn collect_contract_and_seed_refs(val: &Value, out: &mut BTreeSet<String>) {
    collect_contract_seed_sim_refs(val, out);
}

fn collect_sim_prompt_targets(val: Option<&Value>, out: &mut Vec<String>) {
    let Some(v) = val else {
        return;
    };
    let mut inspect_binding = |binding: &Value| {
        if let Some(bo) = binding.as_object() {
            for key in ["target", "prompt_path"] {
                if let Some(p) = bo.get(key).and_then(Value::as_str) {
                    if p.ends_with(".prompt.md") {
                        out.push(p.to_string());
                    }
                }
            }
        }
    };
    if let Some(obj) = v.as_object() {
        for binding in obj.values() {
            inspect_binding(binding);
        }
    } else if let Some(arr) = v.as_array() {
        for row in arr {
            if let Some(binding) = row.get("binding") {
                inspect_binding(binding);
            }
        }
    }
}

fn git_head_blob_oids(root: &Path, commit: &str, paths: &[String]) -> HashMap<String, String> {
    if commit.is_empty() || paths.is_empty() {
        return HashMap::new();
    }
    let mut args = vec![
        "ls-tree".to_string(),
        "-z".to_string(),
        commit.to_string(),
        "--".to_string(),
    ];
    for p in paths {
        args.push(p.clone());
    }
    let env = BTreeMap::new();
    let out = run_direct_command("git", &args, root, &env, 10_000);
    if out.spawn_error().is_some() || out.exit_code() != Some(0) {
        return HashMap::new();
    }
    let mut map = HashMap::new();
    for rec in out.stdout().split('\0') {
        if let Some((meta, path)) = rec.split_once('\t') {
            let parts: Vec<&str> = meta.split_whitespace().collect();
            if parts.len() >= 3 && parts[1] == "blob" && parts[0] != "120000" {
                map.insert(path.to_string(), parts[2].to_ascii_lowercase());
            }
        }
    }
    map
}

fn git_blob_oid(raw_bytes: &[u8], commit: &str) -> String {
    let header = format!("blob {}\0", raw_bytes.len());
    if commit.len() == 64 {
        let mut h = Sha256::new();
        h.update(header.as_bytes());
        h.update(raw_bytes);
        hex::encode(h.finalize())
    } else {
        // Compute Git SHA-1 blob OID via `git hash-object --stdin` or fallback.
        // We compute SHA-1 cleanly in pure Rust below to avoid spawning per file.
        sha1_git_blob(header.as_bytes(), raw_bytes)
    }
}

fn sha1_git_blob(header: &[u8], body: &[u8]) -> String {
    let mut h0: u32 = 0x67452301;
    let mut h1: u32 = 0xEFCDAB89;
    let mut h2: u32 = 0x98BADCFE;
    let mut h3: u32 = 0x10325476;
    let mut h4: u32 = 0xC3D2E1F0;

    let total_len = (header.len() + body.len()) as u64;
    let mut data = Vec::with_capacity(header.len() + body.len() + 72);
    data.extend_from_slice(header);
    data.extend_from_slice(body);
    data.push(0x80);
    while (data.len() % 64) != 56 {
        data.push(0);
    }
    data.extend_from_slice(&(total_len * 8).to_be_bytes());

    for chunk in data.as_chunks::<64>().0 {
        let mut w = [0u32; 80];
        for (i, word) in chunk.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*word);
        }
        for i in 16..80 {
            w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        }
        let (mut a, mut b, mut c, mut d, mut e) = (h0, h1, h2, h3, h4);
        for (i, &wi) in w.iter().enumerate() {
            let (f, k) = match i {
                0..=19 => ((b & c) | ((!b) & d), 0x5A827999u32),
                20..=39 => (b ^ c ^ d, 0x6ED9EBA1u32),
                40..=59 => ((b & c) | (b & d) | (c & d), 0x8F1BBCDCu32),
                _ => (b ^ c ^ d, 0xCA62C1D6u32),
            };
            let temp = a
                .rotate_left(5)
                .wrapping_add(f)
                .wrapping_add(e)
                .wrapping_add(k)
                .wrapping_add(wi);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = temp;
        }
        h0 = h0.wrapping_add(a);
        h1 = h1.wrapping_add(b);
        h2 = h2.wrapping_add(c);
        h3 = h3.wrapping_add(d);
        h4 = h4.wrapping_add(e);
    }
    format!("{h0:08x}{h1:08x}{h2:08x}{h3:08x}{h4:08x}")
}

pub struct CaptureSourceOptions<'a> {
    pub tests: Option<&'a [String]>,
    pub extra_paths: &'a [String],
    pub extra_files: &'a [CapturedFile],
    pub app_map: Option<&'a str>,
    pub exclude_fixture_projects: bool,
}

impl<'a> Default for CaptureSourceOptions<'a> {
    fn default() -> Self {
        Self {
            tests: None,
            extra_paths: &[],
            extra_files: &[],
            app_map: None,
            exclude_fixture_projects: true,
        }
    }
}

#[derive(Default)]
struct MarkdownCapture {
    whole: HashSet<String>,
    selectors: HashMap<String, BTreeSet<String>>,
    pending: BTreeSet<String>,
}

impl MarkdownCapture {
    fn next_path(&mut self) -> Option<String> {
        self.pending.pop_first()
    }

    fn record(&mut self, path: &str, fragment: Option<String>) {
        if !path.ends_with(".md") || path.ends_with(".prompt.md") || self.whole.contains(path) {
            return;
        }
        let changed = if let Some(fragment) = fragment {
            self.selectors
                .entry(path.to_string())
                .or_default()
                .insert(fragment)
        } else {
            self.whole.insert(path.to_string())
        };
        if changed {
            self.pending.insert(path.to_string());
        }
    }

    fn selectors(&self, path: &str) -> Option<Vec<String>> {
        if self.whole.contains(path) {
            return None;
        }
        self.selectors
            .get(path)
            .map(|selectors| selectors.iter().cloned().collect())
    }

    fn scan_text(&mut self, path: &str, text: String) -> String {
        let Some(selectors) = self.selectors(path) else {
            return text;
        };
        if let Some(excerpt) = project_contract(&text, &selectors) {
            excerpt
        } else {
            self.whole.insert(path.to_string());
            text
        }
    }
}

const EXACT_CHECK_OPS: &[&str] = &[
    "equals",
    "not_equals",
    "one_of",
    "count",
    "integer_relation",
    "at_most",
    "at_least",
    "lt",
    "lte",
    "gt",
    "gte",
    "not_contains",
    "all_in",
    "equals_ignore_case",
];

const CHECK_TARGETS: &[&str] = &["result", "world", "calls", "error", "input"];

pub fn is_exact_check_obj(check: &serde_json::Map<String, Value>) -> bool {
    let op = check.get("op").and_then(Value::as_str).unwrap_or("");
    EXACT_CHECK_OPS.contains(&op) || (check.contains_key("html") && op == "exists")
}

fn is_valid_json_pointer(path: &str) -> bool {
    if path.is_empty() {
        return true;
    }
    if !path.starts_with('/') {
        return false;
    }
    let bytes = path.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'~' {
            match bytes.get(i + 1) {
                Some(b'0' | b'1') => i += 2,
                _ => return false,
            }
        } else {
            i += 1;
        }
    }
    true
}

fn is_ordinary_inexact_check(check: &serde_json::Map<String, Value>) -> bool {
    let op = check.get("op").and_then(Value::as_str).unwrap_or("");
    let target = check.get("target").and_then(Value::as_str).unwrap_or("");
    let Some(path) = check.get("path").and_then(Value::as_str) else {
        return false;
    };
    matches!(op, "exists" | "contains")
        && CHECK_TARGETS.contains(&target)
        && is_valid_json_pointer(path)
        && (op != "contains" || check.contains_key("value"))
}

/// Compute the capture-time criterion plan for a v1 scenario against its Story's criteria,
/// matching `runtime-preflight.mjs::criterionPlan`.
pub fn compute_criterion_plan(
    doc: &serde_json::Map<String, Value>,
    story: &[String],
) -> Option<CapturedCriterionPlan> {
    let criteria_arr = doc.get("criteria").and_then(Value::as_array)?;
    let steps = doc.get("steps").and_then(Value::as_array)?;
    if criteria_arr.is_empty() || doc.contains_key("criteria_scope") {
        return None;
    }
    if let Some(ex) = doc.get("check_exemptions") {
        if !ex.as_array().is_some_and(Vec::is_empty) {
            return None;
        }
    }
    let mut declared: HashSet<String> = HashSet::new();
    let mut remaining: Vec<&str> = story.iter().map(String::as_str).collect();
    let mut criteria: Vec<(String, String)> = Vec::with_capacity(criteria_arr.len());
    for item in criteria_arr {
        let obj = item.as_object()?;
        if obj.len() != 2 {
            return None;
        }
        let id = obj
            .get("id")
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())?;
        let text = obj.get("text").and_then(Value::as_str)?;
        if !declared.insert(id.to_string()) {
            return None;
        }
        let pos = remaining.iter().position(|t| *t == text)?;
        remaining.remove(pos);
        criteria.push((id.to_string(), text.to_string()));
    }

    let mut assigned: HashSet<String> = HashSet::new();
    let mut exact: HashSet<String> = HashSet::new();
    for step in steps {
        if let Some(checks) = step.get("checks").and_then(Value::as_array) {
            for chk_val in checks {
                let chk = chk_val.as_object()?;
                let cid = chk.get("criterion_id").and_then(Value::as_str)?;
                if !declared.contains(cid) {
                    return None;
                }
                assigned.insert(cid.to_string());
                if is_exact_check_obj(chk) {
                    exact.insert(cid.to_string());
                }
            }
        }
    }
    for step in steps {
        if let Some(checks) = step.get("checks").and_then(Value::as_array) {
            for chk_val in checks {
                let chk = chk_val.as_object()?;
                let cid = chk
                    .get("criterion_id")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                if !exact.contains(cid) && !is_ordinary_inexact_check(chk) {
                    return None;
                }
            }
        }
    }

    let mut not_checked: Vec<NotCheckedCriterion> = Vec::new();
    for (id, text) in &criteria {
        if !exact.contains(id) {
            let reason = if assigned.contains(id) {
                "no exact check is assigned"
            } else {
                "no check is assigned"
            };
            not_checked.push(NotCheckedCriterion {
                criterion_id: id.clone(),
                text: text.clone(),
                reason: reason.to_string(),
            });
        }
    }

    let mut unmatched: Vec<String> = criteria.iter().map(|(_, t)| t.clone()).collect();
    let mut used: HashSet<String> = criteria.iter().map(|(id, _)| id.clone()).collect();
    let story_path = doc
        .get("story_path")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty());
    let use_content_ids = story_path.is_some()
        && !criteria.is_empty()
        && criteria.iter().all(|(id, _)| id.starts_with("ac-sha256-"));

    for (index, text) in story.iter().enumerate() {
        if let Some(at) = unmatched.iter().position(|t| t == text) {
            unmatched.remove(at);
            continue;
        }
        let base = if use_content_ids {
            let sp = story_path.expect("checked");
            let digest = sha256_hex(format!("{sp}\0{text}").as_bytes());
            format!("ac-sha256-{}", &digest[..48])
        } else {
            format!("ac-{}", index + 1)
        };
        let mut id = base.clone();
        let mut n = 2usize;
        while used.contains(&id) {
            id = format!("{base}-{n}");
            n += 1;
        }
        used.insert(id.clone());
        criteria.push((id.clone(), text.clone()));
        not_checked.push(NotCheckedCriterion {
            criterion_id: id,
            text: text.clone(),
            reason: "the test has no criterion for this Story item".to_string(),
        });
    }

    let checked = criteria.len().saturating_sub(not_checked.len());
    Some(CapturedCriterionPlan {
        criteria,
        not_checked,
        checked,
    })
}

pub fn capture_source(
    root: &Path,
    opts: &CaptureSourceOptions<'_>,
) -> Result<CapturedSource, CaptureError> {
    let real_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let found = discover_project(&real_root, opts.exclude_fixture_projects)
        .map_err(|e| CaptureError::new(e.exit_code(), e.code(), e.message()))?;

    let mut needed_paths: BTreeSet<String> = BTreeSet::new();
    let mut prompt_queue: VecDeque<String> = VecDeque::new();
    let mut visited_prompts: HashSet<String> = HashSet::new();
    let mut markdown = MarkdownCapture::default();
    let mut compiled_overrides: HashMap<String, (Vec<u8>, Vec<u8>)> = HashMap::new();
    let mut criterion_plans: BTreeMap<String, CapturedCriterionPlan> = BTreeMap::new();
    let mut warnings = found.warnings().to_vec();

    // Select tests.
    let selected_tests = match opts.tests {
        None => found.tests().to_vec(),
        Some([]) => Vec::new(),
        Some(words) => {
            let sel = select_tests(&found, words);
            sel.selected().to_vec()
        }
    };

    let mut app_map_paths: BTreeSet<String> = BTreeSet::new();
    for test in &selected_tests {
        let test_path = test.path();
        if !found.workspace().allows(test_path) {
            return Err(CaptureError::new(
                4,
                "workspace-path-outside",
                format!("{test_path} is outside pdd-workspace.json."),
            ));
        }
        let raw_bytes =
            match read_regular_bytes(&real_root, test_path, DEFAULT_MAX_FILE_BYTES, false) {
                ReadStatus::Ok(b) => b,
                _ => {
                    return Err(CaptureError::new(
                        4,
                        "source-unreadable",
                        format!("{test_path} could not be read."),
                    ));
                }
            };
        let raw_text = String::from_utf8(raw_bytes.clone()).map_err(|_| {
            CaptureError::new(
                4,
                "source-unreadable",
                format!("{test_path} is not valid UTF-8."),
            )
        })?;

        let mut parsed_doc = serde_json::from_str::<Value>(&raw_text).ok();
        let mut effective_story = parsed_doc
            .as_ref()
            .and_then(|d| d.get("story_path"))
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .map(String::from)
            .or_else(|| test.story_path().map(String::from));

        if let Some(ref sp) = effective_story {
            if found.visible_set().contains(sp) && found.workspace().allows(sp) {
                needed_paths.insert(sp.clone());
            }
        }

        if let Some(ref doc) = parsed_doc {
            if needs_scenario_compile(doc) {
                let story_source = effective_story.as_deref().and_then(|sp| {
                    found.visible_set().contains(sp).then(|| {
                        match read_regular_bytes(&real_root, sp, DEFAULT_MAX_FILE_BYTES, false) {
                            ReadStatus::Ok(b) => String::from_utf8(b).ok(),
                            _ => None,
                        }
                    })?
                });
                let compiled = compile_scenario_text(
                    &raw_text,
                    test_path,
                    test.story_path(),
                    story_source.as_deref(),
                )
                .map_err(|e| {
                    CaptureError::new(4, "invalid-scenario", format!("{test_path}: {e}"))
                })?;
                if let Some(refusal) = compiled.refusal() {
                    return Err(CaptureError::new(
                        4,
                        refusal.code(),
                        format!("{test_path}: {}: {}", refusal.section(), refusal.message()),
                    ));
                }
                for w in compiled.warnings() {
                    warnings.push(w.message().to_string());
                }
                if compiled.changed() {
                    let compiled_bytes = compiled.text().as_bytes().to_vec();
                    compiled_overrides
                        .insert(test_path.to_string(), (raw_bytes.clone(), compiled_bytes));
                }
                parsed_doc = Some(compiled.doc().clone());
                if effective_story.is_none() {
                    effective_story = compiled
                        .doc()
                        .get("story_path")
                        .and_then(Value::as_str)
                        .map(String::from);
                    if let Some(ref sp) = effective_story {
                        if found.visible_set().contains(sp) && found.workspace().allows(sp) {
                            needed_paths.insert(sp.clone());
                        }
                    }
                }
            }
        }

        // Expand `$simulation` and `$seed` pointers inline on scenarios (`contract-refs.mjs`).
        if let Some(scenario_text) = compiled_overrides
            .get(test_path)
            .and_then(|(_, cb)| String::from_utf8(cb.clone()).ok())
            .or_else(|| {
                match read_regular_bytes(&real_root, test_path, DEFAULT_MAX_FILE_BYTES, false) {
                    ReadStatus::Ok(b) => String::from_utf8(b).ok(),
                    _ => None,
                }
            })
        {
            if scenario_text.contains("$simulation") || scenario_text.contains("$seed") {
                match expand_source(
                    &real_root,
                    test_path,
                    &scenario_text,
                    ExpandFormat::Scenario,
                ) {
                    Ok(expanded) if !expanded.references.is_empty() => {
                        let raw_disk = compiled_overrides
                            .get(test_path)
                            .map(|(raw, _)| raw.clone())
                            .unwrap_or_else(|| scenario_text.as_bytes().to_vec());
                        let exp_bytes = expanded.text.as_bytes().to_vec();
                        if let Ok(exp_doc) = serde_json::from_str::<Value>(&expanded.text) {
                            parsed_doc = Some(exp_doc);
                        }
                        compiled_overrides.insert(test_path.to_string(), (raw_disk, exp_bytes));
                    }
                    Ok(_) => {}
                    Err(err) => {
                        return Err(CaptureError::new(4, err.code, err.message));
                    }
                }
            }
        }

        // Capture-time criterion-plan normalization (`runtime-preflight.mjs::expandScenarioSource`):
        // reject user-authored `criteria_scope` / non-empty `check_exemptions`, reject scenarios
        // with zero exact checks, and serialize generated `check_exemptions` for criteria omitted
        // from this split scenario file so hosted lint/check accepts sibling slices while local
        // Story-level reconciliation enforces full Story coverage.
        if let Some(Value::Object(ref obj)) = parsed_doc {
            if obj.get("schema_version").and_then(Value::as_str) == Some(V1_SCENARIO_SCHEMA) {
                if let Some(refusal) = partial_test_refusal(obj, test_path) {
                    return Err(CaptureError::new(
                        4,
                        refusal.code(),
                        format!("{test_path}: {}", refusal.message()),
                    ));
                }
                let has_steps = obj
                    .get("steps")
                    .and_then(Value::as_array)
                    .is_some_and(|s| !s.is_empty());
                let story_path_opt = obj
                    .get("story_path")
                    .and_then(Value::as_str)
                    .filter(|s| !s.is_empty())
                    .or(effective_story.as_deref());
                if has_steps {
                    if let Some(sp) = story_path_opt {
                        let story_source = found
                            .visible_set()
                            .contains(sp)
                            .then(|| {
                                match read_regular_bytes(
                                    &real_root,
                                    sp,
                                    DEFAULT_MAX_FILE_BYTES,
                                    false,
                                ) {
                                    ReadStatus::Ok(b) => String::from_utf8(b).ok(),
                                    _ => None,
                                }
                            })
                            .flatten();
                        if let Some(ref story_text) = story_source {
                            let story_items = extract_story_criteria(Some(story_text));
                            if !story_items.is_empty() {
                                if let Some(plan) = compute_criterion_plan(obj, &story_items) {
                                    let orig_criteria_len = obj
                                        .get("criteria")
                                        .and_then(Value::as_array)
                                        .map_or(0, Vec::len);
                                    let needs_rewrite = plan.checked > 0
                                        && (!plan.not_checked.is_empty()
                                            || plan.criteria.len() != orig_criteria_len);
                                    if needs_rewrite {
                                        let base_text = compiled_overrides
                                            .get(test_path)
                                            .and_then(|(_, cb)| String::from_utf8(cb.clone()).ok())
                                            .unwrap_or_else(|| raw_text.clone());
                                        let mut updated = obj.clone();
                                        let criteria_vals: Vec<Value> = plan
                                            .criteria
                                            .iter()
                                            .map(|(id, text)| {
                                                serde_json::json!({ "id": id, "text": text })
                                            })
                                            .collect();
                                        updated.insert(
                                            "criteria".to_string(),
                                            Value::Array(criteria_vals),
                                        );
                                        if !plan.not_checked.is_empty() {
                                            let exemptions: Vec<Value> = plan
                                                .not_checked
                                                .iter()
                                                .map(|item| {
                                                    serde_json::json!({
                                                        "criterion_id": item.criterion_id,
                                                        "reason": "out-of-scope",
                                                        "detail": item.reason,
                                                    })
                                                })
                                                .collect();
                                            updated.insert(
                                                "check_exemptions".to_string(),
                                                Value::Array(exemptions),
                                            );
                                        }
                                        let updated_val = Value::Object(updated);
                                        let serialized =
                                            stringify_value_js_pretty(&base_text, &updated_val);
                                        compiled_overrides.insert(
                                            test_path.to_string(),
                                            (raw_bytes.clone(), serialized.into_bytes()),
                                        );
                                        parsed_doc = Some(updated_val);
                                    }
                                    criterion_plans.insert(test_path.to_string(), plan);
                                }
                            }
                        }
                    }
                }
            }
        }

        needed_paths.insert(test_path.to_string());
        if let Some(ref doc) = parsed_doc {
            collect_contract_and_seed_refs(doc, &mut needed_paths);
            if let Some(ep) = doc.get("entry_path").and_then(Value::as_str) {
                if ep.ends_with(".prompt.md") && visited_prompts.insert(ep.to_string()) {
                    prompt_queue.push_back(ep.to_string());
                }
            }
            if let Some(eps) = doc.get("entry_paths").and_then(Value::as_array) {
                for ep in eps.iter().filter_map(Value::as_str) {
                    if ep.ends_with(".prompt.md") && visited_prompts.insert(ep.to_string()) {
                        prompt_queue.push_back(ep.to_string());
                    }
                }
            }
            let mut sim_targets = Vec::new();
            collect_sim_prompt_targets(doc.get("simulation"), &mut sim_targets);
            if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
                for step in steps {
                    if let Some(ep) = step
                        .as_object()
                        .and_then(|o| o.get("entry_path"))
                        .and_then(Value::as_str)
                    {
                        if ep.ends_with(".prompt.md") && visited_prompts.insert(ep.to_string()) {
                            prompt_queue.push_back(ep.to_string());
                        }
                    }
                    collect_sim_prompt_targets(step.get("simulation_overrides"), &mut sim_targets);
                }
            }
            for st in sim_targets {
                if visited_prompts.insert(st.clone()) {
                    prompt_queue.push_back(st);
                }
            }
            if let Some(ctx) = doc.get("context").and_then(Value::as_array) {
                for item in ctx {
                    let p = item.as_str().or_else(|| {
                        item.as_object()
                            .and_then(|o| o.get("prompt_path"))
                            .and_then(Value::as_str)
                    });
                    if let Some(p) = p {
                        if p.ends_with(".prompt.md") && visited_prompts.insert(p.to_string()) {
                            prompt_queue.push_back(p.to_string());
                        } else if found.visible_set().contains(p) && found.workspace().allows(p) {
                            needed_paths.insert(p.to_string());
                        }
                    }
                    if let Some(paths) = item
                        .as_object()
                        .and_then(|o| o.get("paths"))
                        .and_then(Value::as_array)
                    {
                        for raw_p in paths.iter().filter_map(Value::as_str) {
                            if raw_p.ends_with(".prompt.md")
                                && visited_prompts.insert(raw_p.to_string())
                            {
                                prompt_queue.push_back(raw_p.to_string());
                            } else if found.visible_set().contains(raw_p)
                                && found.workspace().allows(raw_p)
                            {
                                needed_paths.insert(raw_p.to_string());
                            }
                        }
                    }
                }
            }
            if let Some(maps) = doc.get("app_maps").and_then(Value::as_array) {
                for m in maps {
                    if let Some(p) = m.as_str() {
                        if found.visible_set().contains(p) && found.workspace().allows(p) {
                            app_map_paths.insert(p.to_string());
                        }
                    }
                }
            }
        }
    }

    // Extra paths (e.g., standalone prompt execution or explicit app-map).
    for extra in opts.extra_paths {
        let clean = extra.trim().trim_start_matches("./");
        if clean.ends_with(".prompt.md") {
            if visited_prompts.insert(clean.to_string()) {
                prompt_queue.push_back(clean.to_string());
            }
        } else if found.visible_set().contains(clean) && found.workspace().allows(clean) {
            needed_paths.insert(clean.to_string());
        }
    }

    // App map discovery (test-declared app_maps plus explicit or default root app-map.json).
    let app_map_candidates: Vec<&str> = match opts.app_map {
        Some(p) => vec![p],
        None => vec!["app-map.json", "app/app-map.json"],
    };
    for cand in app_map_candidates {
        if found.visible_set().contains(cand) && found.workspace().allows(cand) {
            app_map_paths.insert(cand.to_string());
        }
    }
    for cand in &app_map_paths {
        if found.visible_set().contains(cand.as_str()) && found.workspace().allows(cand) {
            needed_paths.insert(cand.clone());
            if let ReadStatus::Ok(bytes) =
                read_regular_bytes(&real_root, cand, DEFAULT_MAX_FILE_BYTES, false)
            {
                if let Ok(val) = serde_json::from_slice::<Value>(&bytes) {
                    collect_contract_and_seed_refs(&val, &mut needed_paths);
                    let map_dir = posix_dirname(cand);
                    if let Some(screens) = val.get("screens").and_then(Value::as_array) {
                        for s in screens {
                            if let Some(so) = s.as_object() {
                                if let Some(pp) = so.get("prompt_path").and_then(Value::as_str) {
                                    if visited_prompts.insert(pp.to_string()) {
                                        prompt_queue.push_back(pp.to_string());
                                    }
                                }
                                if let Some(sheets) =
                                    so.get("stylesheets").and_then(Value::as_array)
                                {
                                    for sh in sheets {
                                        if let Some(sp) = sh.as_str() {
                                            let resolved = if found.visible_set().contains(sp) {
                                                sp.to_string()
                                            } else {
                                                join_posix(map_dir, sp)
                                            };
                                            if found.visible_set().contains(resolved.as_str())
                                                && found.workspace().allows(&resolved)
                                            {
                                                needed_paths.insert(resolved);
                                            }
                                        }
                                    }
                                }
                                if let Some(dp) = so
                                    .get("drawing")
                                    .and_then(Value::as_str)
                                    .or_else(|| so.get("svg_path").and_then(Value::as_str))
                                {
                                    let resolved = if found.visible_set().contains(dp) {
                                        dp.to_string()
                                    } else {
                                        join_posix(map_dir, dp)
                                    };
                                    if found.visible_set().contains(resolved.as_str())
                                        && found.workspace().allows(&resolved)
                                    {
                                        needed_paths.insert(resolved);
                                    }
                                }
                            }
                        }
                    }
                    if let Some(handlers) = val.get("handlers").and_then(Value::as_array) {
                        for h in handlers {
                            if let Some(pp) = h
                                .as_object()
                                .and_then(|o| o.get("handler"))
                                .and_then(Value::as_object)
                                .and_then(|o| o.get("prompt_path"))
                                .and_then(Value::as_str)
                            {
                                if visited_prompts.insert(pp.to_string()) {
                                    prompt_queue.push_back(pp.to_string());
                                }
                            }
                        }
                    }
                    if let Some(sheets) = val.get("stylesheets").and_then(Value::as_array) {
                        for sh in sheets {
                            if let Some(sp) = sh.as_str() {
                                let resolved = if found.visible_set().contains(sp) {
                                    sp.to_string()
                                } else {
                                    join_posix(map_dir, sp)
                                };
                                if found.visible_set().contains(resolved.as_str())
                                    && found.workspace().allows(&resolved)
                                {
                                    needed_paths.insert(resolved);
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Selection inputs are pinned before following authored Markdown links.
    for path in needed_paths
        .iter()
        .chain(opts.extra_files.iter().map(|file| &file.path))
    {
        markdown.record(path, None);
    }

    let mut skipped_secret_paths = BTreeSet::new();
    let mut context_paths =
        |text: &str, path: &str, scan_prose: bool, needed: &BTreeSet<String>| {
            let visible = found.visible_set();
            let mut targets =
                markdown_context_references_with_skips(text, path, visible, |secret| {
                    skipped_secret_paths.insert(secret.to_string());
                });
            targets.extend(contract_alias_references(text, path, visible));
            if scan_prose {
                targets.extend(
                    markdown_section_references(text, path, visible)
                        .into_iter()
                        .filter(|(target, _)| {
                            target.starts_with("contracts/")
                                || target == path
                                || needed.contains(target)
                        }),
                );
            }
            targets.retain(|(target, _)| {
                if is_blocked_secret_path(&target.to_ascii_lowercase()) {
                    skipped_secret_paths.insert(target.clone());
                    false
                } else {
                    found.workspace().allows(target)
                }
            });
            targets
        };
    // Scan referenced excerpts, revisiting a file when new selectors or a whole-file link arrive.
    loop {
        while let Some(prompt_path) = prompt_queue.pop_front() {
            if !found.visible_set().contains(&prompt_path)
                || !found.workspace().allows(&prompt_path)
            {
                continue;
            }
            needed_paths.insert(prompt_path.clone());
            if let Ok(pr) = read_prompt(
                &real_root,
                found.visible_set(),
                &prompt_path,
                found.workspace(),
            ) {
                for (target, fragment) in
                    context_paths(pr.text(), &prompt_path, true, &needed_paths)
                {
                    if target.ends_with(".prompt.md") {
                        if visited_prompts.insert(target.clone()) {
                            prompt_queue.push_back(target);
                        }
                    } else {
                        markdown.record(&target, fragment);
                        needed_paths.insert(target);
                    }
                }
                if let Some(iface) = pr.interface_obj() {
                    let val = Value::Object(iface.clone());
                    let mut refs = BTreeSet::new();
                    collect_contract_and_seed_refs(&val, &mut refs);
                    for target in refs {
                        if found.visible_set().contains(&target)
                            && found.workspace().allows(&target)
                        {
                            markdown.record(&target, None);
                            needed_paths.insert(target);
                        }
                    }
                    if let Some(calls) = iface.get("calls").and_then(Value::as_array) {
                        for call in calls {
                            if let Some(t) = call.get("target").and_then(Value::as_str) {
                                let dep = if t.starts_with("prompts/") {
                                    t.to_string()
                                } else {
                                    join_posix(posix_dirname(&prompt_path), t)
                                };
                                if dep.ends_with(".prompt.md")
                                    && found.visible_set().contains(&dep)
                                    && visited_prompts.insert(dep.clone())
                                {
                                    prompt_queue.push_back(dep);
                                }
                            }
                        }
                    }
                }
            }
        }
        let Some(md_path) = markdown.next_path() else {
            break;
        };
        if !found.visible_set().contains(&md_path) || !found.workspace().allows(&md_path) {
            continue;
        }
        if let ReadStatus::Ok(bytes) =
            read_regular_bytes(&real_root, &md_path, DEFAULT_MAX_FILE_BYTES, false)
        {
            if let Ok(text) = String::from_utf8(bytes) {
                let text = markdown.scan_text(&md_path, text);
                // Story context is already selected by its explicit dependency rules.
                let scan_prose = !md_path.starts_with("user_stories/");
                for (target, fragment) in context_paths(&text, &md_path, scan_prose, &needed_paths)
                {
                    if target.ends_with(".prompt.md") {
                        if visited_prompts.insert(target.clone()) {
                            prompt_queue.push_back(target);
                        }
                    } else {
                        markdown.record(&target, fragment);
                        needed_paths.insert(target);
                    }
                }
            }
        }
    }

    warnings.extend(
        skipped_secret_paths
            .into_iter()
            .map(|path| format!("Skipped linked secret path {path:?} in source upload.")),
    );
    // Build captured file map.
    let mut by_path: BTreeMap<String, CapturedFile> = BTreeMap::new();
    let mut raw_prompt_hashes: BTreeMap<String, String> = BTreeMap::new();
    for path in &needed_paths {
        if let Some((_, compiled_bytes)) = compiled_overrides.get(path) {
            by_path.insert(
                path.clone(),
                CapturedFile::new(path.clone(), compiled_bytes.clone()),
            );
            continue;
        }
        if !found.visible_set().contains(path) || !found.workspace().allows(path) {
            continue;
        }
        let raw_bytes = match read_regular_bytes(&real_root, path, DEFAULT_MAX_FILE_BYTES, false) {
            ReadStatus::Ok(b) => b,
            _ => continue,
        };
        let final_bytes = if path.ends_with(".prompt.md") {
            raw_prompt_hashes.insert(path.clone(), sha256_hex(&raw_bytes));
            match String::from_utf8(raw_bytes.clone()) {
                Ok(text) => {
                    let expanded_text = if text.contains("$contract") {
                        match expand_source(&real_root, path, &text, ExpandFormat::Prompt) {
                            Ok(exp) => exp.text,
                            Err(err) => return Err(CaptureError::new(4, err.code, err.message)),
                        }
                    } else {
                        text
                    };
                    executable_interface_text(&expanded_text).into_bytes()
                }
                Err(_) => raw_bytes,
            }
        } else if path.ends_with(".json") {
            match String::from_utf8(raw_bytes.clone()) {
                Ok(text) if text.contains("$contract") => {
                    match expand_source(&real_root, path, &text, ExpandFormat::JsonSchema) {
                        Ok(exp) => exp.text.into_bytes(),
                        Err(err) => return Err(CaptureError::new(4, err.code, err.message)),
                    }
                }
                _ => raw_bytes,
            }
        } else {
            raw_bytes
        };
        by_path.insert(path.clone(), CapturedFile::new(path.clone(), final_bytes));
    }

    for extra in opts.extra_files {
        by_path.insert(extra.path.clone(), extra.clone());
    }

    let on_demand = by_path.values().any(|file| {
        file.path.ends_with(".prompt.md")
            && std::str::from_utf8(&file.bytes).is_ok_and(uses_section_tools)
    });
    if !on_demand {
        for (path, file) in &mut by_path {
            let Some(selectors) = markdown.selectors(path) else {
                continue;
            };
            if let Ok(text) = std::str::from_utf8(&file.bytes) {
                if let Some(section) = project_contract(text, &selectors) {
                    *file = CapturedFile::new(path.clone(), section.into_bytes());
                }
            }
        }
    }

    let sources: Vec<CapturedFile> = by_path.into_values().collect();
    let prompt_texts: Vec<(&str, String)> = sources
        .iter()
        .filter(|f| f.path.ends_with(".prompt.md"))
        .filter_map(|f| {
            String::from_utf8(f.bytes.clone())
                .ok()
                .map(|t| (f.path.as_str(), t))
        })
        .collect();
    let clauses = build_clause_table(prompt_texts.iter().map(|(p, t)| (*p, t.as_str())));
    let tar_bytes = build_tar_archive(&sources);
    let sha256 = sha256_hex(&tar_bytes);

    // Compute dirty_files against HEAD (filtering compiled Short JSON files whose raw disk bytes match HEAD!).
    let source_commit = resolve_commit(&real_root, "HEAD");
    let mut dirty_files = Vec::new();
    if let Some(ref commit) = source_commit {
        let paths: Vec<String> = sources.iter().map(|s| s.path.clone()).collect();
        let head_blobs = git_head_blob_oids(&real_root, commit, &paths);
        for file in &sources {
            let disk_bytes = if let Some((raw, _)) = compiled_overrides.get(&file.path) {
                raw.as_slice()
            } else if let ReadStatus::Ok(b) =
                read_regular_bytes(&real_root, &file.path, DEFAULT_MAX_FILE_BYTES, false)
            {
                let oid = git_blob_oid(&b, commit);
                if head_blobs.get(&file.path).map(String::as_str) != Some(oid.as_str()) {
                    dirty_files.push(file.path.clone());
                }
                continue;
            } else {
                file.bytes.as_slice()
            };
            let oid = git_blob_oid(disk_bytes, commit);
            if head_blobs.get(&file.path).map(String::as_str) != Some(oid.as_str()) {
                dirty_files.push(file.path.clone());
            }
        }
    }
    dirty_files.sort();
    dirty_files.dedup();
    let source_dirty = !dirty_files.is_empty();

    Ok(CapturedSource {
        recovery: SourceRecovery {
            root: real_root,
            files: sources.into(),
            extras: Arc::new(Mutex::new(BTreeMap::new())),
            manifest_path: None,
        },
        tar_bytes,
        sha256,
        source_commit,
        dirty_files,
        source_dirty,
        warnings,
        clauses,
        raw_prompt_hashes,
        criterion_plans,
    })
}

/// Compute a single Story's own transitive dependency closure (the Story file, its test(s),
/// entry prompts, transitive prompt deps, markdown context targets, `#TypeName` contract aliases,
/// `$contract`/`$seed`/`$simulation` files, and declared app maps) without pulling in unrelated Stories.
pub fn compute_story_dependency_closure(
    root: &Path,
    story_tests: &[String],
    app_map: Option<&str>,
    exclude_fixture_projects: bool,
) -> Vec<String> {
    if story_tests.is_empty() {
        return Vec::new();
    }
    match capture_source(
        root,
        &CaptureSourceOptions {
            tests: Some(story_tests),
            extra_paths: &[],
            extra_files: &[],
            app_map,
            exclude_fixture_projects,
        },
    ) {
        Ok(cap) => cap.sources().iter().map(|f| f.path().to_string()).collect(),
        Err(_) => story_tests.to_vec(),
    }
}

/// Compute a stable per-Story source footprint hash (independent of unrelated Stories in the same batch!)
/// used as the local pass cache key (`runtime-client.mjs::storyFingerprint`).
pub fn compute_story_source_footprint(
    root: &Path,
    test_path: &str,
    app_map: Option<&str>,
    exclude_fixture_projects: bool,
) -> Option<String> {
    let single = [test_path.to_string()];
    let cap = capture_source(
        root,
        &CaptureSourceOptions {
            tests: Some(&single),
            extra_paths: &[],
            extra_files: &[],
            app_map,
            exclude_fixture_projects,
        },
    )
    .ok()?;
    Some(cap.sha256().to_string())
}
