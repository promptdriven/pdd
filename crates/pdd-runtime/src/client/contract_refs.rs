//! Pure-Rust port of `@promptdriven/runtime-client@1.1.4/src/runtime/contract-refs.mjs`.
//! Collects and expands `$contract`, `$seed`, and `$simulation` references inline
//! for prompts, JSON schemas, and scenarios with cycle detection, path-safety checks,
//! Markdown `### Heading` & JSON Pointer selection, and 10 MiB size limits.

use pdd_core::prompt_meta::interface_blocks;
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus};
use pdd_infra::path::is_canonical_repo_path;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

const MAX_EXPANDED_BYTES: usize = 10 * 1024 * 1024;

#[derive(Debug, Clone)]
pub struct ContractRefError {
    pub code: String,
    pub message: String,
}

impl ContractRefError {
    fn new(code: &str, consumer: &str, target: &str, detail: &str, chain: &[String]) -> Self {
        let chain_suffix = if chain.is_empty() {
            String::new()
        } else {
            format!(" ({})", chain.join(" -> "))
        };
        Self {
            code: code.to_string(),
            message: format!("{code}: {consumer}: {target}: {detail}{chain_suffix}"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExpandFormat {
    Prompt,
    JsonSchema,
    Scenario,
}

#[derive(Debug, Clone)]
pub struct ExpandedRef {
    pub consumer: String,
    pub source_pointer: String,
    pub target: String,
    pub kind: String,
}

#[derive(Debug, Clone)]
pub struct ExpandedSource {
    pub text: String,
    pub references: Vec<ExpandedRef>,
}

/// Collect canonical repository file paths referenced by `$contract`, `$seed`, or `$simulation`
/// (stripping any `#fragment` or `#/json/pointer`).
pub fn collect_contract_seed_sim_refs(val: &Value, out: &mut BTreeSet<String>) {
    match val {
        Value::Array(arr) => {
            for item in arr {
                collect_contract_seed_sim_refs(item, out);
            }
        }
        Value::Object(obj) => {
            for key in ["$contract", "$seed", "$simulation"] {
                if let Some(raw) = obj.get(key).and_then(Value::as_str) {
                    let path_part = raw.split('#').next().unwrap_or(raw);
                    let clean = path_part.trim().trim_start_matches("./");
                    if is_canonical_repo_path(clean) {
                        out.insert(clean.to_string());
                    }
                }
            }
            for v in obj.values() {
                collect_contract_seed_sim_refs(v, out);
            }
        }
        _ => {}
    }
}

fn is_safe_contract_path(path: &str) -> bool {
    if path.is_empty() || path.starts_with('/') || path.starts_with('~') {
        return false;
    }
    if path.contains('\\') || path.bytes().any(|b| b <= 0x1f || b == 0x7f) {
        return false;
    }
    // Reject URI scheme prefixes like `http:` or `file:`.
    if let Some((prefix, _)) = path.split_once(':') {
        if !prefix.is_empty()
            && prefix.as_bytes()[0].is_ascii_alphabetic()
            && prefix
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'+' | b'.' | b'-'))
        {
            return false;
        }
    }
    path.split('/')
        .all(|seg| !seg.is_empty() && seg != "." && seg != "..")
}

fn slug_fragment(heading: &str) -> String {
    let mut out = String::new();
    let mut prev_dash = false;
    for ch in heading.trim().to_ascii_lowercase().chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch);
            prev_dash = false;
        } else if (ch.is_whitespace() || ch == '-' || ch == '_') && !out.is_empty() && !prev_dash {
            out.push('-');
            prev_dash = true;
        }
    }
    while out.ends_with('-') {
        out.pop();
    }
    out
}

struct MdSection {
    title: String,
    blocks: Vec<String>,
}

fn parse_md_h3_sections(content: &str) -> Vec<MdSection> {
    let mut sections: Vec<MdSection> = Vec::new();
    let mut cur_title: Option<String> = None;
    let mut cur_blocks: Vec<String> = Vec::new();
    let mut in_fence = false;
    let mut fence_is_json = false;
    let mut fence_buf = String::new();

    for raw_line in content.lines() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let trimmed = line.trim_start();
        if trimmed.starts_with("```") {
            if !in_fence {
                in_fence = true;
                let lang = trimmed.trim_start_matches('`').trim().to_ascii_lowercase();
                fence_is_json = lang == "json" || lang == "jsonc";
                fence_buf.clear();
            } else {
                if fence_is_json && cur_title.is_some() {
                    cur_blocks.push(fence_buf.clone());
                }
                in_fence = false;
                fence_is_json = false;
                fence_buf.clear();
            }
            continue;
        }
        if in_fence {
            if fence_is_json {
                fence_buf.push_str(line);
                fence_buf.push('\n');
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("### ") {
            if let Some(title) = cur_title.take() {
                sections.push(MdSection {
                    title,
                    blocks: std::mem::take(&mut cur_blocks),
                });
            }
            cur_title = Some(rest.trim().to_string());
        } else if line.starts_with("# ") || line.starts_with("## ") {
            if let Some(title) = cur_title.take() {
                sections.push(MdSection {
                    title,
                    blocks: std::mem::take(&mut cur_blocks),
                });
            }
        }
    }
    if let Some(title) = cur_title {
        sections.push(MdSection {
            title,
            blocks: cur_blocks,
        });
    }
    sections
}

fn decode_json_pointer(pointer: &str) -> Result<Vec<String>, ()> {
    if pointer.is_empty() {
        return Ok(Vec::new());
    }
    if !pointer.starts_with('/') {
        return Err(());
    }
    let mut tokens = Vec::new();
    for raw in pointer[1..].split('/') {
        let mut decoded = String::with_capacity(raw.len());
        let bytes = raw.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] == b'~' {
                if i + 1 >= bytes.len() {
                    return Err(());
                }
                match bytes[i + 1] {
                    b'0' => decoded.push('~'),
                    b'1' => decoded.push('/'),
                    _ => return Err(()),
                }
                i += 2;
            } else {
                let ch = raw[i..].chars().next().ok_or(())?;
                decoded.push(ch);
                i += ch.len_utf8();
            }
        }
        tokens.push(decoded);
    }
    Ok(tokens)
}

fn escape_pointer_token(tok: &str) -> String {
    tok.replace('~', "~0").replace('/', "~1")
}

struct Expander<'a> {
    root: &'a Path,
    consumer: &'a str,
    docs: HashMap<String, String>,
    expanded_targets: HashMap<String, Value>,
    references: BTreeMap<(String, String, String, String), ExpandedRef>,
}

impl<'a> Expander<'a> {
    fn new(root: &'a Path, consumer: &'a str) -> Self {
        Self {
            root,
            consumer,
            docs: HashMap::new(),
            expanded_targets: HashMap::new(),
            references: BTreeMap::new(),
        }
    }

    fn err(&self, code: &str, target: &str, detail: &str, chain: &[String]) -> ContractRefError {
        ContractRefError::new(code, self.consumer, target, detail, chain)
    }

    fn check_size(
        &self,
        val: &Value,
        target: &str,
        chain: &[String],
    ) -> Result<(), ContractRefError> {
        let encoded = serde_json::to_string(val).unwrap_or_default();
        if encoded.len() > MAX_EXPANDED_BYTES {
            return Err(self.err(
                "contract-invalid",
                target,
                "expanded source is too big (limit 10485760 bytes)",
                chain,
            ));
        }
        Ok(())
    }

    fn load_file(
        &mut self,
        rel_path: &str,
        requested: &str,
        chain: &[String],
    ) -> Result<String, ContractRefError> {
        if let Some(cached) = self.docs.get(rel_path) {
            return Ok(cached.clone());
        }
        match read_regular_bytes(self.root, rel_path, MAX_EXPANDED_BYTES, false) {
            ReadStatus::Ok(bytes) => {
                let text = String::from_utf8(bytes).map_err(|_| {
                    self.err(
                        "contract-unsafe",
                        requested,
                        &format!("cannot safely read {rel_path}"),
                        chain,
                    )
                })?;
                self.docs.insert(rel_path.to_string(), text.clone());
                Ok(text)
            }
            ReadStatus::Missing => Err(self.err(
                "contract-missing",
                requested,
                &format!("missing file {rel_path}"),
                chain,
            )),
            ReadStatus::Symlink => {
                Err(self.err("contract-unsafe", requested, "symbolic link", chain))
            }
            ReadStatus::TooLarge => Err(self.err(
                "contract-invalid",
                requested,
                "expanded source is too big (limit 10485760 bytes)",
                chain,
            )),
            _ => Err(self.err(
                "contract-unsafe",
                requested,
                &format!("cannot safely read {rel_path}"),
                chain,
            )),
        }
    }

    fn resolve_target(
        &mut self,
        requested: &str,
        kind: &str,
        chain: &[String],
    ) -> Result<(Value, String), ContractRefError> {
        let (path, selection, has_hash) = match requested.split_once('#') {
            Some((p, s)) => (p, s, true),
            None => (requested, "", false),
        };
        if !is_safe_contract_path(path) {
            return Err(self.err(
                "contract-unsafe",
                requested,
                "use a safe repository-root path",
                chain,
            ));
        }
        if kind == "seed" && (has_hash || !path.ends_with(".json")) {
            return Err(self.err(
                "seed-invalid",
                requested,
                "seed must name a JSON file without a fragment",
                chain,
            ));
        }
        let content = self.load_file(path, requested, chain)?;
        let (value, canonical) = if path.ends_with(".md") && kind != "seed" {
            let secs = parse_md_h3_sections(&content);
            let matches: Vec<&MdSection> = secs
                .iter()
                .filter(|s| s.title == selection || slug_fragment(&s.title) == selection)
                .collect();
            if matches.is_empty() {
                return Err(self.err(
                    "contract-missing",
                    requested,
                    &format!("no ### {selection}"),
                    chain,
                ));
            }
            if matches.len() != 1 {
                return Err(self.err(
                    "contract-ambiguous",
                    requested,
                    &format!("ambiguous heading {selection}"),
                    chain,
                ));
            }
            let sec = matches[0];
            if sec.blocks.is_empty() {
                return Err(self.err(
                    "contract-missing",
                    requested,
                    &format!("no JSON record under ### {selection}"),
                    chain,
                ));
            }
            if sec.blocks.len() != 1 {
                return Err(self.err(
                    "contract-invalid",
                    requested,
                    "record needs exactly one JSON block",
                    chain,
                ));
            }
            let parsed: Value = serde_json::from_str(&sec.blocks[0]).map_err(|_| {
                self.err(
                    "contract-invalid",
                    requested,
                    "record contains invalid JSON",
                    chain,
                )
            })?;
            (parsed, format!("{path}#{}", sec.title))
        } else if path.ends_with(".json") {
            let parsed: Value = serde_json::from_str(&content).map_err(|_| {
                self.err(
                    "contract-invalid",
                    requested,
                    "file contains invalid JSON",
                    chain,
                )
            })?;
            let tokens = decode_json_pointer(selection).map_err(|_| {
                self.err("contract-invalid", requested, "invalid JSON Pointer", chain)
            })?;
            let mut cur = &parsed;
            for tok in &tokens {
                cur = match cur {
                    Value::Object(map) => map.get(tok),
                    Value::Array(arr) => tok.parse::<usize>().ok().and_then(|i| arr.get(i)),
                    _ => None,
                }
                .ok_or_else(|| {
                    self.err(
                        "contract-missing",
                        requested,
                        &format!("missing JSON Pointer {selection}"),
                        chain,
                    )
                })?;
            }
            let canon_frag = if tokens.is_empty() {
                String::new()
            } else {
                format!(
                    "/{}",
                    tokens
                        .iter()
                        .map(|t| escape_pointer_token(t))
                        .collect::<Vec<_>>()
                        .join("/")
                )
            };
            (cur.clone(), format!("{path}#{canon_frag}"))
        } else {
            return Err(self.err(
                "contract-invalid",
                requested,
                "target must be Markdown or JSON",
                chain,
            ));
        };

        if !value.is_object() {
            let code = if kind == "seed" {
                "seed-invalid"
            } else {
                "contract-invalid"
            };
            return Err(self.err(code, requested, "selected value must be an object", chain));
        }
        if chain.iter().any(|c| c == &canonical) {
            let mut cycle = chain.to_vec();
            cycle.push(canonical);
            return Err(self.err("contract-cycle", requested, "reference cycle", &cycle));
        }
        Ok((value, canonical))
    }

    fn record_ref(&mut self, pointer: &str, canonical: &str, kind: &str) {
        let key = (
            self.consumer.to_string(),
            pointer.to_string(),
            canonical.to_string(),
            kind.to_string(),
        );
        self.references.entry(key).or_insert_with(|| ExpandedRef {
            consumer: self.consumer.to_string(),
            source_pointer: pointer.to_string(),
            target: canonical.to_string(),
            kind: kind.to_string(),
        });
    }

    fn expand_schema(
        &mut self,
        value: Value,
        pointer: &str,
        chain: &[String],
        originating: Option<&str>,
    ) -> Result<Value, ContractRefError> {
        let Value::Object(mut obj) = value else {
            return Ok(value);
        };
        if let Some(contract_val) = obj.get("$contract").cloned() {
            let Some(contract_str) = contract_val.as_str() else {
                return Err(self.err(
                    "contract-invalid",
                    &contract_val.to_string(),
                    "only string title and description may accompany $contract",
                    chain,
                ));
            };
            let valid_keys = obj.iter().all(|(k, v)| {
                k == "$contract" || (matches!(k.as_str(), "title" | "description") && v.is_string())
            });
            if !valid_keys {
                return Err(self.err(
                    "contract-invalid",
                    contract_str,
                    "only string title and description may accompany $contract",
                    chain,
                ));
            }
            let origin = originating.unwrap_or(pointer);
            let (selected, canonical) = self.resolve_target(contract_str, "contract", chain)?;
            let expanded = if let Some(cached) = self.expanded_targets.get(&canonical) {
                cached.clone()
            } else {
                let mut next_chain = chain.to_vec();
                next_chain.push(canonical.clone());
                let exp = self.expand_schema(selected, origin, &next_chain, Some(origin))?;
                self.check_size(&exp, &canonical, chain)?;
                self.expanded_targets.insert(canonical.clone(), exp.clone());
                exp
            };
            self.record_ref(origin, &canonical, "contract");
            let mut result_obj = expanded.as_object().cloned().unwrap_or_default();
            for key in ["title", "description"] {
                if let Some(v) = obj.remove(key) {
                    result_obj.insert(key.to_string(), v);
                }
            }
            let result = Value::Object(result_obj);
            self.check_size(&result, &canonical, chain)?;
            return Ok(result);
        }

        // Recurse into JSON Schema child containers.
        if let Some(Value::Object(props)) = obj.remove("properties") {
            let mut out_props = Map::new();
            for (k, v) in props {
                let child_ptr = format!("{pointer}/properties/{}", escape_pointer_token(&k));
                out_props.insert(k, self.expand_schema(v, &child_ptr, chain, originating)?);
            }
            obj.insert("properties".to_string(), Value::Object(out_props));
        }
        if let Some(items) = obj.remove("items") {
            let child_ptr = format!("{pointer}/items");
            let expanded = self.expand_schema(items, &child_ptr, chain, originating)?;
            obj.insert("items".to_string(), expanded);
        }
        if let Some(addl) = obj.remove("additionalProperties") {
            let expanded = if addl.is_object() {
                let child_ptr = format!("{pointer}/additionalProperties");
                self.expand_schema(addl, &child_ptr, chain, originating)?
            } else {
                addl
            };
            obj.insert("additionalProperties".to_string(), expanded);
        }
        for comb in ["anyOf", "oneOf", "allOf"] {
            if let Some(Value::Array(arr)) = obj.remove(comb) {
                let mut out_arr = Vec::with_capacity(arr.len());
                for (idx, child) in arr.into_iter().enumerate() {
                    let child_ptr = format!("{pointer}/{comb}/{idx}");
                    out_arr.push(self.expand_schema(child, &child_ptr, chain, originating)?);
                }
                obj.insert(comb.to_string(), Value::Array(out_arr));
            }
        }
        if let Some(Value::Object(defs)) = obj.remove("$defs") {
            let mut out_defs = Map::new();
            for (k, v) in defs {
                let child_ptr = format!("{pointer}/$defs/{}", escape_pointer_token(&k));
                out_defs.insert(k, self.expand_schema(v, &child_ptr, chain, originating)?);
            }
            obj.insert("$defs".to_string(), Value::Object(out_defs));
        }

        Ok(Value::Object(obj))
    }

    fn expand_prompt_interface(&mut self, iface: &mut Value) -> Result<(), ContractRefError> {
        let Some(obj) = iface.as_object_mut() else {
            return Ok(());
        };
        if let Some(ws) = obj.remove("world_schema") {
            obj.insert(
                "world_schema".to_string(),
                self.expand_schema(ws, "/world_schema", &[], None)?,
            );
        }
        if let Some(Value::Array(entries)) = obj.remove("entries") {
            let mut out = Vec::with_capacity(entries.len());
            for (i, mut entry) in entries.into_iter().enumerate() {
                if let Some(eo) = entry.as_object_mut() {
                    for slot in ["input_schema", "result_schema"] {
                        if let Some(s) = eo.remove(slot) {
                            let ptr = format!("/entries/{i}/{slot}");
                            eo.insert(slot.to_string(), self.expand_schema(s, &ptr, &[], None)?);
                        }
                    }
                    if let Some(Value::Array(errs)) = eo.remove("errors") {
                        let mut out_errs = Vec::with_capacity(errs.len());
                        for (j, mut err_item) in errs.into_iter().enumerate() {
                            if let Some(erro) = err_item.as_object_mut() {
                                if let Some(s) = erro.remove("schema") {
                                    let ptr = format!("/entries/{i}/errors/{j}/schema");
                                    erro.insert(
                                        "schema".to_string(),
                                        self.expand_schema(s, &ptr, &[], None)?,
                                    );
                                }
                            }
                            out_errs.push(err_item);
                        }
                        eo.insert("errors".to_string(), Value::Array(out_errs));
                    }
                }
                out.push(entry);
            }
            obj.insert("entries".to_string(), Value::Array(out));
        }
        if let Some(Value::Array(resources)) = obj.remove("resources") {
            let mut out = Vec::with_capacity(resources.len());
            for (i, mut res) in resources.into_iter().enumerate() {
                if let Some(ro) = res.as_object_mut() {
                    if let Some(Value::Array(ops)) = ro.remove("operations") {
                        let mut out_ops = Vec::with_capacity(ops.len());
                        for (j, mut op) in ops.into_iter().enumerate() {
                            if let Some(oo) = op.as_object_mut() {
                                for slot in ["input_schema", "result_schema"] {
                                    if let Some(s) = oo.remove(slot) {
                                        let ptr = format!("/resources/{i}/operations/{j}/{slot}");
                                        oo.insert(
                                            slot.to_string(),
                                            self.expand_schema(s, &ptr, &[], None)?,
                                        );
                                    }
                                }
                            }
                            out_ops.push(op);
                        }
                        ro.insert("operations".to_string(), Value::Array(out_ops));
                    }
                }
                out.push(res);
            }
            obj.insert("resources".to_string(), Value::Array(out));
        }
        Ok(())
    }

    fn expand_seed(
        &mut self,
        value: Value,
        pointer: &str,
        chain: &[String],
    ) -> Result<(Value, Option<(String, Value)>), ContractRefError> {
        let Some(obj) = value.as_object() else {
            return Ok((value, None));
        };
        if !obj.contains_key("$seed") {
            return Ok((value, None));
        }
        let Some(seed_str) = obj.get("$seed").and_then(Value::as_str) else {
            return Err(self.err(
                "seed-invalid",
                &obj.get("$seed").map(Value::to_string).unwrap_or_default(),
                "invalid shared world or overrides",
                chain,
            ));
        };
        let keys_ok = obj.keys().all(|k| k == "$seed" || k == "set")
            && obj.get("set").is_none_or(Value::is_object);
        if !keys_ok {
            return Err(self.err(
                "seed-invalid",
                seed_str,
                "invalid shared world or overrides",
                chain,
            ));
        }
        let (selected, canonical) = self.resolve_target(seed_str, "seed", chain)?;
        let raw_seed_layout = self
            .load_file(seed_str, seed_str, chain)
            .ok()
            .map(|raw| (raw.trim().to_string(), selected.clone()));
        let mut next_chain = chain.to_vec();
        next_chain.push(canonical.clone());
        let (mut world, nested_layout) = self.expand_seed(selected, pointer, &next_chain)?;
        let base_layout = nested_layout.or(raw_seed_layout);
        self.record_ref(pointer, &canonical, "seed");
        self.check_size(&world, &canonical, chain)?;

        if let Some(overrides) = obj.get("set").and_then(Value::as_object) {
            for (raw_ptr, replacement) in overrides {
                let tokens = decode_json_pointer(raw_ptr).map_err(|_| {
                    self.err(
                        "seed-invalid",
                        seed_str,
                        &format!("invalid override pointer {raw_ptr}"),
                        chain,
                    )
                })?;
                if tokens.is_empty() {
                    if !replacement.is_object() {
                        return Err(self.err(
                            "seed-invalid",
                            seed_str,
                            &format!("invalid override pointer {raw_ptr}"),
                            chain,
                        ));
                    }
                    world = replacement.clone();
                    continue;
                }
                let mut parent = &mut world;
                for tok in &tokens[..tokens.len() - 1] {
                    parent = match parent {
                        Value::Object(map) => map.get_mut(tok),
                        Value::Array(arr) => tok.parse::<usize>().ok().and_then(|i| arr.get_mut(i)),
                        _ => None,
                    }
                    .ok_or_else(|| {
                        self.err(
                            "seed-invalid",
                            seed_str,
                            &format!("invalid override pointer {raw_ptr}"),
                            chain,
                        )
                    })?;
                }
                let last = tokens.last().expect("non-empty");
                match parent {
                    Value::Object(map) => {
                        map.insert(last.clone(), replacement.clone());
                    }
                    Value::Array(arr) => {
                        let idx = last
                            .parse::<usize>()
                            .ok()
                            .filter(|&i| i < arr.len())
                            .ok_or_else(|| {
                                self.err(
                                    "seed-invalid",
                                    seed_str,
                                    &format!("invalid override pointer {raw_ptr}"),
                                    chain,
                                )
                            })?;
                        arr[idx] = replacement.clone();
                    }
                    _ => {
                        return Err(self.err(
                            "seed-invalid",
                            seed_str,
                            &format!("invalid override pointer {raw_ptr}"),
                            chain,
                        ));
                    }
                }
                self.check_size(&world, &canonical, chain)?;
            }
        }
        Ok((world, base_layout))
    }

    fn expand_simulation(
        &mut self,
        requested: &str,
        pointer: &str,
        chain: &[String],
    ) -> Result<(Value, Option<(String, Value)>), ContractRefError> {
        let (value, canonical) = self.resolve_target(requested, "simulation", chain)?;
        let Some(obj) = value.as_object() else {
            return Err(self.err(
                "contract-invalid",
                requested,
                "selected value must be an object",
                chain,
            ));
        };
        let raw_sim_layout = if !requested.contains('#') && requested.ends_with(".json") {
            self.load_file(requested, requested, chain)
                .ok()
                .map(|raw| (raw.trim().to_string(), value.clone()))
        } else {
            None
        };
        let (result, layout) = if let Some(inner_ref) = obj.get("$simulation") {
            let keys_ok = obj.keys().all(|k| k == "$simulation" || k == "simulation")
                && obj.get("simulation").is_none_or(Value::is_object);
            let Some(inner_str) = inner_ref.as_str() else {
                return Err(self.err(
                    "contract-invalid",
                    requested,
                    &format!("{pointer}: invalid simulation wrapper"),
                    chain,
                ));
            };
            if !keys_ok {
                return Err(self.err(
                    "contract-invalid",
                    requested,
                    &format!("{pointer}: invalid simulation wrapper"),
                    chain,
                ));
            }
            let mut next_chain = chain.to_vec();
            next_chain.push(canonical.clone());
            let (base, inner_layout) = self.expand_simulation(inner_str, pointer, &next_chain)?;
            let mut merged = base.as_object().cloned().unwrap_or_default();
            if let Some(overrides) = obj.get("simulation").and_then(Value::as_object) {
                for (k, v) in overrides {
                    merged.insert(k.clone(), v.clone());
                }
            }
            (Value::Object(merged), inner_layout)
        } else {
            (value, raw_sim_layout)
        };
        self.check_size(&result, &canonical, chain)?;
        self.record_ref(pointer, &canonical, "simulation");
        Ok((result, layout))
    }

    fn has_references(&self) -> bool {
        !self.references.is_empty()
    }

    fn into_references(self) -> Vec<ExpandedRef> {
        self.references.into_values().collect()
    }
}

#[derive(Debug, Clone, Copy)]
struct RawJsonToken<'a> {
    start: usize,
    end: usize,
    text: &'a str,
}

fn tokenize_raw_json(input: &str) -> Vec<RawJsonToken<'_>> {
    let bytes = input.as_bytes();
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
            out.push(RawJsonToken {
                start: i,
                end: i + 1,
                text: &input[i..i + 1],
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
                        let ch_len = input[i..].chars().next().map_or(1, char::len_utf8);
                        i += ch_len;
                    }
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            out.push(RawJsonToken {
                start,
                end: i,
                text: &input[start..i],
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
        out.push(RawJsonToken {
            start,
            end: i,
            text: &input[start..i],
        });
    }
    out
}

fn skip_raw_json_value(tokens: &[RawJsonToken<'_>], pos: usize) -> Option<(usize, usize)> {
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

struct LayoutMember {
    key: String,
    key_start: usize,
    key_end: usize,
    val_start: usize,
    val_end: usize,
}

fn parse_top_object_members(text: &str) -> Option<(usize, usize, Vec<LayoutMember>)> {
    let tokens = tokenize_raw_json(text);
    if tokens.first().map(|t| t.text) != Some("{") {
        return None;
    }
    let obj_start = tokens[0].start;
    let (obj_end, _) = skip_raw_json_value(&tokens, 0)?;
    let mut members = Vec::new();
    let mut cur = 1usize;
    while cur < tokens.len() && tokens[cur].text != "}" {
        let key_tok = tokens.get(cur)?;
        if !key_tok.text.starts_with('"') || tokens.get(cur + 1).map(|t| t.text) != Some(":") {
            return None;
        }
        let val_pos = cur + 2;
        let val_tok = tokens.get(val_pos)?;
        let (val_end, next_pos) = skip_raw_json_value(&tokens, val_pos)?;
        let key: String = serde_json::from_str(key_tok.text).ok()?;
        members.push(LayoutMember {
            key,
            key_start: key_tok.start,
            key_end: key_tok.end,
            val_start: val_tok.start,
            val_end,
        });
        let after = tokens.get(next_pos)?;
        if after.text != "," {
            break;
        }
        cur = next_pos + 1;
    }
    Some((obj_start, obj_end, members))
}

/// Preserve original JSON formatting and key order for unchanged subtrees, matching
/// `contract-refs.mjs::writeJson`, while compactly serializing mutated/added leaves.
fn splice_json_with_layout(orig_text: &str, orig_val: &Value, new_val: &Value) -> String {
    if orig_val == new_val {
        return orig_text.to_string();
    }
    if let (Value::Object(o_map), Value::Object(n_map)) = (orig_val, new_val) {
        if o_map.keys().all(|k| n_map.contains_key(k)) {
            if let Some((obj_start, obj_end, entries)) = parse_top_object_members(orig_text) {
                let mut out = String::with_capacity(orig_text.len());
                let mut offset = obj_start;
                for entry in &entries {
                    out.push_str(&orig_text[offset..entry.val_start]);
                    let orig_sub = o_map.get(&entry.key);
                    let new_sub = n_map.get(&entry.key);
                    match (orig_sub, new_sub) {
                        (Some(ov), Some(nv)) if ov == nv => {
                            out.push_str(&orig_text[entry.val_start..entry.val_end]);
                        }
                        (Some(ov), Some(nv)) => {
                            out.push_str(&splice_json_with_layout(
                                &orig_text[entry.val_start..entry.val_end],
                                ov,
                                nv,
                            ));
                        }
                        _ => {
                            out.push_str(&orig_text[entry.val_start..entry.val_end]);
                        }
                    }
                    offset = entry.val_end;
                }
                let written: std::collections::HashSet<&str> =
                    entries.iter().map(|e| e.key.as_str()).collect();
                let added: Vec<(&String, &Value)> = n_map
                    .iter()
                    .filter(|(k, _)| !written.contains(k.as_str()))
                    .collect();
                if !added.is_empty() {
                    if entries.is_empty() {
                        out.push_str(&orig_text[offset..obj_start + 1]);
                        offset = obj_start + 1;
                    }
                    let first = entries.first();
                    let last = entries.last();
                    let prefix = first
                        .map(|f| &orig_text[obj_start + 1..f.key_start])
                        .unwrap_or("");
                    let colon = first
                        .map(|f| &orig_text[f.key_end..f.val_start])
                        .unwrap_or(":");
                    let separator = if entries.len() > 1 {
                        orig_text[entries[0].val_end..entries[1].key_start].to_string()
                    } else {
                        format!(",{prefix}")
                    };
                    for (idx, (k, v)) in added.iter().enumerate() {
                        if last.is_some() || idx > 0 {
                            out.push_str(&separator);
                        }
                        out.push_str(&serde_json::to_string(k).unwrap_or_default());
                        out.push_str(colon);
                        out.push_str(&serde_json::to_string(v).unwrap_or_default());
                    }
                }
                out.push_str(&orig_text[offset..obj_end]);
                return out;
            }
        }
    }
    serde_json::to_string(new_val).unwrap_or_default()
}

/// Splice top-level scenario `$simulation` and `initial_world` replacements into `orig_text`
/// while preserving all surrounding whitespace, indentation, and key order (`contract-refs.mjs:327-352`).
fn splice_scenario_top_level(
    orig_text: &str,
    sim_replacement: Option<&str>,
    world_replacement: Option<&str>,
) -> Option<String> {
    let mut working = orig_text.to_string();
    if let Some(sim_json) = sim_replacement {
        let (_, _, entries) = parse_top_object_members(&working)?;
        let has_simulation = entries.iter().any(|e| e.key == "simulation");
        let keep_idx = if has_simulation {
            None
        } else {
            entries.iter().rposition(|e| e.key == "$simulation")
        };
        let mut edits: Vec<(usize, usize, String)> = Vec::new();
        if let Some(ki) = keep_idx {
            edits.push((
                entries[ki].key_start,
                entries[ki].key_end,
                "\"simulation\"".to_string(),
            ));
        }
        let mut i = 0usize;
        while i < entries.len() {
            if entries[i].key != "$simulation" || keep_idx == Some(i) {
                i += 1;
                continue;
            }
            let first = i;
            while i + 1 < entries.len()
                && entries[i + 1].key == "$simulation"
                && keep_idx != Some(i + 1)
            {
                i += 1;
            }
            if i + 1 < entries.len() {
                edits.push((
                    entries[first].key_start,
                    entries[i + 1].key_start,
                    String::new(),
                ));
            } else if first > 0 {
                edits.push((
                    entries[first - 1].val_end,
                    entries[i].val_end,
                    String::new(),
                ));
            }
            i += 1;
        }
        edits.sort_by_key(|a| std::cmp::Reverse(a.0));
        for (start, end, repl) in edits {
            working.replace_range(start..end, &repl);
        }
        let (_, _, entries2) = parse_top_object_members(&working)?;
        if let Some(sim_entry) = entries2.iter().rfind(|e| e.key == "simulation") {
            working.replace_range(sim_entry.val_start..sim_entry.val_end, sim_json);
        }
    }
    if let Some(world_json) = world_replacement {
        let (_, _, entries) = parse_top_object_members(&working)?;
        if let Some(iw_entry) = entries.iter().rfind(|e| e.key == "initial_world") {
            working.replace_range(iw_entry.val_start..iw_entry.val_end, world_json);
        }
    }
    Some(working)
}

/// Expand inline `$contract`, `$seed`, and `$simulation` pointers for a prompt, JSON schema,
/// or scenario document (exact port of `contract-refs.mjs::expandSource`).
pub fn expand_source(
    root: &Path,
    consumer_path: &str,
    text: &str,
    format: ExpandFormat,
) -> Result<ExpandedSource, ContractRefError> {
    match format {
        ExpandFormat::Prompt => {
            if !text.contains("$contract") {
                return Ok(ExpandedSource {
                    text: text.to_string(),
                    references: Vec::new(),
                });
            }
            let blocks = interface_blocks(text);
            if blocks.len() != 1 {
                return Ok(ExpandedSource {
                    text: text.to_string(),
                    references: Vec::new(),
                });
            }
            let blk = &blocks[0];
            let json_slice = &text[blk.json_start()..blk.json_end()];
            if !json_slice.contains("$contract") {
                return Ok(ExpandedSource {
                    text: text.to_string(),
                    references: Vec::new(),
                });
            }
            let Ok(mut iface) = serde_json::from_str::<Value>(json_slice) else {
                return Ok(ExpandedSource {
                    text: text.to_string(),
                    references: Vec::new(),
                });
            };
            let mut exp = Expander::new(root, consumer_path);
            exp.expand_prompt_interface(&mut iface)?;
            if !exp.has_references() {
                return Ok(ExpandedSource {
                    text: text.to_string(),
                    references: Vec::new(),
                });
            }
            let rendered = serde_json::to_string_pretty(&iface).unwrap_or_default();
            let effective = format!(
                "{}{}{}",
                &text[..blk.json_start()],
                rendered,
                &text[blk.json_end()..]
            );
            if effective.len() > MAX_EXPANDED_BYTES {
                return Err(exp.err(
                    "contract-invalid",
                    consumer_path,
                    "expanded source is too big (limit 10485760 bytes)",
                    &[],
                ));
            }
            Ok(ExpandedSource {
                text: effective,
                references: exp.into_references(),
            })
        }
        ExpandFormat::JsonSchema => {
            if !text.contains("$contract") {
                return Ok(ExpandedSource {
                    text: text.to_string(),
                    references: Vec::new(),
                });
            }
            let Ok(doc) = serde_json::from_str::<Value>(text) else {
                return Ok(ExpandedSource {
                    text: text.to_string(),
                    references: Vec::new(),
                });
            };
            let mut exp = Expander::new(root, consumer_path);
            let expanded = exp.expand_schema(doc, "", &[], None)?;
            if !exp.has_references() {
                return Ok(ExpandedSource {
                    text: text.to_string(),
                    references: Vec::new(),
                });
            }
            let effective = format!(
                "{}\n",
                serde_json::to_string_pretty(&expanded).unwrap_or_default()
            );
            if effective.len() > MAX_EXPANDED_BYTES {
                return Err(exp.err(
                    "contract-invalid",
                    consumer_path,
                    "expanded source is too big (limit 10485760 bytes)",
                    &[],
                ));
            }
            Ok(ExpandedSource {
                text: effective,
                references: exp.into_references(),
            })
        }
        ExpandFormat::Scenario => {
            if !text.contains("$simulation") && !text.contains("$seed") {
                return Ok(ExpandedSource {
                    text: text.to_string(),
                    references: Vec::new(),
                });
            }
            let Ok(mut doc) = serde_json::from_str::<Value>(text) else {
                return Ok(ExpandedSource {
                    text: text.to_string(),
                    references: Vec::new(),
                });
            };
            let mut exp = Expander::new(root, consumer_path);
            let mut sim_rendered: Option<String> = None;
            let mut world_rendered: Option<String> = None;
            if let Some(obj) = doc.as_object_mut() {
                if let Some(sim_ref) = obj.remove("$simulation") {
                    let Some(sim_str) = sim_ref.as_str() else {
                        return Err(exp.err(
                            "contract-invalid",
                            &sim_ref.to_string(),
                            "/$simulation: reference must be a string",
                            &[],
                        ));
                    };
                    if let Some(existing) = obj.get("simulation") {
                        if !existing.is_object() {
                            return Err(exp.err(
                                "contract-invalid",
                                sim_str,
                                "/$simulation: simulation must be an object",
                                &[],
                            ));
                        }
                    }
                    let (base, sim_layout) = exp.expand_simulation(sim_str, "/$simulation", &[])?;
                    let mut merged = base.as_object().cloned().unwrap_or_default();
                    if let Some(Value::Object(local_sim)) = obj.remove("simulation") {
                        for (k, v) in local_sim {
                            merged.insert(k, v);
                        }
                    }
                    let merged_val = Value::Object(merged);
                    exp.check_size(&merged_val, sim_str, &[])?;
                    sim_rendered = Some(match sim_layout {
                        Some((ref raw_sim, ref base_val)) => {
                            splice_json_with_layout(raw_sim, base_val, &merged_val)
                        }
                        None => serde_json::to_string(&merged_val).unwrap_or_default(),
                    });
                    obj.insert("simulation".to_string(), merged_val);
                }
                if let Some(iw) = obj.remove("initial_world") {
                    let (expanded_iw, seed_layout) = exp.expand_seed(iw, "/initial_world", &[])?;
                    if seed_layout.is_some() {
                        world_rendered = Some(match seed_layout {
                            Some((ref raw_seed, ref base_val)) => {
                                splice_json_with_layout(raw_seed, base_val, &expanded_iw)
                            }
                            None => serde_json::to_string(&expanded_iw).unwrap_or_default(),
                        });
                    }
                    obj.insert("initial_world".to_string(), expanded_iw);
                }
            }
            if !exp.has_references() {
                return Ok(ExpandedSource {
                    text: text.to_string(),
                    references: Vec::new(),
                });
            }
            let effective =
                splice_scenario_top_level(text, sim_rendered.as_deref(), world_rendered.as_deref())
                    .unwrap_or_else(|| {
                        format!(
                            "{}\n",
                            serde_json::to_string_pretty(&doc).unwrap_or_default()
                        )
                    });
            if effective.len() > MAX_EXPANDED_BYTES {
                return Err(exp.err(
                    "contract-invalid",
                    consumer_path,
                    "expanded source is too big (limit 10485760 bytes)",
                    &[],
                ));
            }
            Ok(ExpandedSource {
                text: effective,
                references: exp.into_references(),
            })
        }
    }
}
