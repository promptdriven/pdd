use crate::story::is_lintable_story_path;
use pdd_core::ownership::{header_entries, is_test_owned_path, HEAD_LIMIT};
use pdd_core::prompt_meta::{extract_dependency_links, is_native_only_prompt};
use pdd_core::workspace::{load_workspace_policy, WorkspacePolicy};
use pdd_infra::fs_safe::{read_safe_head_utf8, read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::path::{
    is_canonical_repo_path, is_secret_path, join_posix, normalize_posix_path, posix_basename,
    posix_dirname, rel_posix,
};
use regex::Regex;
use serde::Serialize;
use serde_json::Value;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

pub fn is_fixture_dir(p: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)fixtures(?:/|$)").expect("re"))
        .is_match(p)
}

pub fn is_example_dir(p: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)examples(?:/|$)").expect("re"))
        .is_match(p)
}

pub fn is_scenario_json_path(p: &str) -> bool {
    pdd_infra::test_paths::is_test_scenario_json_path(p)
}

pub fn is_app_map_path(p: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:app-map\.json|app/maps/[^/]+\.json)$").expect("re")
    })
    .is_match(p)
}

pub fn is_contract_doc_path(p: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)contracts/.+\.md$").expect("re"))
        .is_match(p)
        && !p.ends_with(".prompt.md")
}

fn binary_or_non_code_ext() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\.(?:mdx?|rst|txt|json|jsonl|ndjson|ya?ml|toml|ini|cfg|conf|lock|lockb|csv|tsv|svg|png|jpe?g|gif|webp|avif|ico|bmp|pdf|zip|gz|tar|tgz|7z|rar|woff2?|ttf|otf|eot|mp3|mp4|mov|wav|ogg|webm|exe|dll|so|dylib|a|o|obj|class|jar|pyc|pyo|wasm|bin|dat|sqlite|db)$")
            .expect("re")
    })
}

pub fn is_eligible_production_code_file(p: &str) -> bool {
    static NON_CODE: OnceLock<Regex> = OnceLock::new();
    let non_code =
        NON_CODE.get_or_init(|| Regex::new(r"(?i)^(?:user_stories|docs?|\.github)/").expect("re"));
    is_canonical_repo_path(p)
        && !binary_or_non_code_ext().is_match(p)
        && !p.ends_with(".prompt.md")
        && !is_test_owned_path(p)
        && !is_fixture_dir(p)
        && !is_example_dir(p)
        && !non_code.is_match(p)
}

pub fn is_custom_rule_test_file(p: &str) -> bool {
    static SKIP_SUB: OnceLock<Regex> = OnceLock::new();
    let skip =
        SKIP_SUB.get_or_init(|| Regex::new(r"(?i)(?:^|/)(?:fixtures|helpers)/").expect("re"));
    is_canonical_repo_path(p)
        && is_test_owned_path(p)
        && !binary_or_non_code_ext().is_match(p)
        && !skip.is_match(p)
}

pub fn scenario_prompt_refs(doc: &Value) -> Vec<String> {
    let Some(obj) = doc.as_object() else {
        return Vec::new();
    };
    let mut seen = HashSet::new();
    let mut refs = Vec::new();
    let mut push = |raw: &str| {
        let clean = raw.strip_prefix("./").unwrap_or(raw);
        if !clean.is_empty() && seen.insert(clean.to_string()) {
            refs.push(clean.to_string());
        }
    };
    if let Some(ep) = obj.get("entry_path").and_then(Value::as_str) {
        push(ep);
    }
    if let Some(arr) = obj.get("entry_paths").and_then(Value::as_array) {
        for p in arr.iter().filter_map(Value::as_str) {
            push(p);
        }
    }
    if let Some(steps) = obj.get("steps").and_then(Value::as_array) {
        for s in steps {
            if let Some(ep) = s.get("entry_path").and_then(Value::as_str) {
                push(ep);
            }
        }
    }
    if let Some(ctx) = obj.get("context").and_then(Value::as_array) {
        for c in ctx {
            if let Some(s) = c.as_str() {
                push(s);
            } else if let Some(co) = c.as_object() {
                if let Some(pp) = co.get("prompt_path").and_then(Value::as_str) {
                    push(pp);
                }
                if let Some(paths) = co.get("paths").and_then(Value::as_array) {
                    for cp in paths.iter().filter_map(Value::as_str) {
                        push(cp);
                    }
                }
            }
        }
    }
    refs
}

#[derive(Debug, Clone)]
pub struct BoundModuleEntry {
    module: String,
    prompt: String,
}

impl BoundModuleEntry {
    pub fn module(&self) -> &str {
        &self.module
    }

    pub fn prompt(&self) -> &str {
        &self.prompt
    }
}

pub fn extract_bound_modules(raw_bindings: Option<&str>) -> Vec<BoundModuleEntry> {
    raw_bindings
        .and_then(bound_module_items)
        .map(|items| items.into_iter().map(|(entry, _)| entry).collect())
        .unwrap_or_default()
}

/// Each usable `pdd.bindings.v1` module entry with its raw JSON text, or `None` when the text is
/// not a readable `pdd.bindings.v1` manifest.
fn bound_module_items(raw: &str) -> Option<Vec<(BoundModuleEntry, String)>> {
    if raw.trim().is_empty() {
        return None;
    }
    let Ok(Value::Object(doc)) = serde_json::from_str::<Value>(raw) else {
        return None;
    };
    if doc.get("schema_version").and_then(Value::as_str) != Some("pdd.bindings.v1") {
        return None;
    }
    let modules = doc.get("modules").and_then(Value::as_array)?;
    let mut out = Vec::new();
    for item in modules {
        let Some(obj) = item.as_object() else {
            continue;
        };
        let mod_path = obj
            .get("module")
            .and_then(Value::as_str)
            .map(|s| s.strip_prefix("./").unwrap_or(s))
            .unwrap_or("");
        let prompt = obj
            .get("prompt")
            .and_then(Value::as_str)
            .map(|s| s.strip_prefix("./").unwrap_or(s))
            .unwrap_or("");
        if !mod_path.is_empty() && is_canonical_repo_path(mod_path) {
            let entry = BoundModuleEntry {
                module: mod_path.to_string(),
                prompt: if !prompt.is_empty() && is_canonical_repo_path(prompt) {
                    prompt.to_string()
                } else {
                    String::new()
                },
            };
            out.push((entry, item.to_string()));
        }
    }
    Some(out)
}

/// The `pdd-bindings.json` entries that differ between `base` and `head`: added, removed and
/// changed entries (a changed entry gives both its old and its new paths). `head` is `None` when
/// the file is gone. Returns `None` when `base` is not a readable `pdd.bindings.v1` manifest, so
/// the caller falls back to every entry (#3940).
pub fn changed_bound_modules(base: &str, head: Option<&str>) -> Option<Vec<BoundModuleEntry>> {
    let base_items = bound_module_items(base)?;
    let head_items = head.and_then(bound_module_items).unwrap_or_default();
    let base_raw: HashSet<&str> = base_items.iter().map(|(_, raw)| raw.as_str()).collect();
    let head_raw: HashSet<&str> = head_items.iter().map(|(_, raw)| raw.as_str()).collect();
    let mut out = Vec::new();
    for (entry, raw) in &head_items {
        if !base_raw.contains(raw.as_str()) {
            out.push(entry.clone());
        }
    }
    for (entry, raw) in &base_items {
        if !head_raw.contains(raw.as_str()) {
            out.push(entry.clone());
        }
    }
    Some(out)
}

fn app_map_prompt_refs(doc: &Value) -> Vec<String> {
    let Some(obj) = doc.as_object() else {
        return Vec::new();
    };
    let mut seen = HashSet::new();
    let mut refs = Vec::new();
    let mut push = |raw: &str| {
        let clean = raw.trim().strip_prefix("./").unwrap_or(raw.trim());
        if !clean.is_empty() && seen.insert(clean.to_string()) {
            refs.push(clean.to_string());
        }
    };
    if let Some(screens) = obj.get("screens").and_then(Value::as_array) {
        for s in screens {
            if let Some(pp) = s.get("prompt_path").and_then(Value::as_str) {
                push(pp);
            }
        }
    }
    for key in ["handlers", "timers"] {
        if let Some(arr) = obj.get(key).and_then(Value::as_array) {
            for item in arr {
                if let Some(pp) = item
                    .get("handler")
                    .and_then(|h| h.get("prompt_path"))
                    .and_then(Value::as_str)
                {
                    push(pp);
                }
            }
        }
    }
    refs
}

fn norm_ref_label(s: &str) -> String {
    s.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_ascii_lowercase()
}

fn percent_decode(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 2 < bytes.len() {
            if let (Some(hi), Some(lo)) = (
                (bytes[i + 1] as char).to_digit(16),
                (bytes[i + 2] as char).to_digit(16),
            ) {
                out.push(((hi << 4) | lo) as u8);
                i += 3;
                continue;
            }
        }
        out.push(bytes[i]);
        i += 1;
    }
    String::from_utf8(out).unwrap_or_else(|_| input.to_string())
}

fn extract_prompt_svg_targets(prompt_text: &str, prompt_path: &str) -> Vec<String> {
    static HAS_SVG_RE: OnceLock<Regex> = OnceLock::new();
    static SCHEME_RE: OnceLock<Regex> = OnceLock::new();
    static REF_DEF_RE: OnceLock<Regex> = OnceLock::new();
    static INLINE_RE: OnceLock<Regex> = OnceLock::new();
    static REF_USE_RE: OnceLock<Regex> = OnceLock::new();
    static SHORT_REF_RE: OnceLock<Regex> = OnceLock::new();

    if !HAS_SVG_RE
        .get_or_init(|| Regex::new(r"(?i)\.ui\.svg").expect("re"))
        .is_match(prompt_text)
    {
        return Vec::new();
    }
    let scheme_re =
        SCHEME_RE.get_or_init(|| Regex::new(r"(?i)^(?:[a-z][a-z\d+.-]*:|//|#)").expect("re"));
    let ref_def_re = REF_DEF_RE.get_or_init(|| {
        Regex::new(r#"(?m)^[ \t]*\[([^\[\]\r\n]+)\]:[ \t]*<?([^\s>\r\n]+)>?(?:[ \t]+(?:"[^"\r\n]*"|'[^'\r\n]*'|\([^)\r\n]*\)))?[ \t]*$"#)
            .expect("re")
    });
    let inline_re = INLINE_RE.get_or_init(|| {
        Regex::new(
            r#"!?\[[^\[\]\r\n]*\]\(\s*(?:<([^>\r\n]+)>|([^\s)\r\n]+))(?:\s+["'][^)\r\n]*)?\)"#,
        )
        .expect("re")
    });
    let ref_use_re = REF_USE_RE
        .get_or_init(|| Regex::new(r"!?\[([^\[\]\r\n]*)\]\[([^\[\]\r\n]*)\]").expect("re"));
    let short_ref_re =
        SHORT_REF_RE.get_or_init(|| Regex::new(r"!?\[([^\[\]\r\n]+)\]").expect("re"));

    let base_dir = posix_dirname(prompt_path);
    let mut targets = BTreeSet::new();
    let mut add_raw = |raw_link: &str| {
        let stripped = raw_link
            .split('#')
            .next()
            .unwrap_or("")
            .split('?')
            .next()
            .unwrap_or("")
            .trim();
        if stripped.is_empty()
            || scheme_re.is_match(stripped)
            || stripped.len() < 7
            || !stripped[stripped.len() - 7..].eq_ignore_ascii_case(".ui.svg")
        {
            return;
        }
        let decoded = percent_decode(stripped);
        let joined = if base_dir == "." || base_dir.is_empty() {
            decoded
        } else {
            join_posix(base_dir, &decoded)
        };
        let resolved = normalize_posix_path(&joined);
        if is_canonical_repo_path(&resolved) {
            targets.insert(resolved);
        }
    };

    let mut ref_defs: HashMap<String, String> = HashMap::new();
    for cap in ref_def_re.captures_iter(prompt_text) {
        ref_defs.insert(norm_ref_label(&cap[1]), cap[2].to_string());
    }
    for cap in inline_re.captures_iter(prompt_text) {
        if let Some(m) = cap.get(1).or_else(|| cap.get(2)) {
            add_raw(m.as_str());
        }
    }
    if !ref_defs.is_empty() {
        for cap in ref_use_re.captures_iter(prompt_text) {
            let key = if !cap[2].is_empty() { &cap[2] } else { &cap[1] };
            if let Some(t) = ref_defs.get(&norm_ref_label(key)) {
                add_raw(t);
            }
        }
        let bytes = prompt_text.as_bytes();
        for cap in short_ref_re.captures_iter(prompt_text) {
            let end = cap.get(0).expect("m").end();
            if bytes
                .get(end)
                .is_some_and(|&b| matches!(b, b'[' | b'(' | b':'))
            {
                continue;
            }
            if let Some(t) = ref_defs.get(&norm_ref_label(&cap[1])) {
                add_raw(t);
            }
        }
    }
    targets.into_iter().collect()
}

fn non_scenario_json_name_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:\..+|cases|.*-cases|tsconfig(?:\.[^/]+)?|jsconfig|package(?:-lock)?|npm-shrinkwrap|composer|biome|deno|jsr|eslint|prettier|vitest|jest|babel|firebase|firestore\.indexes|vercel|netlify|wrangler)\.json$").expect("re")
    })
}

fn infer_story_for_scenario(
    by_stem: &HashMap<String, Vec<String>>,
    doc: Option<&Value>,
    scenario_path: &str,
) -> Option<String> {
    if let Some(sp) = doc
        .and_then(Value::as_object)
        .and_then(|o| o.get("story_path"))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        return Some(sp.strip_prefix("./").unwrap_or(sp).to_string());
    }
    let file_name = posix_basename(scenario_path);
    if non_scenario_json_name_re().is_match(file_name) {
        return None;
    }
    let base =
        if file_name.len() >= 5 && file_name[file_name.len() - 5..].eq_ignore_ascii_case(".json") {
            &file_name[..file_name.len() - 5]
        } else {
            file_name
        };
    let mut owners = Vec::new();
    if by_stem.contains_key(base) {
        owners.push(base);
    }
    let mut slice = base;
    while let Some(at) = slice.rfind('.') {
        if at == 0 {
            break;
        }
        slice = &slice[..at];
        if by_stem.contains_key(slice) {
            owners.push(slice);
        }
    }
    if owners.len() == 1 {
        let list = &by_stem[owners[0]];
        if list.len() == 1 {
            return Some(list[0].clone());
        }
    }
    None
}

fn normalize_resolved_path(base: &Path, word: &str) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in base.join(word).components() {
        match comp {
            std::path::Component::ParentDir => {
                out.pop();
            }
            std::path::Component::CurDir => {}
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn match_target_words(
    words: &[String],
    real_root: &Path,
    real_cwd: &Path,
    allowed_files: &[String],
    allowed_set: &HashSet<String>,
) -> (HashSet<String>, Vec<String>) {
    let mut matched = HashSet::new();
    let mut unmatched = Vec::new();
    let non_fixture_allowed: Vec<&String> = allowed_files
        .iter()
        .filter(|f| !is_fixture_dir(f))
        .collect();

    for raw in words {
        let word = raw.trim();
        if word.is_empty() {
            unmatched.push(raw.clone());
            continue;
        }
        let stripped = word
            .strip_prefix("./")
            .unwrap_or(word)
            .trim_end_matches('/');
        let abs_target = normalize_resolved_path(real_cwd, word);
        let rel_from_cwd = rel_posix(real_root, &abs_target).unwrap_or_default();
        let rel_clean = rel_from_cwd
            .strip_prefix("./")
            .unwrap_or(&rel_from_cwd)
            .trim_end_matches('/');

        if rel_clean.is_empty()
            && (word == "."
                || word == "./"
                || stripped.is_empty()
                || stripped == "."
                || abs_target == real_root)
        {
            for f in &non_fixture_allowed {
                matched.insert((*f).clone());
            }
            continue;
        }

        let mut candidates = Vec::new();
        for cand in [stripped, rel_clean] {
            if is_canonical_repo_path(cand) && !candidates.contains(&cand) {
                candidates.push(cand);
            }
        }
        let mut found = false;
        for &cand in &candidates {
            if allowed_set.contains(cand) {
                matched.insert(cand.to_string());
                found = true;
            }
        }
        if !found {
            for &cand in &candidates {
                let dir_prefix = format!("{cand}/");
                let use_fixtures = is_fixture_dir(&dir_prefix);
                let mut any = false;
                for f in allowed_files {
                    if !use_fixtures && is_fixture_dir(f) {
                        continue;
                    }
                    if f.starts_with(&dir_prefix) {
                        matched.insert(f.clone());
                        any = true;
                    }
                }
                if any {
                    found = true;
                }
            }
        }
        if !found && !stripped.contains('/') {
            let lower = stripped.to_ascii_lowercase();
            let has_prompt_ext = lower.ends_with(".prompt.md");
            let has_md_ext = !has_prompt_ext && lower.ends_with(".md");
            let has_json_ext = lower.ends_with(".json");
            let allow_story = !has_prompt_ext && !has_json_ext;
            let allow_scenario = !has_prompt_ext && !has_md_ext;
            let allow_prompt = !has_md_ext && !has_json_ext;
            let slug = if has_prompt_ext {
                &stripped[..stripped.len() - 10]
            } else if has_md_ext {
                &stripped[..stripped.len() - 3]
            } else if has_json_ext {
                &stripped[..stripped.len() - 5]
            } else {
                stripped
            };
            for f in &non_fixture_allowed {
                let base = posix_basename(f);
                let base_lower = base.to_ascii_lowercase();
                let matches_slug = (allow_story
                    && is_lintable_story_path(f)
                    && base_lower.ends_with(".md")
                    && &base[..base.len() - 3] == slug)
                    || (allow_scenario
                        && is_scenario_json_path(f)
                        && base_lower.ends_with(".json")
                        && &base[..base.len() - 5] == slug)
                    || (allow_prompt
                        && f.ends_with(".prompt.md")
                        && base_lower.ends_with(".prompt.md")
                        && &base[..base.len() - 10] == slug);
                if matches_slug {
                    matched.insert((*f).clone());
                    found = true;
                }
            }
        }
        if !found {
            unmatched.push(word.to_string());
        }
    }
    (matched, unmatched)
}

#[derive(Debug, Clone, Serialize)]
pub struct DiffEntryLite {
    status: String,
    #[serde(rename = "oldPath")]
    old_path: String,
    #[serde(rename = "newPath")]
    new_path: String,
}

impl DiffEntryLite {
    pub fn new(
        status: impl Into<String>,
        old_path: impl Into<String>,
        new_path: impl Into<String>,
    ) -> Self {
        Self {
            status: status.into(),
            old_path: old_path.into(),
            new_path: new_path.into(),
        }
    }

    pub fn status(&self) -> &str {
        &self.status
    }

    pub fn old_path(&self) -> &str {
        &self.old_path
    }

    pub fn new_path(&self) -> &str {
        &self.new_path
    }
}

#[derive(Default)]
pub struct ScopeCaches {
    prompt_cache: HashMap<String, Option<String>>,
    head_cache: HashMap<String, Option<String>>,
    full_cache: HashMap<String, Option<String>>,
}

impl ScopeCaches {
    pub fn get_prompt(&mut self, real_root: &Path, path: &str) -> Option<String> {
        if let Some(v) = self.prompt_cache.get(path) {
            return v.clone();
        }
        let v = read_safe_utf8(real_root, path, DEFAULT_MAX_FILE_BYTES);
        self.prompt_cache.insert(path.to_string(), v.clone());
        v
    }

    pub fn get_head(&mut self, real_root: &Path, path: &str) -> Option<String> {
        if let Some(v) = self.head_cache.get(path) {
            return v.clone();
        }
        let v = read_safe_head_utf8(real_root, path, HEAD_LIMIT + 1);
        self.head_cache.insert(path.to_string(), v.clone());
        v
    }

    pub fn get_full(&mut self, real_root: &Path, path: &str) -> Option<String> {
        if let Some(v) = self.full_cache.get(path) {
            return v.clone();
        }
        let v = read_safe_utf8(real_root, path, DEFAULT_MAX_FILE_BYTES);
        self.full_cache.insert(path.to_string(), v.clone());
        v
    }
}

pub struct LintScopeRequest<'a> {
    pub root: &'a Path,
    pub cwd: &'a Path,
    pub files: &'a [String],
    pub words: &'a [String],
    pub diff_entries: Option<&'a [DiffEntryLite]>,
    pub touched_files: Option<&'a [String]>,
    pub extra_deleted_paths: Option<&'a [String]>,
    pub workspace_policy: Option<&'a WorkspacePolicy>,
    /// `pdd-bindings.json` as it was at the `--diff` base. When it is a readable manifest, a
    /// changed `pdd-bindings.json` scopes only the entries that differ from it.
    pub base_bindings: Option<&'a str>,
}

pub struct LintScope {
    full_repo: bool,
    mode: String,
    effective_files: Vec<String>,
    allowed_files: Vec<String>,
    scoped_files: Vec<String>,
    direct_files: HashSet<String>,
    deleted_paths: HashSet<String>,
    deleted_or_renamed_old_paths: HashSet<String>,
    prompts: HashSet<String>,
    stories: HashSet<String>,
    scenarios: HashSet<String>,
    code_files: HashSet<String>,
    test_files: HashSet<String>,
    app_maps: HashSet<String>,
    product_plan: bool,
    unmatched: Vec<String>,
    caches: ScopeCaches,
}

impl LintScope {
    pub fn is_full_repo(&self) -> bool {
        self.full_repo
    }

    pub fn mode(&self) -> &str {
        &self.mode
    }

    pub fn effective_files(&self) -> &[String] {
        &self.effective_files
    }

    pub fn allowed_files(&self) -> &[String] {
        &self.allowed_files
    }

    pub fn scoped_files(&self) -> &[String] {
        &self.scoped_files
    }

    pub fn direct_files(&self) -> &HashSet<String> {
        &self.direct_files
    }

    pub fn deleted_paths(&self) -> &HashSet<String> {
        &self.deleted_paths
    }

    pub fn deleted_or_renamed_old_paths(&self) -> &HashSet<String> {
        &self.deleted_or_renamed_old_paths
    }

    pub fn prompts(&self) -> &HashSet<String> {
        &self.prompts
    }

    pub fn stories(&self) -> &HashSet<String> {
        &self.stories
    }

    pub fn scenarios(&self) -> &HashSet<String> {
        &self.scenarios
    }

    pub fn code_files(&self) -> &HashSet<String> {
        &self.code_files
    }

    pub fn test_files(&self) -> &HashSet<String> {
        &self.test_files
    }

    pub fn app_maps(&self) -> &HashSet<String> {
        &self.app_maps
    }

    pub fn product_plan(&self) -> bool {
        self.product_plan
    }

    pub fn unmatched(&self) -> &[String] {
        &self.unmatched
    }

    pub fn caches_mut(&mut self) -> &mut ScopeCaches {
        &mut self.caches
    }

    pub fn all_scoped_paths(&self) -> HashSet<String> {
        let mut out = HashSet::new();
        out.extend(self.direct_files.iter().cloned());
        out.extend(self.prompts.iter().cloned());
        out.extend(self.stories.iter().cloned());
        out.extend(self.scenarios.iter().cloned());
        out.extend(self.code_files.iter().cloned());
        out.extend(self.test_files.iter().cloned());
        out.extend(self.app_maps.iter().cloned());
        out
    }
}

pub fn resolve_lint_scope(req: &LintScopeRequest<'_>) -> LintScope {
    let real_root = fs::canonicalize(req.root).unwrap_or_else(|_| req.root.to_path_buf());
    let real_cwd = fs::canonicalize(req.cwd).unwrap_or_else(|_| real_root.clone());
    let owned_policy;
    let policy = match req.workspace_policy {
        Some(p) => p,
        None => {
            owned_policy = load_workspace_policy(&real_root).unwrap_or_default();
            &owned_policy
        }
    };

    let has_words = !req.words.is_empty();
    let is_diff_mode = req.diff_entries.is_some() || req.touched_files.is_some();

    let mut deleted_paths = HashSet::new();
    let mut deleted_or_renamed_old_paths = HashSet::new();
    let mut diff_direct_candidates = HashSet::new();

    if let Some(extra) = req.extra_deleted_paths {
        for p in extra {
            let trimmed = p.trim();
            if !trimmed.is_empty() {
                deleted_paths.insert(trimmed.strip_prefix("./").unwrap_or(trimmed).to_string());
            }
        }
    }

    if let Some(entries) = req.diff_entries {
        let present_new: HashSet<String> = entries
            .iter()
            .filter_map(|e| {
                let p = e.new_path().strip_prefix("./").unwrap_or(e.new_path());
                (!p.is_empty()).then(|| p.to_string())
            })
            .collect();
        for entry in entries {
            let st = entry.status();
            let old_p = entry
                .old_path()
                .strip_prefix("./")
                .unwrap_or(entry.old_path());
            let new_p = entry
                .new_path()
                .strip_prefix("./")
                .unwrap_or(entry.new_path());
            if !new_p.is_empty() {
                diff_direct_candidates.insert(new_p.to_string());
            }
            if !old_p.is_empty() {
                diff_direct_candidates.insert(old_p.to_string());
            }
            if !old_p.is_empty() && (st == "D" || (st.starts_with('R') && old_p != new_p)) {
                deleted_or_renamed_old_paths.insert(old_p.to_string());
                if !present_new.contains(old_p) {
                    deleted_paths.insert(old_p.to_string());
                }
            }
        }
    } else if let Some(touched) = req.touched_files {
        for raw in touched {
            let clean = raw.strip_prefix("./").unwrap_or(raw);
            if !clean.is_empty() {
                diff_direct_candidates.insert(clean.to_string());
            }
        }
    }

    let allowed_files: Vec<String> = req
        .files
        .iter()
        .filter(|f| !deleted_paths.contains(f.as_str()))
        .filter(|p| is_canonical_repo_path(p) && !is_secret_path(p) && policy.allows(p))
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let allowed_set: HashSet<String> = allowed_files.iter().cloned().collect();

    if !has_words && !is_diff_mode {
        let scoped_files: Vec<String> = allowed_files
            .iter()
            .filter(|p| !is_fixture_dir(p))
            .cloned()
            .collect();
        return LintScope {
            full_repo: true,
            mode: "full".to_string(),
            effective_files: allowed_files.clone(),
            allowed_files,
            scoped_files,
            direct_files: HashSet::new(),
            deleted_paths,
            deleted_or_renamed_old_paths,
            prompts: HashSet::new(),
            stories: HashSet::new(),
            scenarios: HashSet::new(),
            code_files: HashSet::new(),
            test_files: HashSet::new(),
            app_maps: HashSet::new(),
            product_plan: true,
            unmatched: Vec::new(),
            caches: ScopeCaches::default(),
        };
    }

    let mut direct_files = HashSet::new();
    if has_words {
        let (matched, unmatched) = match_target_words(
            req.words,
            &real_root,
            &real_cwd,
            &allowed_files,
            &allowed_set,
        );
        direct_files = matched;
        if !unmatched.is_empty() {
            let scoped_files: Vec<String> = allowed_files
                .iter()
                .filter(|p| !is_fixture_dir(p))
                .cloned()
                .collect();
            return LintScope {
                full_repo: false,
                mode: "targets".to_string(),
                effective_files: allowed_files.clone(),
                allowed_files,
                scoped_files,
                direct_files,
                deleted_paths,
                deleted_or_renamed_old_paths,
                prompts: HashSet::new(),
                stories: HashSet::new(),
                scenarios: HashSet::new(),
                code_files: HashSet::new(),
                test_files: HashSet::new(),
                app_maps: HashSet::new(),
                product_plan: false,
                unmatched,
                caches: ScopeCaches::default(),
            };
        }
    } else {
        for p in diff_direct_candidates {
            if !is_canonical_repo_path(&p) || is_secret_path(&p) || !policy.allows(&p) {
                continue;
            }
            if !allowed_set.contains(&p) {
                deleted_or_renamed_old_paths.insert(p.clone());
            }
            direct_files.insert(p);
        }
    }

    let include_fixtures = direct_files
        .iter()
        .chain(deleted_or_renamed_old_paths.iter())
        .any(|p| is_fixture_dir(p));
    let scoped_files: Vec<String> = if include_fixtures {
        allowed_files.clone()
    } else {
        allowed_files
            .iter()
            .filter(|p| !is_fixture_dir(p))
            .cloned()
            .collect()
    };
    let scoped_set: HashSet<String> = scoped_files.iter().cloned().collect();

    let mut caches = ScopeCaches::default();
    let all_prompts: Vec<String> = scoped_files
        .iter()
        .filter(|p| p.ends_with(".prompt.md"))
        .cloned()
        .collect();
    let all_stories: Vec<String> = scoped_files
        .iter()
        .filter(|p| is_lintable_story_path(p))
        .cloned()
        .collect();
    let all_scenarios: Vec<String> = scoped_files
        .iter()
        .filter(|p| is_scenario_json_path(p))
        .cloned()
        .collect();
    let prod_code_paths: Vec<String> = scoped_files
        .iter()
        .filter(|p| is_eligible_production_code_file(p))
        .cloned()
        .collect();

    let raw_bindings = if scoped_set.contains("pdd-bindings.json") {
        caches.get_full(&real_root, "pdd-bindings.json")
    } else {
        None
    };
    let bound_entries = extract_bound_modules(raw_bindings.as_deref());
    let mut bindings_by_module: HashMap<String, HashSet<String>> = HashMap::new();
    let mut modules_by_bound_prompt: HashMap<String, HashSet<String>> = HashMap::new();
    for entry in &bound_entries {
        bindings_by_module.entry(entry.module.clone()).or_default();
        if !entry.prompt.is_empty() {
            bindings_by_module
                .entry(entry.module.clone())
                .or_default()
                .insert(entry.prompt.clone());
            modules_by_bound_prompt
                .entry(entry.prompt.clone())
                .or_default()
                .insert(entry.module.clone());
        }
    }

    let mut header_targets_by_code: HashMap<String, Vec<String>> = HashMap::new();
    let mut code_by_header_prompt: HashMap<String, HashSet<String>> = HashMap::new();
    for code_path in &prod_code_paths {
        let Some(head) = caches.get_head(&real_root, code_path) else {
            continue;
        };
        let refs: Vec<String> = header_entries(&head)
            .into_iter()
            .map(|e| e.prompt().to_string())
            .collect();
        if refs.is_empty() {
            continue;
        }
        for r in &refs {
            code_by_header_prompt
                .entry(r.clone())
                .or_default()
                .insert(code_path.clone());
        }
        header_targets_by_code.insert(code_path.clone(), refs);
    }

    let mut story_by_stem: HashMap<String, Vec<String>> = HashMap::new();
    for f in &all_stories {
        let base = posix_basename(f);
        let stem = if base.len() >= 3 && base[base.len() - 3..].eq_ignore_ascii_case(".md") {
            &base[..base.len() - 3]
        } else {
            base
        };
        story_by_stem
            .entry(stem.to_string())
            .or_default()
            .push(f.clone());
    }

    struct ScenarioRec {
        path: String,
        base_stem: String,
        story: Option<String>,
        explicit_story: Option<String>,
        prompt_refs: Vec<String>,
        app_maps: Vec<String>,
    }

    let mut scenario_index: Vec<ScenarioRec> = Vec::new();
    let mut scenario_by_path: HashMap<String, usize> = HashMap::new();
    let mut discovered_app_maps: BTreeSet<String> = scoped_files
        .iter()
        .filter(|p| is_app_map_path(p))
        .cloned()
        .collect();

    for sc in &all_scenarios {
        let Some(raw) = caches.get_full(&real_root, sc) else {
            continue;
        };
        let doc = serde_json::from_str::<Value>(&raw).ok();
        let explicit_story = doc
            .as_ref()
            .and_then(|d| d.get("story_path"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|s| s.strip_prefix("./").unwrap_or(s).to_string());
        let story = infer_story_for_scenario(&story_by_stem, doc.as_ref(), sc);
        let prompt_refs = doc.as_ref().map(scenario_prompt_refs).unwrap_or_default();
        let app_maps: Vec<String> = doc
            .as_ref()
            .and_then(|d| d.get("app_maps"))
            .and_then(Value::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(Value::as_str)
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(|s| s.strip_prefix("./").unwrap_or(s).to_string())
                    .collect()
            })
            .unwrap_or_default();
        for m in &app_maps {
            if scoped_set.contains(m) {
                discovered_app_maps.insert(m.clone());
            }
        }
        let base_name = posix_basename(sc);
        let base_stem = if base_name.len() >= 5
            && base_name[base_name.len() - 5..].eq_ignore_ascii_case(".json")
        {
            base_name[..base_name.len() - 5].to_string()
        } else {
            base_name.to_string()
        };
        let idx = scenario_index.len();
        scenario_index.push(ScenarioRec {
            path: sc.clone(),
            base_stem,
            story,
            explicit_story,
            prompt_refs,
            app_maps,
        });
        scenario_by_path.insert(sc.clone(), idx);
    }

    let mut app_map_index: Vec<(String, Vec<String>)> = Vec::new();
    let mut app_map_by_path: HashMap<String, usize> = HashMap::new();
    for map_path in discovered_app_maps {
        let doc = caches
            .get_full(&real_root, &map_path)
            .and_then(|raw| serde_json::from_str::<Value>(&raw).ok());
        let refs = doc.as_ref().map(app_map_prompt_refs).unwrap_or_default();
        let idx = app_map_index.len();
        app_map_index.push((map_path.clone(), refs));
        app_map_by_path.insert(map_path, idx);
    }

    let needs_reverse_deps = !deleted_or_renamed_old_paths.is_empty()
        || direct_files.iter().any(|p| {
            p.ends_with(".prompt.md")
                || is_contract_doc_path(p)
                || (p.len() >= 7 && p[p.len() - 7..].eq_ignore_ascii_case(".ui.svg"))
        });
    let mut reverse_dep_prompts: HashMap<String, HashSet<String>> = HashMap::new();
    let mut reverse_svg_prompts: HashMap<String, HashSet<String>> = HashMap::new();
    let mut live_dir_set: HashSet<String> = HashSet::new();

    if needs_reverse_deps {
        for f in &allowed_files {
            let mut idx = f.find('/');
            while let Some(pos) = idx {
                if pos > 0 {
                    live_dir_set.insert(f[..pos].to_string());
                }
                idx = f[pos + 1..].find('/').map(|n| pos + 1 + n);
            }
        }
        for p in &all_prompts {
            let Some(text) = caches.get_prompt(&real_root, p) else {
                continue;
            };
            for link in extract_dependency_links(&text, p) {
                if !link.is_canonical() {
                    continue;
                }
                let target = link.target().trim_end_matches('/');
                reverse_dep_prompts
                    .entry(target.to_string())
                    .or_default()
                    .insert(p.clone());
            }
            for svg_target in extract_prompt_svg_targets(&text, p) {
                reverse_svg_prompts
                    .entry(svg_target)
                    .or_default()
                    .insert(p.clone());
            }
        }
    }

    let mut prompts = HashSet::new();
    let mut stories = HashSet::new();
    let mut scenarios = HashSet::new();
    let mut code_files = HashSet::new();
    let mut test_files = HashSet::new();
    let mut app_maps = HashSet::new();
    let mut product_plan = false;

    let add_prompt = |p: &str, prompts: &mut HashSet<String>| {
        if scoped_set.contains(p) && p.ends_with(".prompt.md") {
            prompts.insert(p.to_string());
        }
    };
    let add_story = |s: &str, stories: &mut HashSet<String>| {
        if scoped_set.contains(s) && is_lintable_story_path(s) {
            stories.insert(s.to_string());
        }
    };
    let add_code = |c: &str, code_files: &mut HashSet<String>| {
        if scoped_set.contains(c) && !is_test_owned_path(c) {
            code_files.insert(c.to_string());
        }
    };
    let add_owned_code = |prompt_path: &str, code_files: &mut HashSet<String>| {
        if let Some(set) = code_by_header_prompt.get(prompt_path) {
            for c in set {
                add_code(c, code_files);
            }
        }
        if let Some(set) = modules_by_bound_prompt.get(prompt_path) {
            for c in set {
                add_code(c, code_files);
            }
        }
    };
    let add_app_maps_for_prompt = |prompt_path: &str, app_maps: &mut HashSet<String>| {
        for (mp, refs) in &app_map_index {
            if refs.iter().any(|r| r == prompt_path) && scoped_set.contains(mp) {
                app_maps.insert(mp.clone());
            }
        }
    };
    let add_transitive_prompt = |start: &str,
                                 caches: &mut ScopeCaches,
                                 prompts: &mut HashSet<String>,
                                 code_files: &mut HashSet<String>,
                                 app_maps: &mut HashSet<String>,
                                 include_app_maps: bool| {
        let mut queue = std::collections::VecDeque::new();
        let mut seen = HashSet::new();
        queue.push_back(start.to_string());
        while let Some(cur) = queue.pop_front() {
            if !seen.insert(cur.clone())
                || !scoped_set.contains(&cur)
                || !cur.ends_with(".prompt.md")
            {
                continue;
            }
            add_prompt(&cur, prompts);
            add_owned_code(&cur, code_files);
            if include_app_maps {
                add_app_maps_for_prompt(&cur, app_maps);
            }
            let Some(text) = caches.get_prompt(&real_root, &cur) else {
                continue;
            };
            for link in extract_dependency_links(&text, &cur) {
                if link.is_canonical() && link.target().ends_with(".prompt.md") {
                    queue.push_back(link.target().to_string());
                }
            }
            for target in pdd_core::discovery::prompt_markdown_targets(&text, &cur, &scoped_set) {
                queue.push_back(target);
            }
            let blocks = pdd_core::prompt_meta::interface_blocks(&text);
            if let Some(blk) = blocks.first() {
                if let Ok(val) =
                    serde_json::from_str::<Value>(&text[blk.json_start()..blk.json_end()])
                {
                    if let Some(calls) = val.get("calls").and_then(Value::as_array) {
                        for call in calls {
                            if let Some(target) = call.get("target").and_then(Value::as_str) {
                                queue.push_back(target.to_string());
                            }
                        }
                    }
                }
            }
        }
    };

    for seed in &direct_files {
        if seed == "product/plan.md" || seed == "product/map.md" {
            product_plan = true;
        }
        if seed == "pdd-bindings.json" {
            let changed = req
                .base_bindings
                .and_then(|base| changed_bound_modules(base, raw_bindings.as_deref()));
            for entry in changed.as_deref().unwrap_or(&bound_entries) {
                add_code(&entry.module, &mut code_files);
                if !entry.prompt.is_empty() {
                    add_prompt(&entry.prompt, &mut prompts);
                }
            }
            continue;
        }
        if is_lintable_story_path(seed) {
            add_story(seed, &mut stories);
            for rec in &scenario_index {
                if rec.story.as_deref() != Some(seed.as_str())
                    && rec.explicit_story.as_deref() != Some(seed.as_str())
                {
                    continue;
                }
                if scoped_set.contains(&rec.path) {
                    scenarios.insert(rec.path.clone());
                }
                for m in &rec.app_maps {
                    if scoped_set.contains(m) {
                        app_maps.insert(m.clone());
                    }
                }
                for r in &rec.prompt_refs {
                    add_transitive_prompt(
                        r,
                        &mut caches,
                        &mut prompts,
                        &mut code_files,
                        &mut app_maps,
                        rec.app_maps.is_empty(),
                    );
                }
            }
            continue;
        }
        if is_scenario_json_path(seed) {
            if scoped_set.contains(seed) {
                scenarios.insert(seed.clone());
            }
            if let Some(&idx) = scenario_by_path.get(seed) {
                let rec = &scenario_index[idx];
                if let Some(ref st) = rec.story {
                    add_story(st, &mut stories);
                }
                for m in &rec.app_maps {
                    if scoped_set.contains(m) {
                        app_maps.insert(m.clone());
                    }
                }
                for r in &rec.prompt_refs {
                    add_transitive_prompt(
                        r,
                        &mut caches,
                        &mut prompts,
                        &mut code_files,
                        &mut app_maps,
                        rec.app_maps.is_empty(),
                    );
                }
            }
            continue;
        }
        if seed.ends_with(".prompt.md") {
            add_prompt(seed, &mut prompts);
            add_owned_code(seed, &mut code_files);
            add_app_maps_for_prompt(seed, &mut app_maps);
            for rec in &scenario_index {
                if !rec.prompt_refs.iter().any(|r| r == seed) {
                    continue;
                }
                if scoped_set.contains(&rec.path) {
                    scenarios.insert(rec.path.clone());
                }
                if let Some(ref st) = rec.story {
                    add_story(st, &mut stories);
                }
                for m in &rec.app_maps {
                    if scoped_set.contains(m) {
                        app_maps.insert(m.clone());
                    }
                }
            }
            if let Some(callers) = reverse_dep_prompts.get(seed) {
                for caller in callers {
                    if let Some(text) = caches.get_prompt(&real_root, caller) {
                        if is_native_only_prompt(&text) {
                            add_prompt(caller, &mut prompts);
                        }
                    }
                }
            }
            continue;
        }
        if is_app_map_path(seed) || app_map_by_path.contains_key(seed) {
            if scoped_set.contains(seed) {
                app_maps.insert(seed.clone());
            }
            if let Some(&idx) = app_map_by_path.get(seed) {
                for r in &app_map_index[idx].1 {
                    add_prompt(r, &mut prompts);
                }
            }
            continue;
        }
        if seed.len() >= 7 && seed[seed.len() - 7..].eq_ignore_ascii_case(".ui.svg") {
            if let Some(callers) = reverse_svg_prompts.get(seed) {
                for caller in callers {
                    add_prompt(caller, &mut prompts);
                    add_app_maps_for_prompt(caller, &mut app_maps);
                }
            }
            if let Some(callers) = reverse_dep_prompts.get(seed) {
                for caller in callers {
                    add_prompt(caller, &mut prompts);
                }
            }
            continue;
        }
        if is_contract_doc_path(seed) {
            if let Some(callers) = reverse_dep_prompts.get(seed) {
                for caller in callers {
                    if let Some(text) = caches.get_prompt(&real_root, caller) {
                        if is_native_only_prompt(&text) {
                            add_prompt(caller, &mut prompts);
                        }
                    }
                }
            }
            continue;
        }
        if is_custom_rule_test_file(seed) {
            if scoped_set.contains(seed) {
                test_files.insert(seed.clone());
            }
            continue;
        }
        if is_eligible_production_code_file(seed) || bindings_by_module.contains_key(seed) {
            add_code(seed, &mut code_files);
            if let Some(refs) = header_targets_by_code.get(seed) {
                for r in refs {
                    add_prompt(r, &mut prompts);
                }
            }
            if let Some(refs) = bindings_by_module.get(seed) {
                for r in refs {
                    add_prompt(r, &mut prompts);
                }
            }
            continue;
        }
    }

    for old_path in &deleted_or_renamed_old_paths {
        add_owned_code(old_path, &mut code_files);
        if let Some(callers) = reverse_dep_prompts.get(old_path) {
            for caller in callers {
                add_prompt(caller, &mut prompts);
            }
        }
        if let Some(callers) = reverse_svg_prompts.get(old_path) {
            for caller in callers {
                add_prompt(caller, &mut prompts);
                add_app_maps_for_prompt(caller, &mut app_maps);
            }
        }
        let mut dir = posix_dirname(old_path).to_string();
        while !dir.is_empty() && dir != "." {
            if !live_dir_set.contains(&dir) {
                if let Some(callers) = reverse_dep_prompts.get(&dir) {
                    for caller in callers {
                        add_prompt(caller, &mut prompts);
                    }
                }
            }
            let parent = posix_dirname(&dir).to_string();
            if parent == dir {
                break;
            }
            dir = parent;
        }

        let old_story_slug = if is_lintable_story_path(old_path) {
            let base = posix_basename(old_path);
            Some(
                if base.len() >= 3 && base[base.len() - 3..].eq_ignore_ascii_case(".md") {
                    base[..base.len() - 3].to_string()
                } else {
                    base.to_string()
                },
            )
        } else {
            None
        };
        for rec in &scenario_index {
            let stem_match = old_story_slug.as_deref().is_some_and(|slug| {
                rec.base_stem == slug || rec.base_stem.starts_with(&format!("{slug}."))
            });
            if stem_match
                || rec.explicit_story.as_deref() == Some(old_path.as_str())
                || rec.prompt_refs.iter().any(|r| r == old_path)
                || rec.app_maps.iter().any(|m| m == old_path)
            {
                if scoped_set.contains(&rec.path) {
                    scenarios.insert(rec.path.clone());
                }
                if let Some(ref st) = rec.story {
                    add_story(st, &mut stories);
                }
            }
        }
        add_app_maps_for_prompt(old_path, &mut app_maps);
    }

    LintScope {
        full_repo: false,
        mode: if has_words {
            "targets".to_string()
        } else {
            "diff".to_string()
        },
        effective_files: allowed_files.clone(),
        allowed_files,
        scoped_files,
        direct_files,
        deleted_paths,
        deleted_or_renamed_old_paths,
        prompts,
        stories,
        scenarios,
        code_files,
        test_files,
        app_maps,
        product_plan,
        unmatched: Vec::new(),
        caches,
    }
}
