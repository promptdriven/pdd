// Prompt: prompts/cli/runtime-upload-scope.prompt.md

use crate::workspace::WorkspacePolicy;
use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus};
use pdd_infra::glob_regex::{compile_glob_matcher, GlobMatcher};
use pdd_infra::path::{is_canonical_repo_path, is_secret_path};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

pub const RUNTIME_CONFIG_FILE: &str = "pdd.json";
pub const LEGACY_SOURCE_CONFIG_FILE: &str = "pdd-source.json";
pub const DEPRECATED_SOURCE_WARNING: &str = "pdd-source.json is deprecated; move \"include\" into \"runtime.include\" in pdd.json and remove pdd-source.json.";
pub const DEPRECATED_SOURCE_IGNORED_WARNING: &str = "pdd-source.json is deprecated and ignored because pdd.json defines \"runtime.include\"; remove pdd-source.json.";
const MAX_POLICY_BYTES: usize = 10_485_760;
const MAX_ALLOWLIST_PATTERN_LEN: usize = 256;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeScopeError {
    code: String,
    message: String,
    exit_code: i32,
}

impl RuntimeScopeError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        let code_s = code.into();
        let msg_s = message.into();
        Self {
            message: format!("{code_s}: {msg_s}"),
            code: code_s,
            exit_code: 4,
        }
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }
}

#[derive(Debug, Clone)]
enum AllowlistEntry {
    Exact(String),
    DirPrefix(String),
    Glob(GlobMatcher),
}

impl AllowlistEntry {
    fn matches(&self, path: &str) -> bool {
        match self {
            Self::Exact(exact) => path == exact,
            Self::DirPrefix(prefix) => {
                path.starts_with(prefix.as_str()) && path.len() > prefix.len()
            }
            Self::Glob(matcher) => matcher.matches(path),
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct RuntimeUploadPolicy {
    configured: bool,
    root: Option<String>,
    upload_allowlist: Option<Vec<AllowlistEntry>>,
    upload_allowlist_raw: Option<Vec<String>>,
    include: Option<Vec<String>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum RuntimeIncludeSource {
    #[serde(rename = "pdd.json")]
    PddJson,
    #[serde(rename = "pdd-source.json")]
    PddSourceJson,
    #[serde(rename = "none")]
    None,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RuntimeIncludeResolution {
    pub include: Option<Vec<String>>,
    pub source: RuntimeIncludeSource,
    pub warning: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UploadCandidate {
    pub path: String,
    pub is_symlink: bool,
    pub has_symlink_ancestor: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RejectedUploadEntry {
    pub path: String,
    pub code: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UploadValidationResult {
    pub ok: bool,
    pub allowed_paths: Vec<String>,
    pub rejected: Vec<RejectedUploadEntry>,
}

impl RuntimeUploadPolicy {
    pub fn unconfigured() -> Self {
        Self::default()
    }

    pub fn is_configured(&self) -> bool {
        self.configured
    }

    pub fn root(&self) -> Option<&str> {
        self.root.as_deref()
    }

    pub fn upload_allowlist(&self) -> Option<&[String]> {
        self.upload_allowlist_raw.as_deref()
    }

    pub fn include(&self) -> Option<&[String]> {
        self.include.as_deref()
    }

    pub fn to_json(&self) -> Value {
        json!({
            "configured": self.configured,
            "root": self.root,
            "upload_allowlist": self.upload_allowlist_raw,
            "include": self.include,
        })
    }

    pub fn allows(&self, path: &str) -> bool {
        self.check_path(path, None).is_ok()
    }

    pub fn allows_with_workspace(&self, path: &str, workspace: Option<&WorkspacePolicy>) -> bool {
        self.check_path(path, workspace).is_ok()
    }

    pub fn check_path(
        &self,
        path: &str,
        workspace: Option<&WorkspacePolicy>,
    ) -> Result<(), &'static str> {
        if !is_canonical_repo_path(path) {
            return Err("non-canonical-path");
        }
        if is_protected_upload_path(path) {
            return Err("protected-path");
        }
        if self.configured {
            if let Some(ref root) = self.root {
                if !(path.starts_with(root.as_str()) && path.len() > root.len()) {
                    return Err("outside-runtime-root");
                }
            }
            if let Some(ref entries) = self.upload_allowlist {
                if !entries.iter().any(|entry| entry.matches(path)) {
                    return Err("outside-upload-allowlist");
                }
            }
        }
        if let Some(ws) = workspace {
            if ws.is_configured() && !ws.allows(path) {
                return Err("outside-workspace");
            }
        }
        Ok(())
    }

    pub fn validate_entries(
        &self,
        entries: &[UploadCandidate],
        workspace: Option<&WorkspacePolicy>,
    ) -> UploadValidationResult {
        let mut allowed_paths = Vec::new();
        let mut rejected = Vec::new();
        for entry in entries {
            if self.configured && (entry.is_symlink || entry.has_symlink_ancestor) {
                rejected.push(RejectedUploadEntry {
                    path: entry.path.clone(),
                    code: "runtime-upload-symlink".to_string(),
                });
                continue;
            }
            if self.check_path(&entry.path, workspace).is_err() {
                rejected.push(RejectedUploadEntry {
                    path: entry.path.clone(),
                    code: "runtime-upload-outside-allowlist".to_string(),
                });
                continue;
            }
            allowed_paths.push(entry.path.clone());
        }
        if rejected.is_empty() {
            UploadValidationResult {
                ok: true,
                allowed_paths,
                rejected,
            }
        } else {
            UploadValidationResult {
                ok: false,
                allowed_paths: Vec::new(),
                rejected,
            }
        }
    }

    /// Build a `WorkspacePolicy` view for Rust-side hosted discovery/preflight by
    /// filtering a known set of visible repository paths through this policy (and
    /// intersecting with any existing `WorkspacePolicy`).
    pub fn scoped_workspace_policy(
        &self,
        visible_files: &[String],
        existing: &WorkspacePolicy,
    ) -> WorkspacePolicy {
        if !self.configured {
            return existing.clone();
        }
        let allowed: Vec<String> = visible_files
            .iter()
            .filter(|path| self.check_path(path, Some(existing)).is_ok())
            .cloned()
            .collect();
        WorkspacePolicy::from_allowed(allowed)
    }
}

pub fn is_protected_upload_path(path: &str) -> bool {
    if is_secret_path(path) || path == "pdd-workspace.json" {
        return true;
    }
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".prompt.svg") || lower.ends_with(".arch.svg") {
        return true;
    }
    path.split('/')
        .any(|seg| seg.eq_ignore_ascii_case(".pdd") || seg.eq_ignore_ascii_case(".git"))
}

fn has_windows_drive_prefix(value: &str) -> bool {
    let bytes = value.as_bytes();
    bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':'
}

fn has_forbidden_root_chars(value: &str) -> bool {
    value.bytes().any(|b| {
        b <= 0x1f
            || b == 0x7f
            || matches!(
                b,
                b'\\' | b'*' | b'?' | b'[' | b']' | b'{' | b'}' | b':' | b'$' | b'%'
            )
    })
}

fn has_forbidden_allowlist_chars(value: &str) -> bool {
    value.bytes().any(|b| {
        b <= 0x1f
            || b == 0x7f
            || matches!(b, b'\\' | b'[' | b']' | b'{' | b'}' | b':' | b'$' | b'%')
    })
}

fn has_invalid_segment(trimmed: &str) -> bool {
    trimmed.split('/').any(|part| {
        part.is_empty()
            || part == "."
            || part == ".."
            || part.eq_ignore_ascii_case(".git")
            || part.eq_ignore_ascii_case(".pdd")
    })
}

pub fn normalize_runtime_root(raw: &str) -> Option<String> {
    if raw.is_empty() || raw.trim() != raw || raw.len() > MAX_ALLOWLIST_PATTERN_LEN {
        return None;
    }
    if raw.starts_with('/') || raw.starts_with('~') || has_windows_drive_prefix(raw) {
        return None;
    }
    if has_forbidden_root_chars(raw) {
        return None;
    }
    let clean = raw.strip_suffix('/').unwrap_or(raw);
    if clean.is_empty() || has_invalid_segment(clean) {
        return None;
    }
    Some(format!("{clean}/"))
}

fn parse_allowlist_entry(raw: &str) -> Option<AllowlistEntry> {
    if raw.is_empty() || raw.trim() != raw || raw.len() > MAX_ALLOWLIST_PATTERN_LEN {
        return None;
    }
    if raw.starts_with('/') || raw.starts_with('~') || has_windows_drive_prefix(raw) {
        return None;
    }
    if has_forbidden_allowlist_chars(raw) {
        return None;
    }
    let has_wildcards = raw.contains('*') || raw.contains('?');
    if let Some(dir) = raw.strip_suffix('/') {
        if has_wildcards || dir.is_empty() || has_invalid_segment(dir) {
            return None;
        }
        return Some(AllowlistEntry::DirPrefix(format!("{dir}/")));
    }
    if has_invalid_segment(raw) {
        return None;
    }
    if has_wildcards {
        let matcher = compile_glob_matcher(raw)?;
        Some(AllowlistEntry::Glob(matcher))
    } else {
        Some(AllowlistEntry::Exact(raw.to_string()))
    }
}

pub fn normalize_runtime_include_entry(raw: &str) -> Option<String> {
    if raw.is_empty() || raw.trim() != raw || raw.len() > MAX_ALLOWLIST_PATTERN_LEN {
        return None;
    }
    if raw.starts_with('/')
        || raw.starts_with('~')
        || raw.ends_with('/')
        || has_windows_drive_prefix(raw)
    {
        return None;
    }
    if has_forbidden_root_chars(raw) || has_invalid_segment(raw) {
        return None;
    }
    if is_protected_upload_path(raw) || raw == LEGACY_SOURCE_CONFIG_FILE {
        return None;
    }
    Some(raw.to_string())
}

fn normalize_legacy_source_include_entry(raw: &str) -> Option<String> {
    if raw.is_empty() || raw.trim() != raw || raw.len() > MAX_ALLOWLIST_PATTERN_LEN {
        return None;
    }
    let stripped = raw.strip_prefix("./").unwrap_or(raw);
    if stripped.is_empty()
        || stripped.trim() != stripped
        || stripped.starts_with('/')
        || stripped.starts_with('~')
        || stripped.ends_with('/')
        || has_windows_drive_prefix(stripped)
    {
        return None;
    }
    if stripped
        .bytes()
        .any(|b| b <= 0x1f || b == 0x7f || b == b'\\')
    {
        return None;
    }
    if has_invalid_segment(stripped)
        || is_protected_upload_path(stripped)
        || stripped == LEGACY_SOURCE_CONFIG_FILE
    {
        return None;
    }
    Some(stripped.to_string())
}

pub fn parse_legacy_source_config_json(text: &str) -> Result<Vec<String>, RuntimeScopeError> {
    let doc: Value = serde_json::from_str(text).map_err(|_| {
        config_invalid(format!(
            "{LEGACY_SOURCE_CONFIG_FILE} contains invalid JSON."
        ))
    })?;
    let Some(obj) = doc.as_object() else {
        return Err(config_invalid(format!(
            "{LEGACY_SOURCE_CONFIG_FILE} must be a JSON object with only an \"include\" array."
        )));
    };
    if obj.len() != 1 || !obj.contains_key("include") {
        return Err(config_invalid(format!(
            "{LEGACY_SOURCE_CONFIG_FILE} must contain only an \"include\" array of repository-relative file paths."
        )));
    }
    let Some(items) = obj.get("include").and_then(Value::as_array) else {
        return Err(config_invalid(format!(
            "\"include\" in {LEGACY_SOURCE_CONFIG_FILE} must be an array of exact repository-relative file paths."
        )));
    };
    let mut seen = BTreeSet::new();
    let mut ordered = Vec::with_capacity(items.len());
    for item in items {
        let Some(s) = item.as_str() else {
            return Err(config_invalid(format!(
                "\"include\" in {LEGACY_SOURCE_CONFIG_FILE} must be an array of exact repository-relative file paths."
            )));
        };
        let Some(norm) = normalize_legacy_source_include_entry(s) else {
            return Err(config_invalid(format!(
                "Invalid \"include\" path \"{s}\" in {LEGACY_SOURCE_CONFIG_FILE}: must be a safe repository-relative file path."
            )));
        };
        if seen.insert(norm.clone()) {
            ordered.push(norm);
        }
    }
    Ok(ordered)
}

pub fn resolve_runtime_include_from_json(
    policy: &RuntimeUploadPolicy,
    legacy_source_json: Option<&str>,
) -> Result<RuntimeIncludeResolution, RuntimeScopeError> {
    if let Some(inc) = policy.include() {
        let warning = legacy_source_json.map(|_| DEPRECATED_SOURCE_IGNORED_WARNING.to_string());
        return Ok(RuntimeIncludeResolution {
            include: Some(inc.to_vec()),
            source: RuntimeIncludeSource::PddJson,
            warning,
        });
    }
    let Some(legacy_text) = legacy_source_json else {
        return Ok(RuntimeIncludeResolution {
            include: None,
            source: RuntimeIncludeSource::None,
            warning: None,
        });
    };
    let paths = parse_legacy_source_config_json(legacy_text)?;
    Ok(RuntimeIncludeResolution {
        include: Some(paths),
        source: RuntimeIncludeSource::PddSourceJson,
        warning: Some(DEPRECATED_SOURCE_WARNING.to_string()),
    })
}

fn config_invalid(reason: impl Into<String>) -> RuntimeScopeError {
    RuntimeScopeError::new("runtime-config-invalid", reason)
}

fn config_unsafe(reason: impl Into<String>) -> RuntimeScopeError {
    RuntimeScopeError::new("runtime-config-unsafe", reason)
}

pub fn parse_runtime_upload_policy_value(
    doc: &Value,
) -> Result<RuntimeUploadPolicy, RuntimeScopeError> {
    let Some(obj) = doc.as_object() else {
        return Err(config_invalid(format!(
            "{RUNTIME_CONFIG_FILE} must be a JSON object."
        )));
    };
    let Some(runtime_val) = obj.get("runtime") else {
        return Ok(RuntimeUploadPolicy::unconfigured());
    };
    if runtime_val.is_null() {
        return Ok(RuntimeUploadPolicy::unconfigured());
    }
    let Some(runtime_obj) = runtime_val.as_object() else {
        return Err(config_invalid(format!(
            "\"runtime\" in {RUNTIME_CONFIG_FILE} must be a JSON object."
        )));
    };

    for key in runtime_obj.keys() {
        if key != "root" && key != "upload_allowlist" && key != "include" {
            return Err(config_invalid(format!(
                "Unknown key \"runtime.{key}\" in {RUNTIME_CONFIG_FILE}; allowed keys are \"root\", \"upload_allowlist\", and \"include\"."
            )));
        }
    }

    let root = match runtime_obj.get("root") {
        None | Some(Value::Null) => None,
        Some(Value::String(raw)) => match normalize_runtime_root(raw) {
            Some(norm) => Some(norm),
            None => {
                return Err(config_invalid(format!(
                    "\"runtime.root\" in {RUNTIME_CONFIG_FILE} must be a safe repository-relative directory path."
                )));
            }
        },
        Some(_) => {
            return Err(config_invalid(format!(
                "\"runtime.root\" in {RUNTIME_CONFIG_FILE} must be a safe repository-relative directory path."
            )));
        }
    };

    let (upload_allowlist, upload_allowlist_raw) = match runtime_obj.get("upload_allowlist") {
        None | Some(Value::Null) => (None, None),
        Some(Value::Array(items)) => {
            let mut entries = Vec::with_capacity(items.len());
            let mut raw_seen = BTreeSet::new();
            let mut raw_ordered = Vec::with_capacity(items.len());
            for item in items {
                let Some(s) = item.as_str() else {
                    return Err(config_invalid(format!(
                        "\"runtime.upload_allowlist\" in {RUNTIME_CONFIG_FILE} must be an array of safe repository-relative paths or glob patterns."
                    )));
                };
                let Some(entry) = parse_allowlist_entry(s) else {
                    return Err(config_invalid(format!(
                        "Invalid \"runtime.upload_allowlist\" pattern \"{s}\" in {RUNTIME_CONFIG_FILE}: must be a safe repository-relative path, directory/, or bounded glob."
                    )));
                };
                if raw_seen.insert(s.to_string()) {
                    raw_ordered.push(s.to_string());
                    entries.push(entry);
                }
            }
            (Some(entries), Some(raw_ordered))
        }
        Some(_) => {
            return Err(config_invalid(format!(
                "\"runtime.upload_allowlist\" in {RUNTIME_CONFIG_FILE} must be an array of safe repository-relative paths or glob patterns."
            )));
        }
    };

    let include = match runtime_obj.get("include") {
        None | Some(Value::Null) => None,
        Some(Value::Array(items)) => {
            let mut seen = BTreeSet::new();
            let mut ordered = Vec::with_capacity(items.len());
            for item in items {
                let Some(s) = item.as_str() else {
                    return Err(config_invalid(format!(
                        "\"runtime.include\" in {RUNTIME_CONFIG_FILE} must be an array of exact repository-relative file paths."
                    )));
                };
                let Some(norm) = normalize_runtime_include_entry(s) else {
                    return Err(config_invalid(format!(
                        "Invalid \"runtime.include\" path \"{s}\" in {RUNTIME_CONFIG_FILE}: must be an exact safe repository-relative file path."
                    )));
                };
                if seen.insert(norm.clone()) {
                    ordered.push(norm);
                }
            }
            Some(ordered)
        }
        Some(_) => {
            return Err(config_invalid(format!(
                "\"runtime.include\" in {RUNTIME_CONFIG_FILE} must be an array of exact repository-relative file paths."
            )));
        }
    };

    if root.is_none() && upload_allowlist.is_none() && include.is_none() {
        return Err(config_invalid(format!(
            "\"runtime\" in {RUNTIME_CONFIG_FILE} must specify \"root\", \"upload_allowlist\", and/or \"include\"."
        )));
    }

    let configured = root.is_some() || upload_allowlist.is_some();

    Ok(RuntimeUploadPolicy {
        configured,
        root,
        upload_allowlist,
        upload_allowlist_raw,
        include,
    })
}

pub fn parse_runtime_upload_policy_json(
    text: &str,
) -> Result<RuntimeUploadPolicy, RuntimeScopeError> {
    let doc: Value = serde_json::from_str(text)
        .map_err(|_| config_invalid(format!("{RUNTIME_CONFIG_FILE} contains invalid JSON.")))?;
    parse_runtime_upload_policy_value(&doc)
}

pub fn load_runtime_upload_policy(root: &Path) -> Result<RuntimeUploadPolicy, RuntimeScopeError> {
    let canonical_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let config_path = canonical_root.join(RUNTIME_CONFIG_FILE);
    match fs::symlink_metadata(&config_path) {
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            return Ok(RuntimeUploadPolicy::unconfigured());
        }
        Err(_) => {
            return Err(config_unsafe(format!(
                "{RUNTIME_CONFIG_FILE}: cannot safely inspect configuration file."
            )));
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                return Err(config_unsafe(format!(
                    "{RUNTIME_CONFIG_FILE} must be a regular file, not a symlink."
                )));
            }
            if meta.len() as usize > MAX_POLICY_BYTES {
                return Err(config_unsafe(format!(
                    "{RUNTIME_CONFIG_FILE} exceeds the maximum size limit."
                )));
            }
        }
    }

    let bytes = match read_regular_bytes(
        &canonical_root,
        RUNTIME_CONFIG_FILE,
        MAX_POLICY_BYTES,
        false,
    ) {
        ReadStatus::Ok(b) => b,
        ReadStatus::Missing => return Ok(RuntimeUploadPolicy::unconfigured()),
        ReadStatus::Symlink | ReadStatus::NonFile | ReadStatus::TooLarge => {
            return Err(config_unsafe(format!(
                "{RUNTIME_CONFIG_FILE} must be a regular local file within the size limit."
            )));
        }
        ReadStatus::IoError(_) => {
            return Err(config_unsafe(format!(
                "{RUNTIME_CONFIG_FILE}: cannot safely read configuration file."
            )));
        }
    };
    let text = String::from_utf8(bytes)
        .map_err(|_| config_unsafe(format!("{RUNTIME_CONFIG_FILE}: must be valid UTF-8 text.")))?;
    parse_runtime_upload_policy_json(&text)
}

pub fn load_runtime_include(
    root: &Path,
    policy: &RuntimeUploadPolicy,
) -> Result<RuntimeIncludeResolution, RuntimeScopeError> {
    let canonical_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let legacy_path = canonical_root.join(LEGACY_SOURCE_CONFIG_FILE);
    if let Some(inc) = policy.include() {
        let warning = match fs::symlink_metadata(&legacy_path) {
            Ok(_) => Some(DEPRECATED_SOURCE_IGNORED_WARNING.to_string()),
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => None,
            Err(_) => {
                return Err(config_unsafe(format!(
                    "{LEGACY_SOURCE_CONFIG_FILE}: cannot safely inspect configuration file."
                )));
            }
        };
        return Ok(RuntimeIncludeResolution {
            include: Some(inc.to_vec()),
            source: RuntimeIncludeSource::PddJson,
            warning,
        });
    }
    match fs::symlink_metadata(&legacy_path) {
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            return Ok(RuntimeIncludeResolution {
                include: None,
                source: RuntimeIncludeSource::None,
                warning: None,
            });
        }
        Err(_) => {
            return Err(config_unsafe(format!(
                "{LEGACY_SOURCE_CONFIG_FILE}: cannot safely inspect configuration file."
            )));
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                return Err(config_unsafe(format!(
                    "{LEGACY_SOURCE_CONFIG_FILE} must be a regular file, not a symlink."
                )));
            }
            if meta.len() as usize > MAX_POLICY_BYTES {
                return Err(config_unsafe(format!(
                    "{LEGACY_SOURCE_CONFIG_FILE} exceeds the maximum size limit."
                )));
            }
        }
    }
    let bytes = match read_regular_bytes(
        &canonical_root,
        LEGACY_SOURCE_CONFIG_FILE,
        MAX_POLICY_BYTES,
        false,
    ) {
        ReadStatus::Ok(b) => b,
        ReadStatus::Missing => {
            return Ok(RuntimeIncludeResolution {
                include: None,
                source: RuntimeIncludeSource::None,
                warning: None,
            });
        }
        ReadStatus::Symlink | ReadStatus::NonFile | ReadStatus::TooLarge => {
            return Err(config_unsafe(format!(
                "{LEGACY_SOURCE_CONFIG_FILE} must be a regular local file within the size limit."
            )));
        }
        ReadStatus::IoError(_) => {
            return Err(config_unsafe(format!(
                "{LEGACY_SOURCE_CONFIG_FILE}: cannot safely read configuration file."
            )));
        }
    };
    let text = String::from_utf8(bytes).map_err(|_| {
        config_unsafe(format!(
            "{LEGACY_SOURCE_CONFIG_FILE}: must be valid UTF-8 text."
        ))
    })?;
    resolve_runtime_include_from_json(policy, Some(&text))
}

/// Fail closed when any resolved `include` path traverses a symlink (always) or
/// falls outside the allowlist/workspace when upload scoping is configured.
pub fn validate_runtime_include_paths(
    real_root: &Path,
    policy: &RuntimeUploadPolicy,
    workspace: Option<&WorkspacePolicy>,
    include_paths: &[String],
) -> Result<(), RuntimeScopeError> {
    for rel in include_paths {
        if policy.is_configured() {
            if let Err(reason) = policy.check_path(rel, workspace) {
                return Err(RuntimeScopeError::new(
                    "runtime-upload-outside-allowlist",
                    format!(
                        "{rel}: included path is blocked by pdd.json runtime upload policy ({reason})."
                    ),
                ));
            }
        }
        let _ = check_regular_no_symlink(real_root, rel)?;
    }
    Ok(())
}

/// Inspect every path component from `real_root` to `rel_path` without following symlinks.
/// Returns `Ok(true)` when the file exists as a regular non-symlink with no symlink ancestors,
/// `Ok(false)` when it does not exist, or `Err(RuntimeScopeError)` on symlink / escape / non-file.
pub fn check_regular_no_symlink(
    real_root: &Path,
    rel_path: &str,
) -> Result<bool, RuntimeScopeError> {
    if !is_canonical_repo_path(rel_path) {
        return Err(RuntimeScopeError::new(
            "runtime-upload-outside-allowlist",
            format!("{rel_path}: path is not a canonical repository-relative path."),
        ));
    }
    let parts: Vec<&str> = rel_path.split('/').collect();
    let mut cur = real_root.to_path_buf();
    for (idx, part) in parts.iter().enumerate() {
        cur.push(part);
        let is_last = idx + 1 == parts.len();
        let meta = match fs::symlink_metadata(&cur) {
            Ok(m) => m,
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(false),
            Err(_) => {
                return Err(RuntimeScopeError::new(
                    "runtime-upload-outside-allowlist",
                    format!("{rel_path}: cannot safely inspect path."),
                ));
            }
        };
        if meta.file_type().is_symlink() {
            return Err(RuntimeScopeError::new(
                "runtime-upload-symlink",
                format!(
                    "{rel_path}: symlinks are not allowed when pdd.json runtime upload scoping is configured."
                ),
            ));
        }
        if is_last {
            if !meta.file_type().is_file() {
                return Err(RuntimeScopeError::new(
                    "runtime-upload-outside-allowlist",
                    format!("{rel_path}: only regular files may be uploaded."),
                ));
            }
        } else if !meta.file_type().is_dir() {
            return Err(RuntimeScopeError::new(
                "runtime-upload-outside-allowlist",
                format!("{rel_path}: ancestor is not a directory."),
            ));
        }
    }
    let canonical_leaf = fs::canonicalize(&cur).map_err(|_| {
        RuntimeScopeError::new(
            "runtime-upload-outside-allowlist",
            format!("{rel_path}: cannot resolve canonical path."),
        )
    })?;
    if !canonical_leaf.starts_with(real_root) {
        return Err(RuntimeScopeError::new(
            "runtime-upload-symlink",
            format!("{rel_path}: resolved path escapes repository root."),
        ));
    }
    Ok(true)
}

/// Fail closed when any Git-visible file allowed by `policy` (intersected with `workspace`)
/// is a symlink, has a symlink ancestor, or is a non-regular entry.
pub fn ensure_no_allowlisted_symlinks(
    real_root: &Path,
    visible_files: &[String],
    policy: &RuntimeUploadPolicy,
    workspace: Option<&WorkspacePolicy>,
) -> Result<(), RuntimeScopeError> {
    if !policy.is_configured() {
        return Ok(());
    }
    for rel in visible_files {
        if policy.check_path(rel, workspace).is_ok() {
            let _ = check_regular_no_symlink(real_root, rel)?;
        }
    }
    Ok(())
}
