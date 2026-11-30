// Prompt: prompts/pdd-core/paths-and-globs.prompt.md

use serde::{Deserialize, Serialize};

use crate::core::glob::matches_glob;

pub const MAX_CANONICAL_PATH_BYTES: usize = 1_000;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CanonicalPathResult {
    pub ok: bool,
    pub path: Option<String>,
    pub error: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PathError {
    Empty,
    TooLong,
    Absolute,
    Backslash,
    ControlChar,
    InvalidSegment,
    DotGitSegment,
}

impl PathError {
    pub fn code(&self) -> &'static str {
        match self {
            PathError::Empty => "empty",
            PathError::TooLong => "too-long",
            PathError::Absolute => "absolute",
            PathError::Backslash => "backslash",
            PathError::ControlChar => "control-char",
            PathError::InvalidSegment => "invalid-segment",
            PathError::DotGitSegment => "dot-git-segment",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnvPair {
    pub key: String,
    pub value: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PathClassification {
    pub canonical: bool,
    pub is_secret: bool,
    pub is_test_owned: bool,
    pub is_test_prompt: bool,
    pub is_production_surface: bool,
    pub is_implicit_unowned_excluded: bool,
}

pub fn canonical_repo_path_checked(raw: &str) -> Result<String, PathError> {
    if raw.is_empty() {
        return Err(PathError::Empty);
    }
    if raw.len() > MAX_CANONICAL_PATH_BYTES {
        return Err(PathError::TooLong);
    }
    for b in raw.bytes() {
        if b <= 0x1f || b == 0x7f {
            return Err(PathError::ControlChar);
        }
    }
    if raw.contains('\\') {
        return Err(PathError::Backslash);
    }
    let bytes = raw.as_bytes();
    if bytes[0] == b'/' || (bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':')
    {
        return Err(PathError::Absolute);
    }
    for seg in raw.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return Err(PathError::InvalidSegment);
        }
        if seg.eq_ignore_ascii_case(".git") {
            return Err(PathError::DotGitSegment);
        }
    }
    Ok(raw.to_string())
}

pub fn canonical_repo_path(raw: &str) -> CanonicalPathResult {
    match canonical_repo_path_checked(raw) {
        Ok(p) => CanonicalPathResult {
            ok: true,
            path: Some(p),
            error: None,
        },
        Err(e) => CanonicalPathResult {
            ok: false,
            path: None,
            error: Some(e.code().to_string()),
        },
    }
}

pub fn user_path_refusal(typed: &str) -> String {
    format!("{typed} is not a file path inside this repository.")
}

pub fn resolve_user_path(cwd_rel: &str, typed: &str) -> CanonicalPathResult {
    resolve_user_path_with_root(None, cwd_rel, typed)
}

pub fn resolve_user_path_with_root(
    repo_root: Option<&str>,
    cwd_rel: &str,
    typed: &str,
) -> CanonicalPathResult {
    let fail = || CanonicalPathResult {
        ok: false,
        path: None,
        error: Some(user_path_refusal(typed)),
    };
    if typed.is_empty() || typed.len() > MAX_CANONICAL_PATH_BYTES {
        return fail();
    }
    if typed.contains('\\') || typed.bytes().any(|b| b <= 0x1f || b == 0x7f) {
        return fail();
    }
    let bytes = typed.as_bytes();
    let has_drive = bytes.len() >= 2 && bytes[0].is_ascii_alphabetic() && bytes[1] == b':';
    if has_drive {
        return fail();
    }

    let mut stack: Vec<&str> = Vec::new();
    let rel_input: &str;

    if typed.starts_with('/') {
        if let Some(root) = repo_root {
            let root_trimmed = root.trim_end_matches('/');
            if let Some(rest) = typed.strip_prefix(root_trimmed) {
                if let Some(stripped) = rest.strip_prefix('/') {
                    rel_input = stripped;
                } else {
                    return fail();
                }
            } else {
                return fail();
            }
        } else {
            return fail();
        }
    } else {
        if !cwd_rel.is_empty() {
            if canonical_repo_path_checked(cwd_rel).is_err() {
                return fail();
            }
            for seg in cwd_rel.split('/') {
                stack.push(seg);
            }
        }
        rel_input = typed;
    }

    let trimmed = rel_input.trim_end_matches('/');
    if trimmed.is_empty() {
        return fail();
    }

    for seg in trimmed.split('/') {
        if seg.is_empty() {
            return fail();
        }
        if seg.eq_ignore_ascii_case(".git") {
            return fail();
        }
        if seg == "." {
            continue;
        }
        if seg == ".." {
            if stack.pop().is_none() {
                return fail();
            }
            continue;
        }
        stack.push(seg);
    }

    if stack.is_empty() {
        return fail();
    }
    let joined = stack.join("/");
    match canonical_repo_path_checked(&joined) {
        Ok(valid) => CanonicalPathResult {
            ok: true,
            path: Some(valid),
            error: None,
        },
        Err(_) => fail(),
    }
}

fn basename(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

pub fn is_secret_path(path: &str) -> bool {
    if canonical_repo_path_checked(path).is_err() {
        return true;
    }
    let base = basename(path).to_ascii_lowercase();
    base == ".env"
        || base.starts_with(".env.")
        || base.starts_with("credentials")
        || base == ".aws-credentials"
        || base.ends_with(".pem")
        || base.ends_with(".key")
        || base.starts_with("id_rsa")
        || base.starts_with("id_ed25519")
        || base == ".npmrc"
        || base == ".netrc"
        || base == ".git-credentials"
}

pub fn is_test_dir_segment(seg: &str) -> bool {
    let lower = seg.to_ascii_lowercase();
    if lower == "__tests__" || lower == "test" || lower == "tests" {
        return true;
    }
    let rest = if let Some(r) = lower.strip_prefix("tests") {
        r
    } else if let Some(r) = lower.strip_prefix("test") {
        r
    } else {
        return false;
    };
    let bytes = rest.as_bytes();
    bytes.len() >= 2
        && (bytes[0] == b'_' || bytes[0] == b'-')
        && bytes[1..].iter().all(|b| b.is_ascii_alphanumeric())
}

pub fn is_test_owned_path(path: &str) -> bool {
    if canonical_repo_path_checked(path).is_err() {
        return false;
    }
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".prompt.md") {
        return false;
    }
    let segments: Vec<&str> = lower.split('/').collect();
    if segments.len() > 1 {
        for seg in &segments[..segments.len() - 1] {
            if is_test_dir_segment(seg) {
                return true;
            }
        }
    }
    let base = segments[segments.len() - 1];
    if let Some(pos) = base.find(".test.") {
        if pos > 0 && pos + 6 < base.len() {
            return true;
        }
    }
    if let Some(pos) = base.find(".spec.") {
        if pos > 0 && pos + 6 < base.len() {
            return true;
        }
    }
    if base.starts_with("test_") && base[5..].contains('.') && !base.ends_with('.') {
        return true;
    }
    if let Some(dot) = base.rfind('.') {
        let stem = &base[..dot];
        if stem.ends_with("_test") && stem.len() > 5 && dot + 1 < base.len() {
            return true;
        }
    }
    false
}

pub fn is_test_prompt_path(path: &str) -> bool {
    if canonical_repo_path_checked(path).is_err() {
        return false;
    }
    let lower = path.to_ascii_lowercase();
    if !lower.ends_with(".prompt.md") {
        return false;
    }
    let segments: Vec<&str> = lower.split('/').collect();
    for pair in segments.windows(2) {
        if (pair[0] == "test" || pair[0] == "tests" || pair[0] == "__tests__")
            && pair[1] == "fixtures"
        {
            return false;
        }
    }
    let base = segments[segments.len() - 1];
    if base.ends_with(".test.prompt.md") || base.ends_with(".spec.prompt.md") {
        return true;
    }
    if segments.len() >= 3
        && segments[0] == "prompts"
        && (segments[1] == "test" || segments[1] == "tests" || segments[1] == "__tests__")
    {
        return true;
    }
    if segments.len() > 1 {
        for seg in &segments[..segments.len() - 1] {
            if *seg == "test" || *seg == "tests" || *seg == "__tests__" {
                return true;
            }
        }
    }
    false
}

pub fn is_production_surface_file(path: &str) -> bool {
    if canonical_repo_path_checked(path).is_err() {
        return false;
    }
    if is_test_owned_path(path) {
        return false;
    }
    let lower = path.to_ascii_lowercase();
    if lower.ends_with(".prompt.md") {
        return false;
    }
    let segments: Vec<&str> = lower.split('/').collect();
    for seg in &segments {
        if *seg == "__pycache__"
            || *seg == ".pytest_cache"
            || *seg == "node_modules"
            || *seg == "target"
        {
            return false;
        }
    }
    let base = segments[segments.len() - 1];
    if base == ".ds_store" || base.ends_with(".pyc") || base.ends_with(".pyo") {
        return false;
    }
    if base.starts_with("pdd") && base.ends_with(".json") {
        return false;
    }
    if lower.starts_with("src/docs/") {
        return true;
    }
    if lower.starts_with("docs/")
        || lower.starts_with("prompts/")
        || lower.starts_with("user_stories/")
        || lower.starts_with("pdd/stories/")
        || lower.starts_with("contracts/")
    {
        return false;
    }
    if segments.len() == 1
        && (base.starts_with("readme")
            || base.starts_with("changelog")
            || base.starts_with("license")
            || base == "agents.md"
            || base == "claude.md")
    {
        return false;
    }
    if lower.ends_with(".md") || lower.ends_with(".mdx") {
        return false;
    }
    true
}

pub fn is_implicit_unowned_excluded(path: &str, ignore_globs: &[String]) -> bool {
    if canonical_repo_path_checked(path).is_err() {
        return true;
    }
    if is_test_owned_path(path) {
        return true;
    }
    let lower = path.to_ascii_lowercase();
    for prefix in [
        "docs/",
        "doc/",
        "user_stories/",
        "prompts/",
        "fixtures/",
        "examples/",
        ".github/",
        ".pdd/",
    ] {
        if lower.starts_with(prefix) {
            return true;
        }
    }
    let segments: Vec<&str> = lower.split('/').collect();
    for seg in &segments {
        if seg.starts_with('.') {
            return true;
        }
    }
    let base = segments[segments.len() - 1];
    if matches!(
        base,
        "cargo.toml"
            | "cargo.lock"
            | "package.json"
            | "package-lock.json"
            | "pnpm-lock.yaml"
            | "yarn.lock"
            | "makefile"
            | "dockerfile"
    ) {
        return true;
    }
    if (base.starts_with("tsconfig") || base.starts_with("pdd")) && base.ends_with(".json") {
        return true;
    }
    for ext in [
        ".toml", ".yaml", ".yml", ".ini", ".cfg", ".md", ".mdx", ".txt", ".json", ".svg", ".png",
        ".jpg", ".jpeg", ".gif", ".ico", ".pdf", ".lock", ".csv",
    ] {
        if base.ends_with(ext) {
            return true;
        }
    }
    for pattern in ignore_globs {
        let m = matches_glob(pattern, path);
        if m.ok && m.matched {
            return true;
        }
    }
    false
}

pub fn classify_path(path: &str, ignore_globs: &[String]) -> PathClassification {
    let canonical = canonical_repo_path_checked(path).is_ok();
    PathClassification {
        canonical,
        is_secret: is_secret_path(path),
        is_test_owned: is_test_owned_path(path),
        is_test_prompt: is_test_prompt_path(path),
        is_production_surface: is_production_surface_file(path),
        is_implicit_unowned_excluded: is_implicit_unowned_excluded(path, ignore_globs),
    }
}

pub fn should_scrub_env_key(key: &str) -> bool {
    let upper = key.to_ascii_uppercase();
    if matches!(
        upper.as_str(),
        "VIRTUAL_ENV"
            | "PYTHONHOME"
            | "NODE_OPTIONS"
            | "NODE_TEST_CONTEXT"
            | "CLAUDECODE"
            | "CLAUDE_CONFIG_DIR"
            | "CLAUDE_PID"
            | "SSH_AUTH_SOCK"
            | "SSH_AGENT_PID"
            | "GPG_AGENT_INFO"
            | "NPM_TOKEN"
    ) {
        return true;
    }
    for prefix in [
        "GH_",
        "GITHUB_",
        "CLAUDE_CODE_",
        "ANTHROPIC_",
        "OPENAI_",
        "CODEX_",
        "GEMINI_",
        "GOOGLE_",
        "ANTIGRAVITY_",
        "HERDR_",
        "PDD_",
        "AWS_",
    ] {
        if upper.starts_with(prefix) {
            return true;
        }
    }
    for suffix in ["_TOKEN", "_SECRET", "_API_KEY", "_PASSWORD"] {
        if upper.ends_with(suffix) {
            return true;
        }
    }
    false
}

pub fn scrub_child_env(env: &[EnvPair]) -> Vec<EnvPair> {
    env.iter()
        .filter(|pair| !should_scrub_env_key(&pair.key))
        .cloned()
        .collect()
}

pub fn resolve_default_base_ref(refs: &[String]) -> Option<String> {
    const PRECEDENCE: [&str; 5] = [
        "origin/HEAD",
        "origin/main",
        "origin/master",
        "main",
        "master",
    ];
    for candidate in PRECEDENCE {
        if refs.iter().any(|r| r == candidate) {
            return Some(candidate.to_string());
        }
    }
    None
}

pub fn format_teaching_detail(invariant: &str, fix: &str, rerun: &str) -> String {
    let inv = invariant.trim().trim_end_matches('.');
    let fix_clean = fix.trim().trim_end_matches('.');
    let rr = rerun.trim();
    let mut parts = Vec::new();
    if !inv.is_empty() {
        parts.push(format!("{inv}."));
    }
    if !fix_clean.is_empty() {
        parts.push(format!("Fix: {fix_clean}."));
    }
    if !rr.is_empty() {
        parts.push(format!("Rerun: `{rr}`."));
    }
    parts.join(" ")
}

#[allow(clippy::too_many_arguments)]
pub fn format_teaching_diagnostic(
    severity: &str,
    category: &str,
    path: &str,
    line: usize,
    code: &str,
    invariant: &str,
    fix: &str,
    rerun: &str,
) -> String {
    let sev = if severity.eq_ignore_ascii_case("error") {
        "Error"
    } else {
        "Warning"
    };
    let line_num = line.max(1);
    let detail = format_teaching_detail(invariant, fix, rerun);
    format!("{sev}: {category}: {path}:{line_num} [{code}] {detail}")
}

pub fn resolve_relative_repo_path(from_file: &str, rel_target: &str) -> Option<String> {
    let cleaned = rel_target.trim();
    if cleaned.is_empty()
        || cleaned.contains('\\')
        || cleaned.starts_with('/')
        || cleaned.bytes().any(|b| b <= 0x1f || b == 0x7f)
    {
        return None;
    }
    let dir = match from_file.rfind('/') {
        Some(idx) => &from_file[..idx],
        None => "",
    };
    let res = resolve_user_path(dir, cleaned);
    if res.ok {
        res.path
    } else {
        None
    }
}
