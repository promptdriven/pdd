//! Pre-merge deterministic verification gate and receipt validation matching
//! `src/autopilot/verify-gate.mjs`.

use crate::breaker::{iso_from_ms, now_ms};
use crate::providers::run_bounded_subprocess;
use crate::redaction::{redact_outbound, register_env_secrets, FAIL_CLOSED_REDACTED};
use crate::runner::build_child_env;
use crate::workflow::{is_valid_branch_ref, WorkflowConfig};
use chrono::DateTime;
use pdd_core::ownership::is_test_owned_path;
use pdd_core::verify_paths::{
    check_command_covers_test_file, detect_host_capabilities, evaluate_perf_budget,
    extract_perf_metric, is_substantive_test_check_command, load_verify_config,
    match_external_checks, match_perf_checks, VerifyLoadStatus,
};
use pdd_infra::glob_regex::compile_glob_matcher;
use pdd_infra::test_paths::{
    is_colocated_test_path, is_test_scenario_json_path, is_test_target_file,
};
use regex::Regex;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

const MAX_SUMMARY: usize = 500;
const MAX_FAIL_SUMMARY: usize = 1500;
const MAX_FAIL_LINES: usize = 12;
const MAX_TAIL: usize = 16384;

const SAFE_INLINE_ENV: &[&str] = &[
    "PYTHONPATH",
    "NODE_ENV",
    "CI",
    "TZ",
    "LANG",
    "GOFLAGS",
    "RUST_BACKTRACE",
    "CARGO_TERM_COLOR",
];

pub const UNTRUSTED_SCRIPT_GLOBS: &[&str] = &[
    "**/pdd.json",
    "workflow.md",
    ".pdd/autopilot/**",
    "**/package.json",
    "**/.npmrc",
    "**/.yarnrc",
    "**/.yarnrc.yml",
    "**/.pnpmfile.cjs",
    "**/pnpm-workspace.yaml",
    "**/vitest.config.*",
    "**/jest.config.*",
    "**/mocha.opts",
    "**/.mocharc.*",
    "**/ava.config.*",
    "**/playwright.config.*",
    "**/babel.config.*",
    "**/webpack.config.*",
    "**/vite.config.*",
    "**/rollup.config.*",
    "**/esbuild.config.*",
    "**/tsup.config.*",
    "**/gulpfile.*",
    "**/gruntfile.*",
    "**/.oxlintrc.json",
    "**/.dependency-cruiser.*",
    "**/eslint.config.*",
    "**/.eslintrc*",
    "**/biome.json",
    "**/biome.jsonc",
    "**/pyproject.toml",
    "**/setup.py",
    "**/setup.cfg",
    "**/pytest.ini",
    "**/tox.ini",
    "**/noxfile.py",
    "**/conftest.py",
    "**/makefile",
    "**/gnumakefile",
    "**/justfile",
    "**/taskfile.yml",
    "**/taskfile.yaml",
    "**/rakefile",
    "**/cmakelists.txt",
    "**/build.gradle",
    "**/build.gradle.kts",
    "**/settings.gradle",
    "**/settings.gradle.kts",
    "**/pom.xml",
    "**/meson.build",
    "**/build.bazel",
    "**/workspace.bazel",
    "**/scripts/**",
    "**/tools/**",
    "**/*.sh",
    "**/*.bash",
    "**/*.zsh",
    "**/*.bat",
    "**/*.cmd",
    "**/*.ps1",
    "**/cargo.toml",
    "**/build.rs",
    "**/.cargo/**",
    "**/gemfile",
    "**/package.swift",
    "**/gradlew",
    "**/run-test.rb",
    "**/ctesttestfile.cmake",
    "**/go.mod",
    "**/dockerfile",
    "**/dockerfile.*",
    "**/docker-compose*.yml",
    "**/docker-compose*.yaml",
    "**/flake.nix",
    "**/shell.nix",
    "**/default.nix",
    ".github/workflows/**",
    ".github/actions/**",
    ".gitlab-ci.yml",
    ".circleci/**",
    ".buildkite/**",
    "**/.husky/**",
    "**/.githooks/**",
    ".gitmodules",
    ".gitattributes",
    "**/test/helpers/**",
    "**/tests/helpers/**",
    "**/test/setup.*",
    "**/tests/setup.*",
    "**/test/preload.*",
    "**/tests/preload.*",
    "**/test/register.*",
    "**/tests/register.*",
    "**/test/global-setup.*",
    "**/tests/global-setup.*",
];

fn sha40_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^[0-9a-f]{40}$").expect("re"))
}

pub fn is_sha40(s: &str) -> bool {
    sha40_re().is_match(s)
}

fn has_ctrl(s: &str) -> bool {
    s.chars().any(|c| (c as u32) < 0x20 || (c as u32) == 0x7f)
}

fn has_windows_drive(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() >= 2 && b[0].is_ascii_alphabetic() && b[1] == b':'
}

fn normalize_safe_rel_path(entry: &str) -> Result<(String, Vec<String>, Option<String>), String> {
    if entry.trim().is_empty()
        || has_ctrl(entry)
        || entry.contains('"')
        || entry.starts_with('/')
        || entry.starts_with('\\')
        || has_windows_drive(entry)
    {
        let lbl = redact_outbound(entry, &[]).trim().to_string();
        return Err(if lbl.is_empty() {
            "<unsafe-path>".to_string()
        } else {
            lbl
        });
    }
    let replaced = entry.replace('\\', "/");
    let raw_parts: Vec<&str> = replaced.split('/').collect();
    if raw_parts.contains(&"..") {
        let lbl = redact_outbound(entry, &[]).trim().to_string();
        return Err(if lbl.is_empty() {
            "<unsafe-path>".to_string()
        } else {
            lbl
        });
    }
    let segs: Vec<String> = raw_parts
        .into_iter()
        .filter(|s| !s.is_empty() && *s != ".")
        .map(str::to_string)
        .collect();
    if segs.is_empty() {
        return Err("<unsafe-path>".to_string());
    }
    let raw_posix = if entry.contains('\\') {
        let rp: Vec<&str> = entry
            .split('/')
            .filter(|s| !s.is_empty() && *s != ".")
            .collect();
        (!rp.is_empty()).then(|| rp.join("/"))
    } else {
        None
    };
    let norm = segs.join("/");
    Ok((norm, segs, raw_posix))
}

pub fn match_glob_pattern(lower_path: &str, lower_glob: &str) -> bool {
    if let Some(mid) = lower_glob
        .strip_prefix("**/")
        .and_then(|s| s.strip_suffix("/**"))
    {
        return lower_path == mid
            || lower_path.starts_with(&format!("{mid}/"))
            || lower_path.contains(&format!("/{mid}/"))
            || lower_path.ends_with(&format!("/{mid}"));
    }
    if let Some(dir) = lower_glob.strip_suffix("/**") {
        if !dir.contains('*') {
            return lower_path == dir || lower_path.starts_with(&format!("{dir}/"));
        }
    }
    if let Some(pat) = lower_glob.strip_prefix("**/") {
        if !pat.contains('/') {
            let base = lower_path.rsplit('/').next().unwrap_or(lower_path);
            if compile_glob_matcher(pat).is_some_and(|m| m.matches(base)) {
                return true;
            }
        }
    }
    compile_glob_matcher(lower_glob).is_some_and(|m| m.matches(lower_path))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScriptEditCheck {
    pub has_untrusted_script_edits: bool,
    pub matched_files: Vec<String>,
}

pub fn detect_build_script_edits(changed_files: &[String]) -> ScriptEditCheck {
    let mut seen = BTreeSet::new();
    let mut matched = Vec::new();
    let mut push = |s: String| {
        if seen.insert(s.clone()) {
            matched.push(s);
        }
    };
    for raw in changed_files {
        match normalize_safe_rel_path(raw) {
            Err(lbl) => push(lbl),
            Ok((norm, segs, raw_posix)) => {
                let norm_lo = norm.to_ascii_lowercase();
                if segs.iter().any(|s| s.eq_ignore_ascii_case(".git"))
                    || UNTRUSTED_SCRIPT_GLOBS
                        .iter()
                        .any(|g| match_glob_pattern(&norm_lo, g))
                {
                    push(norm);
                } else if let Some(rp) = raw_posix {
                    let rp_lo = rp.to_ascii_lowercase();
                    if UNTRUSTED_SCRIPT_GLOBS
                        .iter()
                        .any(|g| match_glob_pattern(&rp_lo, g))
                    {
                        push(rp);
                    }
                }
            }
        }
    }
    ScriptEditCheck {
        has_untrusted_script_edits: !matched.is_empty(),
        matched_files: matched,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedSafeCommand {
    pub bin: String,
    pub args: Vec<String>,
    pub env_overrides: BTreeMap<String, String>,
}

pub fn parse_safe_command(raw_cmd: &str) -> Result<ParsedSafeCommand, String> {
    static ENV_ASSIGN_RE: OnceLock<Regex> = OnceLock::new();
    let s = raw_cmd.trim();
    if s.is_empty() || has_ctrl(s) {
        return Err("verify_command is empty or contains control characters".to_string());
    }
    if s.contains('`') || s.contains("$(") || s.contains("${") {
        return Err("shell substitution is not allowed in verify_command".to_string());
    }
    let mut tokens = Vec::new();
    let mut quote: Option<char> = None;
    let mut cur = String::new();
    let mut has_tok = false;
    let chars: Vec<char> = s.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let ch = chars[i];
        match quote {
            None => {
                if matches!(ch, ';' | '|' | '&' | '>' | '<' | '(' | ')') {
                    return Err(format!(
                        "shell metacharacter \"{ch}\" is not allowed in verify_command"
                    ));
                }
                if ch.is_whitespace() {
                    if has_tok {
                        tokens.push(std::mem::take(&mut cur));
                        has_tok = false;
                    }
                } else if ch == '\'' || ch == '"' {
                    quote = Some(ch);
                    has_tok = true;
                } else {
                    cur.push(ch);
                    has_tok = true;
                }
            }
            Some('"') if ch == '\\' && i + 1 < chars.len() => {
                i += 1;
                cur.push(chars[i]);
            }
            Some(q) if ch == q => {
                quote = None;
            }
            Some(_) => cur.push(ch),
        }
        i += 1;
    }
    if quote.is_some() {
        return Err("unclosed quote in verify_command".to_string());
    }
    if has_tok {
        tokens.push(cur);
    }
    let assign_re =
        ENV_ASSIGN_RE.get_or_init(|| Regex::new(r"^[A-Za-z_][A-Za-z0-9_]*=").expect("re"));
    let mut env_overrides = BTreeMap::new();
    let mut idx = 0usize;
    while idx < tokens.len() && assign_re.is_match(&tokens[idx]) {
        let eq = tokens[idx].find('=').unwrap();
        let key = &tokens[idx][..eq];
        if !SAFE_INLINE_ENV.contains(&key) {
            return Err(format!(
                "inline env override \"{key}\" is not allowed in verify_command"
            ));
        }
        env_overrides.insert(key.to_string(), tokens[idx][eq + 1..].to_string());
        idx += 1;
    }
    if idx >= tokens.len() || tokens[idx].is_empty() {
        return Err("verify_command missing executable".to_string());
    }
    Ok(ParsedSafeCommand {
        bin: tokens[idx].clone(),
        args: tokens[idx + 1..].to_vec(),
        env_overrides,
    })
}

fn has_story_changes(changed_files: &[String]) -> bool {
    for raw in changed_files {
        let Ok((norm, segs, _)) = normalize_safe_rel_path(raw) else {
            continue;
        };
        let head = segs
            .first()
            .map(|s| s.to_ascii_lowercase())
            .unwrap_or_default();
        let base = segs
            .last()
            .map(|s| s.to_ascii_lowercase())
            .unwrap_or_default();
        if (head == "user_stories" || head == "stories")
            && base.ends_with(".md")
            && base != "plan.md"
            && base != "readme.md"
        {
            return true;
        }
        if is_test_scenario_json_path(&norm) {
            return true;
        }
    }
    false
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct VerifyCheckEntry {
    pub name: String,
    pub command: String,
    pub exit_code: Option<i32>,
    pub duration_ms: u64,
    pub passed: bool,
    pub summary: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct VerifyReceipt {
    pub head_sha: Option<String>,
    pub base_sha: Option<String>,
    pub checked_at: String,
    pub passed: bool,
    pub review_before_exec_required: bool,
    pub untrusted_script_edits: Vec<String>,
    pub checks: Vec<VerifyCheckEntry>,
}

fn summarize_output(stdout: &str, stderr: &str, err_msg: &str, passed: bool) -> String {
    let lines_of = |text: &str| -> Vec<String> {
        let tail = if text.len() > MAX_TAIL {
            let mut idx = text.len() - MAX_TAIL;
            while !text.is_char_boundary(idx) {
                idx += 1;
            }
            &text[idx..]
        } else {
            text
        };
        tail.split(['\0', '\n', '\r'])
            .map(|l| l.trim().to_string())
            .filter(|l| !l.is_empty())
            .collect()
    };
    if passed {
        let err_lines = lines_of(stderr);
        let out_lines = lines_of(stdout);
        let picked = err_lines
            .last()
            .or_else(|| out_lines.last())
            .map(String::as_str)
            .unwrap_or_else(|| {
                let t = err_msg.trim();
                if t.is_empty() {
                    "ok"
                } else {
                    t
                }
            });
        let redacted = redact_outbound(picked, &[]);
        if redacted == FAIL_CLOSED_REDACTED || redacted.len() <= MAX_SUMMARY {
            return redacted;
        }
        let trunc: String = redacted.chars().take(MAX_SUMMARY - 1).collect();
        return format!("{trunc}…");
    }
    let out_lines = lines_of(stdout);
    let err_lines = lines_of(stderr);
    let mut combined: Vec<String> = Vec::new();
    combined.extend(
        out_lines
            .iter()
            .rev()
            .take(MAX_FAIL_LINES * 2)
            .rev()
            .cloned(),
    );
    combined.extend(
        err_lines
            .iter()
            .rev()
            .take(MAX_FAIL_LINES * 2)
            .rev()
            .cloned(),
    );
    if combined.len() > MAX_FAIL_LINES * 2 {
        let drop_n = combined.len() - MAX_FAIL_LINES * 2;
        combined.drain(..drop_n);
    }
    let raw = if combined.is_empty() {
        let t = err_msg.trim();
        if t.is_empty() {
            "failed".to_string()
        } else {
            t.to_string()
        }
    } else {
        combined.join("\n")
    };
    let redacted = redact_outbound(&raw, &[]);
    if redacted == FAIL_CLOSED_REDACTED {
        return redacted;
    }
    let mut lines: Vec<&str> = redacted
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    if lines.len() > MAX_FAIL_LINES {
        lines = lines[lines.len() - MAX_FAIL_LINES..].to_vec();
    }
    if lines.is_empty() {
        return "failed".to_string();
    }
    while lines.len() > 1 && lines.join("\n").len() > MAX_FAIL_SUMMARY {
        lines.remove(0);
    }
    let joined = lines.join("\n");
    if joined.len() <= MAX_FAIL_SUMMARY {
        joined
    } else {
        let trunc: String = joined.chars().take(MAX_FAIL_SUMMARY - 1).collect();
        format!("{trunc}…")
    }
}

pub struct RunVerifyGateOptions<'a> {
    pub worktree_path: &'a Path,
    pub base_ref: Option<&'a str>,
    pub expected_head_sha: &'a str,
    pub config: &'a WorkflowConfig,
    pub pdd_bin: Option<&'a Path>,
    pub review_before_exec_approved: bool,
    pub run_pdd_test: Option<bool>,
    pub run_pdd_prove: Option<bool>,
    pub timeout_ms: Option<u64>,
    pub env: &'a BTreeMap<String, String>,
    pub now_override_ms: Option<i64>,
    pub base_worktree_path: Option<&'a Path>,
}

fn run_step(
    name: &str,
    bin: &str,
    args: &[String],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> (VerifyCheckEntry, String) {
    let mut cmd_parts = vec![bin.to_string()];
    cmd_parts.extend_from_slice(args);
    let command = redact_outbound(&cmd_parts.join(" "), &[]);
    let res = run_bounded_subprocess(
        bin,
        args,
        cwd,
        env,
        "",
        timeout_ms,
        None,
        500,
        8 * 1024 * 1024,
        None,
        None,
    );
    let passed = res.exit_code == Some(0)
        && !res.timed_out
        && res.exit_signal.is_none()
        && res.spawn_error.is_none();
    let fallback = if res.timed_out {
        "command timed out".to_string()
    } else if let Some(ref sig) = res.exit_signal {
        format!("terminated by {sig}")
    } else if let Some(ref err) = res.spawn_error {
        err.clone()
    } else if passed {
        "ok".to_string()
    } else {
        format!(
            "exit {}",
            res.exit_code
                .map(|c| c.to_string())
                .unwrap_or_else(|| "null".to_string())
        )
    };
    let summary = summarize_output(&res.stdout, &res.stderr, &fallback, passed);
    (
        VerifyCheckEntry {
            name: name.to_string(),
            command,
            exit_code: res.exit_code,
            duration_ms: res.duration_ms,
            passed,
            summary,
        },
        res.stdout,
    )
}

pub fn detect_repo_test_command(root: &Path) -> Option<String> {
    if let Ok(pkg_raw) = fs::read_to_string(root.join("package.json")) {
        if let Ok(pkg) = serde_json::from_str::<serde_json::Value>(&pkg_raw) {
            let test_script = pkg
                .pointer("/scripts/test")
                .and_then(serde_json::Value::as_str)
                .map(str::trim)
                .unwrap_or("");
            if !test_script.is_empty()
                && !test_script
                    .to_ascii_lowercase()
                    .contains("no test specified")
            {
                if root.join("pnpm-lock.yaml").exists() {
                    return Some("pnpm test".to_string());
                }
                if root.join("yarn.lock").exists() {
                    return Some("yarn test".to_string());
                }
                if root.join("bun.lock").exists() || root.join("bun.lockb").exists() {
                    return Some("bun run test".to_string());
                }
                return Some("npm test".to_string());
            }
            let has_vitest = pkg.pointer("/dependencies/vitest").is_some()
                || pkg.pointer("/devDependencies/vitest").is_some();
            if has_vitest {
                return Some("npx vitest run".to_string());
            }
            if root.join("bun.lock").exists() || root.join("bun.lockb").exists() {
                return Some("bun test".to_string());
            }
        }
    }
    if root.join("go.mod").exists() {
        return Some("go test ./...".to_string());
    }
    if root.join("Cargo.toml").exists() {
        return Some("cargo test".to_string());
    }
    if root.join("pyproject.toml").exists()
        || root.join("pytest.ini").exists()
        || root.join("setup.cfg").exists()
        || root.join("conftest.py").exists()
    {
        let prefix = if root.join("src").exists() {
            "PYTHONPATH=src "
        } else {
            ""
        };
        return Some(format!("{prefix}pytest"));
    }
    if root.join("setup.py").exists() || root.join("requirements.txt").exists() {
        let test_dir = if root.join("tests").exists() {
            Some("tests")
        } else if root.join("test").exists() {
            Some("test")
        } else {
            None
        };
        if let Some(dir) = test_dir {
            let prefix = if root.join("src").exists() {
                "PYTHONPATH=src "
            } else {
                ""
            };
            return Some(format!("{prefix}python3 -m unittest discover -s {dir}"));
        }
    }
    if root.join("Gemfile").exists() && (root.join(".rspec").exists() || root.join("spec").exists())
    {
        return Some("bundle exec rspec".to_string());
    }
    if root.join("Package.swift").exists() {
        return Some("swift test".to_string());
    }
    if root.join("gradlew").exists() {
        return Some("./gradlew test".to_string());
    }
    if root.join("pom.xml").exists() {
        return Some("mvn test".to_string());
    }
    if root.join("CTestTestfile.cmake").exists() || root.join("CMakeLists.txt").exists() {
        return Some("ctest".to_string());
    }
    None
}

pub fn run_verify_gate(opts: &RunVerifyGateOptions<'_>) -> VerifyReceipt {
    register_env_secrets(opts.env, &[]);
    let checked_at = iso_from_ms(opts.now_override_ms.unwrap_or_else(now_ms));
    let fail_early = |name: &str, msg: &str| VerifyReceipt {
        head_sha: None,
        base_sha: None,
        checked_at: checked_at.clone(),
        passed: false,
        review_before_exec_required: false,
        untrusted_script_edits: Vec::new(),
        checks: vec![VerifyCheckEntry {
            name: name.to_string(),
            command: name.to_string(),
            exit_code: None,
            duration_ms: 0,
            passed: false,
            summary: redact_outbound(msg, &[]),
        }],
    };
    let wt_str = opts.worktree_path.to_string_lossy();
    if wt_str.trim().is_empty() || has_ctrl(&wt_str) {
        return fail_early("preflight-worktree", "Invalid worktreePath");
    }
    match fs::symlink_metadata(opts.worktree_path) {
        Ok(st) if st.file_type().is_symlink() => {
            return fail_early("preflight-worktree", "worktreePath must not be a symlink");
        }
        Ok(st) if !st.is_dir() => {
            return fail_early(
                "preflight-worktree",
                "worktreePath must be an existing directory",
            );
        }
        Err(e) => {
            return fail_early(
                "preflight-worktree",
                &format!("Unable to inspect worktreePath: {e}"),
            );
        }
        Ok(_) => {}
    }
    let raw_base = opts.base_ref.unwrap_or(&opts.config.base);
    let branch = raw_base.strip_prefix("origin/").unwrap_or(raw_base);
    if !is_valid_branch_ref(branch) {
        return fail_early("preflight-base", &format!("Invalid baseRef \"{raw_base}\""));
    }
    let trusted_base_ref = format!("origin/{branch}");
    if !is_sha40(opts.expected_head_sha) {
        return fail_early(
            "preflight-sha",
            "expectedHeadSha must be a 40-hex commit SHA",
        );
    }
    let expected_sha = opts.expected_head_sha.to_ascii_lowercase();
    let timeout_ms = opts
        .timeout_ms
        .map(|t| t.clamp(50, 240 * 60_000))
        .unwrap_or_else(|| (opts.config.timeout_minutes.clamp(1, 240) as u64) * 60_000);

    let git_dot = opts.worktree_path.join(".git");
    if let Ok(st) = fs::symlink_metadata(&git_dot) {
        if st.file_type().is_symlink() {
            return fail_early("preflight-worktree", "worktree .git must not be a symlink");
        }
    }

    let child_env = build_child_env(opts.env, None, None);
    let mut git_env = child_env.clone();
    git_env.insert("GIT_TERMINAL_PROMPT".to_string(), "0".to_string());
    let mut checks = Vec::new();

    let (mut st_chk, st_out) = run_step(
        "git-status",
        "git",
        &["status".to_string(), "--porcelain".to_string()],
        opts.worktree_path,
        &git_env,
        timeout_ms,
    );
    let dirty_count = st_out.lines().filter(|l| !l.trim().is_empty()).count();
    if !st_chk.passed || dirty_count > 0 {
        if st_chk.passed && dirty_count > 0 {
            st_chk.passed = false;
            st_chk.summary = format!("Working tree is dirty ({dirty_count} uncommitted change(s))");
        }
        checks.push(st_chk);
        return VerifyReceipt {
            head_sha: None,
            base_sha: None,
            checked_at,
            passed: false,
            review_before_exec_required: false,
            untrusted_script_edits: Vec::new(),
            checks,
        };
    }
    checks.push(st_chk);

    let (mut hd_chk, hd_out) = run_step(
        "git-head",
        "git",
        &[
            "rev-parse".to_string(),
            "--verify".to_string(),
            "HEAD".to_string(),
        ],
        opts.worktree_path,
        &git_env,
        timeout_ms,
    );
    let raw_hd = hd_out.trim();
    let actual_head = is_sha40(raw_hd).then(|| raw_hd.to_ascii_lowercase());
    if !hd_chk.passed || actual_head.as_deref() != Some(expected_sha.as_str()) {
        if hd_chk.passed {
            hd_chk.passed = false;
            hd_chk.summary = format!(
                "HEAD SHA mismatch: expected {expected_sha}, got {}",
                actual_head.as_deref().unwrap_or("invalid")
            );
        }
        checks.push(hd_chk);
        return VerifyReceipt {
            head_sha: actual_head,
            base_sha: None,
            checked_at,
            passed: false,
            review_before_exec_required: false,
            untrusted_script_edits: Vec::new(),
            checks,
        };
    }
    checks.push(hd_chk);

    let (mut bs_chk, bs_out) = run_step(
        "git-base",
        "git",
        &[
            "rev-parse".to_string(),
            "--verify".to_string(),
            trusted_base_ref.clone(),
        ],
        opts.worktree_path,
        &git_env,
        timeout_ms,
    );
    let raw_bs = bs_out.trim();
    let base_sha = is_sha40(raw_bs).then(|| raw_bs.to_ascii_lowercase());
    if !bs_chk.passed || base_sha.is_none() {
        if bs_chk.passed {
            bs_chk.passed = false;
            bs_chk.summary = format!("Invalid base SHA for {trusted_base_ref}");
        }
        checks.push(bs_chk);
        return VerifyReceipt {
            head_sha: actual_head,
            base_sha: None,
            checked_at,
            passed: false,
            review_before_exec_required: false,
            untrusted_script_edits: Vec::new(),
            checks,
        };
    }
    checks.push(bs_chk);

    let (df_chk, df_out) = run_step(
        "git-diff",
        "git",
        &[
            "diff".to_string(),
            "--no-renames".to_string(),
            "--name-only".to_string(),
            "-z".to_string(),
            format!("{trusted_base_ref}...HEAD"),
        ],
        opts.worktree_path,
        &git_env,
        timeout_ms,
    );
    let df_passed = df_chk.passed;
    checks.push(df_chk);
    if !df_passed {
        return VerifyReceipt {
            head_sha: actual_head,
            base_sha,
            checked_at,
            passed: false,
            review_before_exec_required: false,
            untrusted_script_edits: Vec::new(),
            checks,
        };
    }

    let changed_files: Vec<String> = if df_out.contains('\0') {
        df_out
            .split('\0')
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .collect()
    } else {
        df_out
            .lines()
            .filter(|s| !s.is_empty())
            .map(str::to_string)
            .collect()
    };
    let script_check = detect_build_script_edits(&changed_files);
    if script_check.has_untrusted_script_edits && !opts.review_before_exec_approved {
        checks.push(VerifyCheckEntry {
            name: "review-before-exec".to_string(),
            command: "detectBuildScriptEdits".to_string(),
            exit_code: Some(1),
            duration_ms: 0,
            passed: false,
            summary: redact_outbound(
                &format!(
                    "Untrusted build/test script edits require review-before-exec: {}",
                    script_check.matched_files.join(", ")
                ),
                &[],
            ),
        });
        return VerifyReceipt {
            head_sha: actual_head,
            base_sha,
            checked_at,
            passed: false,
            review_before_exec_required: true,
            untrusted_script_edits: script_check.matched_files,
            checks,
        };
    }
    if script_check.has_untrusted_script_edits {
        checks.push(VerifyCheckEntry {
            name: "review-before-exec".to_string(),
            command: "detectBuildScriptEdits".to_string(),
            exit_code: Some(0),
            duration_ms: 0,
            passed: true,
            summary: "review-before-exec approved for script edits".to_string(),
        });
    }

    let base_vc = base_sha
        .as_ref()
        .map(|bsha| load_verify_config(opts.worktree_path, Some(bsha.as_str())));
    let has_trusted_verify = base_vc
        .as_ref()
        .is_some_and(|vc| *vc.load_status() != VerifyLoadStatus::Absent);
    let should_prove = opts.run_pdd_prove == Some(true)
        || (opts.run_pdd_prove != Some(false) && has_trusted_verify);
    let mut ran_prove = false;

    if let Some(pdd_bin) = opts.pdd_bin {
        let pdd_str = pdd_bin.to_string_lossy().into_owned();
        let (lint_chk, _) = run_step(
            "pdd-lint",
            &pdd_str,
            &[
                "lint".to_string(),
                "--diff".to_string(),
                trusted_base_ref.clone(),
            ],
            opts.worktree_path,
            &child_env,
            timeout_ms,
        );
        checks.push(lint_chk);

        let should_test = opts
            .run_pdd_test
            .unwrap_or_else(|| has_story_changes(&changed_files));
        if should_test {
            let (test_chk, _) = run_step(
                "pdd-test",
                &pdd_str,
                &["test".to_string()],
                opts.worktree_path,
                &child_env,
                timeout_ms,
            );
            checks.push(test_chk);
        }

        if should_prove {
            ran_prove = true;
            let mut prove_args = vec![
                "prove".to_string(),
                "--base".to_string(),
                trusted_base_ref.clone(),
                "--trust-base".to_string(),
            ];
            // Never activate `--focused` on legacy `verify.paths`, deleted files, no-op/non-test
            // recipes, or target-filtered checks (such as `cargo test --lib`) that skip changed
            // integration tests. Only explicit `verify.checks[]` whose substantive test commands
            // cover every changed file and changed test file may narrow `pdd prove`.
            let checks_match_diff = base_vc.as_ref().is_some_and(|vc| {
                *vc.load_status() == VerifyLoadStatus::Ok
                    && vc.has_explicit_checks()
                    && !changed_files.is_empty()
                    && changed_files.iter().all(|f| {
                        opts.worktree_path.join(f).exists()
                            && vc.explicit_checks().any(|c| {
                                c.matches_file(f)
                                    && is_substantive_test_check_command(c.run())
                                    && (!is_test_file_for_focus(f)
                                        || check_command_covers_test_file(c.run(), f))
                            })
                    })
            });
            if checks_match_diff {
                prove_args.push("--focused".to_string());
            }
            let (prove_chk, _) = run_step(
                "pdd-prove",
                &pdd_str,
                &prove_args,
                opts.worktree_path,
                &child_env,
                timeout_ms,
            );
            checks.push(prove_chk);
        }
    }

    let effective_verify = if !opts.config.verify_command.trim().is_empty() {
        Some(opts.config.verify_command.clone())
    } else if ran_prove && has_trusted_verify {
        None
    } else {
        detect_repo_test_command(opts.worktree_path)
    };
    if let Some(ref verify_cmd) = effective_verify {
        match parse_safe_command(verify_cmd) {
            Ok(cmd) => {
                let mut step_env = child_env.clone();
                step_env.extend(cmd.env_overrides);
                let (repo_chk, _) = run_step(
                    "repo-tests",
                    &cmd.bin,
                    &cmd.args,
                    opts.worktree_path,
                    &step_env,
                    timeout_ms,
                );
                checks.push(repo_chk);
            }
            Err(reason) => {
                checks.push(VerifyCheckEntry {
                    name: "repo-tests".to_string(),
                    command: redact_outbound(verify_cmd, &[]),
                    exit_code: None,
                    duration_ms: 0,
                    passed: false,
                    summary: redact_outbound(&reason, &[]),
                });
            }
        }
    }

    if let (Some(ref bsha), Some(ref base_vc)) = (&base_sha, &base_vc) {
        if matches!(
            base_vc.load_status(),
            VerifyLoadStatus::Invalid | VerifyLoadStatus::Unreadable
        ) {
            let fallback = if *base_vc.load_status() == VerifyLoadStatus::Unreadable {
                "verify config unreadable"
            } else {
                "verify config invalid"
            };
            let msg = if base_vc.errors().is_empty() {
                fallback.to_string()
            } else {
                base_vc.errors().join("; ")
            };
            checks.push(VerifyCheckEntry {
                name: "verify-config".to_string(),
                command: "pdd.json".to_string(),
                exit_code: Some(1),
                duration_ms: 0,
                passed: false,
                summary: redact_outbound(&msg, &[]),
            });
        } else if *base_vc.load_status() == VerifyLoadStatus::Ok {
            let ext_matches = match_external_checks(base_vc, &changed_files);
            let perf_matches = match_perf_checks(base_vc, &changed_files);
            if !ext_matches.is_empty() || !perf_matches.is_empty() {
                let mut all_needs: Vec<String> = Vec::new();
                for r in &ext_matches {
                    all_needs.extend(r.needs().iter().cloned());
                }
                for r in &perf_matches {
                    all_needs.extend(r.needs().iter().cloned());
                }
                let env_map: std::collections::HashMap<String, String> = opts
                    .env
                    .iter()
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect();
                let caps = detect_host_capabilities(&all_needs, Some(&env_map));
                for r in &ext_matches {
                    let missing = caps.missing_for(r.needs());
                    if !missing.is_empty() {
                        checks.push(VerifyCheckEntry {
                            name: format!("external:{}", r.id()),
                            command: redact_outbound(r.run(), &[]),
                            exit_code: Some(1),
                            duration_ms: 0,
                            passed: false,
                            summary: redact_outbound(
                                &format!("missing host capability: {}", missing.join(", ")),
                                &[],
                            ),
                        });
                        continue;
                    }
                    match parse_safe_command(r.run()) {
                        Ok(cmd) => {
                            let mut step_env = child_env.clone();
                            step_env.extend(cmd.env_overrides);
                            let step_to = r.timeout_ms().map_or(timeout_ms, |t| timeout_ms.min(t));
                            let (chk, _) = run_step(
                                &format!("external:{}", r.id()),
                                &cmd.bin,
                                &cmd.args,
                                opts.worktree_path,
                                &step_env,
                                step_to,
                            );
                            checks.push(chk);
                        }
                        Err(reason) => {
                            checks.push(VerifyCheckEntry {
                                name: format!("external:{}", r.id()),
                                command: redact_outbound(r.run(), &[]),
                                exit_code: Some(1),
                                duration_ms: 0,
                                passed: false,
                                summary: redact_outbound(&reason, &[]),
                            });
                        }
                    }
                }

                let mut runnable_perf = Vec::new();
                for r in &perf_matches {
                    let missing = caps.missing_for(r.needs());
                    if !missing.is_empty() {
                        checks.push(VerifyCheckEntry {
                            name: format!("perf:{}", r.id()),
                            command: redact_outbound(r.run(), &[]),
                            exit_code: Some(1),
                            duration_ms: 0,
                            passed: false,
                            summary: redact_outbound(
                                &format!("missing host capability: {}", missing.join(", ")),
                                &[],
                            ),
                        });
                        continue;
                    }
                    match parse_safe_command(r.run()) {
                        Ok(cmd) => runnable_perf.push((r, cmd)),
                        Err(reason) => {
                            checks.push(VerifyCheckEntry {
                                name: format!("perf:{}", r.id()),
                                command: redact_outbound(r.run(), &[]),
                                exit_code: Some(1),
                                duration_ms: 0,
                                passed: false,
                                summary: redact_outbound(&reason, &[]),
                            });
                        }
                    }
                }

                if !runnable_perf.is_empty() {
                    let mut base_wt: Option<std::path::PathBuf> = None;
                    let mut tmp_parent: Option<std::path::PathBuf> = None;
                    let mut linked_nm: Option<std::path::PathBuf> = None;
                    let mut base_err: Option<String> = None;

                    if let Some(explicit_base) = opts.base_worktree_path {
                        let meta = fs::symlink_metadata(explicit_base).ok();
                        if meta
                            .as_ref()
                            .is_some_and(|m| !m.file_type().is_symlink() && m.is_dir())
                        {
                            base_wt = Some(explicit_base.to_path_buf());
                        } else {
                            base_err = Some("invalid baseWorktreePath".to_string());
                        }
                    } else {
                        let uniq = uuid::Uuid::new_v4();
                        let candidate =
                            std::env::temp_dir().join(format!("pdd-verify-perf-{uniq}"));
                        match fs::create_dir_all(&candidate) {
                            Ok(()) => {
                                let wt_dst = candidate.join("base");
                                let (add_chk, _) = run_step(
                                    "git-perf-base-add",
                                    "git",
                                    &[
                                        "worktree".to_string(),
                                        "add".to_string(),
                                        "--detach".to_string(),
                                        wt_dst.to_string_lossy().into_owned(),
                                        bsha.clone(),
                                    ],
                                    opts.worktree_path,
                                    &git_env,
                                    timeout_ms,
                                );
                                if add_chk.passed {
                                    tmp_parent = Some(candidate);
                                    let nm_src = opts.worktree_path.join("node_modules");
                                    let nm_dst = wt_dst.join("node_modules");
                                    let nm_ok = fs::symlink_metadata(&nm_src)
                                        .ok()
                                        .is_some_and(|m| !m.file_type().is_symlink() && m.is_dir());
                                    if nm_ok
                                        && !nm_dst.exists()
                                        && !changed_files.iter().any(|f| is_nm_touched_path(f))
                                        && symlink_dir_best_effort(&nm_src, &nm_dst)
                                    {
                                        linked_nm = Some(nm_dst);
                                    }
                                    base_wt = Some(wt_dst);
                                } else {
                                    let _ = fs::remove_dir_all(&candidate);
                                    let _ = run_step(
                                        "git-perf-base-prune",
                                        "git",
                                        &["worktree".to_string(), "prune".to_string()],
                                        opts.worktree_path,
                                        &git_env,
                                        timeout_ms,
                                    );
                                    base_err = Some(format!(
                                        "unable to create base worktree: {}",
                                        add_chk.summary
                                    ));
                                }
                            }
                            Err(e) => {
                                base_err = Some(format!("unable to create temp dir: {e}"));
                            }
                        }
                    }

                    for (r, cmd) in &runnable_perf {
                        let Some(ref bdir) = base_wt else {
                            checks.push(VerifyCheckEntry {
                                name: format!("perf:{}", r.id()),
                                command: redact_outbound(r.run(), &[]),
                                exit_code: Some(1),
                                duration_ms: 0,
                                passed: false,
                                summary: redact_outbound(
                                    base_err.as_deref().unwrap_or("base worktree unavailable"),
                                    &[],
                                ),
                            });
                            continue;
                        };
                        let mut p_env = child_env.clone();
                        p_env.extend(cmd.env_overrides.clone());
                        let p_timeout = r.timeout_ms().map_or(timeout_ms, |t| timeout_ms.min(t));
                        let mut base_vals = Vec::with_capacity(r.samples());
                        let mut head_vals = Vec::with_capacity(r.samples());
                        let mut total_dur: u64 = 0;
                        let mut sample_fail: Option<(String, Option<i32>)> = None;
                        for i in 0..r.samples() {
                            if sample_fail.is_some() {
                                break;
                            }
                            for (side, dir, dest) in [
                                ("base", bdir.as_path(), &mut base_vals),
                                ("head", opts.worktree_path, &mut head_vals),
                            ] {
                                let (s_chk, s_out) = run_step(
                                    &format!("perf:{}:{side}", r.id()),
                                    &cmd.bin,
                                    &cmd.args,
                                    dir,
                                    &p_env,
                                    p_timeout,
                                );
                                total_dur = total_dur.saturating_add(s_chk.duration_ms);
                                if !s_chk.passed {
                                    sample_fail = Some((
                                        format!("{side} sample {}: {}", i + 1, s_chk.summary),
                                        s_chk.exit_code,
                                    ));
                                    break;
                                }
                                let metric = extract_perf_metric(
                                    r.metric(),
                                    Some(s_chk.duration_ms as f64),
                                    &s_out,
                                );
                                if !metric.ok() {
                                    sample_fail = Some((
                                        format!("{side} sample {}: {}", i + 1, metric.reason()),
                                        Some(1),
                                    ));
                                    break;
                                }
                                if let Some(val) = metric.value() {
                                    dest.push(val);
                                }
                            }
                        }
                        if let Some((msg, code)) = sample_fail {
                            checks.push(VerifyCheckEntry {
                                name: format!("perf:{}", r.id()),
                                command: redact_outbound(r.run(), &[]),
                                exit_code: code,
                                duration_ms: total_dur,
                                passed: false,
                                summary: redact_outbound(&msg, &[]),
                            });
                            continue;
                        }
                        let ev = evaluate_perf_budget(
                            &base_vals,
                            &head_vals,
                            r.max_regression_pct(),
                            r.max_absolute_ms(),
                            r.min_delta_ms(),
                            r.metric(),
                        );
                        checks.push(VerifyCheckEntry {
                            name: format!("perf:{}", r.id()),
                            command: redact_outbound(r.run(), &[]),
                            exit_code: Some(if ev.passed() { 0 } else { 1 }),
                            duration_ms: total_dur,
                            passed: ev.passed(),
                            summary: redact_outbound(ev.summary(), &[]),
                        });
                    }

                    if let Some(ref nm) = linked_nm {
                        if fs::symlink_metadata(nm)
                            .ok()
                            .is_some_and(|m| m.file_type().is_symlink())
                        {
                            let _ = fs::remove_file(nm).or_else(|_| fs::remove_dir(nm));
                        }
                    }
                    if let Some(ref tp) = tmp_parent {
                        let mut rm_ok = false;
                        if let Some(ref bdir) = base_wt {
                            let (rm_chk, _) = run_step(
                                "git-perf-base-rm",
                                "git",
                                &[
                                    "worktree".to_string(),
                                    "remove".to_string(),
                                    "--force".to_string(),
                                    bdir.to_string_lossy().into_owned(),
                                ],
                                opts.worktree_path,
                                &git_env,
                                timeout_ms,
                            );
                            rm_ok = rm_chk.passed;
                        }
                        let _ = fs::remove_dir_all(tp);
                        if !rm_ok {
                            let _ = run_step(
                                "git-perf-base-prune",
                                "git",
                                &["worktree".to_string(), "prune".to_string()],
                                opts.worktree_path,
                                &git_env,
                                timeout_ms,
                            );
                        }
                    }
                }
            }
        }
    }

    let (mut post_chk, post_out) = run_step(
        "git-head-post",
        "git",
        &[
            "rev-parse".to_string(),
            "--verify".to_string(),
            "HEAD".to_string(),
        ],
        opts.worktree_path,
        &git_env,
        timeout_ms,
    );
    let post_sha = is_sha40(post_out.trim()).then(|| post_out.trim().to_ascii_lowercase());
    if !post_chk.passed || post_sha != actual_head {
        post_chk.passed = false;
        post_chk.summary = format!(
            "HEAD SHA drifted during verification: expected {}, got {}",
            actual_head.as_deref().unwrap_or("invalid"),
            post_sha.as_deref().unwrap_or("invalid")
        );
    }
    checks.push(post_chk);

    let all_passed = checks.iter().all(|c| c.passed);
    VerifyReceipt {
        head_sha: actual_head,
        base_sha,
        checked_at,
        passed: all_passed,
        review_before_exec_required: false,
        untrusted_script_edits: script_check.matched_files,
        checks,
    }
}

pub fn verify_receipt_matches_head(
    receipt: &VerifyReceipt,
    head_sha: &str,
) -> Result<(), &'static str> {
    if !is_sha40(head_sha) {
        return Err("invalid-head-sha");
    }
    let Some(ref r_sha) = receipt.head_sha else {
        return Err("invalid-receipt-head-sha");
    };
    if !is_sha40(r_sha) {
        return Err("invalid-receipt-head-sha");
    }
    if receipt.review_before_exec_required {
        return Err("review-before-exec-required");
    }
    if !receipt.passed {
        return Err("receipt-not-passed");
    }
    if !r_sha.eq_ignore_ascii_case(head_sha) {
        return Err("head-sha-mismatch");
    }
    for c in &receipt.checks {
        if c.name.trim().is_empty() || !c.passed || c.exit_code.is_some_and(|code| code != 0) {
            return Err("invalid-or-failed-checks");
        }
    }
    if let Some(ref bs) = receipt.base_sha {
        if !is_sha40(bs) {
            return Err("invalid-receipt-base-sha");
        }
    }
    if DateTime::parse_from_rfc3339(&receipt.checked_at).is_err() {
        return Err("invalid-checked-at");
    }
    Ok(())
}

#[cfg(unix)]
fn symlink_dir_best_effort(src: &Path, dst: &Path) -> bool {
    std::os::unix::fs::symlink(src, dst).is_ok()
}

#[cfg(windows)]
fn symlink_dir_best_effort(src: &Path, dst: &Path) -> bool {
    std::os::windows::fs::symlink_dir(src, dst).is_ok()
}

#[cfg(not(any(unix, windows)))]
fn symlink_dir_best_effort(_src: &Path, _dst: &Path) -> bool {
    false
}

fn is_test_file_for_focus(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    if [
        ".json", ".jsonl", ".md", ".mdx", ".txt", ".yml", ".yaml", ".toml", ".ini", ".cfg",
        ".snap", ".svg", ".png", ".jpg", ".jpeg", ".gif", ".webp", ".pdf", ".csv", ".tsv", ".xml",
        ".html", ".css", ".lock", ".sql",
    ]
    .iter()
    .any(|ext| lower.ends_with(ext))
    {
        return false;
    }
    is_test_target_file(path) || is_colocated_test_path(path) || is_test_owned_path(path)
}

fn is_nm_touched_path(rel: &str) -> bool {
    let lower = rel.to_ascii_lowercase();
    lower.split('/').any(|seg| {
        matches!(
            seg,
            "package.json"
                | "package-lock.json"
                | "npm-shrinkwrap.json"
                | "pnpm-lock.yaml"
                | "yarn.lock"
                | "bun.lock"
                | "bun.lockb"
                | "node_modules"
        )
    })
}
