// Prompt: prompts/cli/pdd-cli.prompt.md

//! Top-level CLI dispatcher wiring argument parsing, direct-target resolution,
//! PATH diagnostics, all subcommands across M1–M6, and post-command skill sync / release notice.

mod affected_test;
mod ai_lint;
mod authoring;
mod autopilot;
mod ecosystem;
mod jit;
mod promotion;
pub mod readonly_agent;
mod request_access;
mod telemetry;

use crate::catalog::{render_help_with_docs_and_options, render_topic_with_docs};
use crate::completion::render_completion;
pub use crate::dispatch::authoring::{
    build_lint_remote_check_options, build_test_check_options, build_try_options,
};
use crate::dispatch::authoring::{
    dispatch_draw, dispatch_lint, dispatch_owner, dispatch_prove, dispatch_status, dispatch_test,
    dispatch_try, dispatch_vector_export, validate_scenario_only,
};
use crate::dispatch::autopilot::{dispatch_autopilot, dispatch_metrics};
use crate::dispatch::ecosystem::{
    current_version, dispatch_accounts, dispatch_doctor, dispatch_init, dispatch_install,
    dispatch_jobs, dispatch_mcp, dispatch_setup, dispatch_uninstall, dispatch_update,
    dispatch_version,
};
pub use crate::dispatch::jit::jit_request_for_plan;
use crate::dispatch::jit::{dispatch_jit, refuse_offline_without_jit};
use crate::parser::{parse_argv, parse_argv_with_entry, OptionValue, ResolvedDirectTarget};
use pdd_core::project_entry::{
    resolve_project_entry_in_dir, select_root_ui_prompt_in_dir, ProjectEntryResolution,
};
use pdd_infra::fs_safe::read_json_object_quiet;
use pdd_infra::path::{posix_basename, rel_posix};
use pdd_infra::subprocess::{lookup_env_ci, write_stderr_safe, write_stdout_epipe_safe};
use pdd_setup::install::path_diag::path_diagnostic;
use pdd_setup::project::sync_owned_user_skills_and_global_blocks;
use pdd_setup::skills::{
    complete_legacy_update_skill_handoff, parse_abs_env_path, user_skill_root_paths,
    SyncSkillsOptions,
};
use regex::Regex;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const SKIP_DIRECT_WALK_DIRS: &[&str] = &[
    ".git",
    "node_modules",
    "dist",
    "build",
    "coverage",
    ".next",
    ".cache",
    "vendor",
    ".pdd",
];
const NON_SCENARIO_TEST_DIRS: &[&str] = &[
    "fixtures",
    "__fixtures__",
    "mocks",
    "__mocks__",
    "snapshots",
    "__snapshots__",
    "data",
    "testdata",
    "golden",
    "cassettes",
];
/// Strict allowlist of CLI entrypoints permitted to run one-time legacy shell
/// auto-switch block cleanup. Read-only, `--json`, `lint`, `status`, `doctor`,
/// `uninstall`, `request-access`, `install`, and `--version` commands NEVER rewrite
/// shell rc files.
const AUTO_SWITCH_CLEANUP_ROUTES: &[&str] = &["setup", "accounts", "tool"];
const AUTO_SWITCH_CLEANUP_MARKER_FILE: &str = "pdd-auto-switch-cleanup.version";

/// Entrypoints that complete the strictly-fingerprinted 0.1.68 -> 0.2.0 legacy
/// `pdd-autopilot` -> `autopilot` skill handoff when present. `doctor` stays
/// strictly read-only.
const LEGACY_UPDATE_HANDOFF_ROUTES: &[&str] = &[
    "setup",
    "init",
    "lint",
    "draw",
    "prove",
    "status",
    "autopilot",
    "runtime-check",
    "runtime-try",
    "mcp",
    "version",
    "version-detailed",
];

fn is_platform_pdd_package(dir: &Path) -> bool {
    let manifest_name = read_json_object_quiet(&dir.join("package.json"))
        .and_then(|obj| obj.get("name").and_then(|v| v.as_str()).map(String::from));
    if let Some(name) = manifest_name {
        if name.starts_with("@promptdriven/pdd-") {
            return true;
        }
    }
    let dir_name = dir.file_name().and_then(|n| n.to_str()).unwrap_or("");
    let parent_name = dir
        .parent()
        .and_then(|p| p.file_name())
        .and_then(|n| n.to_str())
        .unwrap_or("");
    parent_name == "@promptdriven" && dir_name.starts_with("pdd-")
}

fn is_main_pdd_package(dir: &Path) -> bool {
    let manifest = dir.join("package.json");
    if !manifest.is_file() {
        return false;
    }
    read_json_object_quiet(&manifest)
        .and_then(|obj| obj.get("name").and_then(|v| v.as_str()).map(String::from))
        .is_none_or(|name| name == "@promptdriven/pdd")
}

/// Derive the `@promptdriven/pdd` package root from `PDD_PACKAGE_ROOT` or `current_bin`.
/// When `current_bin` lives inside a platform binary package (`@promptdriven/pdd-<platform>/bin/pdd`)
/// and `PDD_PACKAGE_ROOT` is unset (for example an un-updated 0.1.68 MCP config invoking the
/// platform binary directly), resolves to the sibling or enclosing `@promptdriven/pdd` package
/// so bundled `@promptdriven/runtime-client` and skills remain discoverable.
pub fn derive_package_root(
    env: &BTreeMap<String, String>,
    current_bin: Option<&Path>,
) -> Option<PathBuf> {
    if let Some(explicit) = lookup_env_ci(env, "PDD_PACKAGE_ROOT")
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        return Some(PathBuf::from(explicit));
    }
    let bin = current_bin?;
    let candidates = [Some(bin.to_path_buf()), fs::canonicalize(bin).ok()];
    for cand in candidates.into_iter().flatten() {
        let Some(pkg_dir) = cand.parent().and_then(|p| p.parent()) else {
            continue;
        };
        if !pkg_dir.join("package.json").is_file() {
            continue;
        }
        if is_platform_pdd_package(pkg_dir) {
            // 1. Hoisted layout: .../node_modules/@promptdriven/{pdd,pdd-<platform>}
            if let Some(sibling) = pkg_dir.parent().map(|scope| scope.join("pdd")) {
                if is_main_pdd_package(&sibling) {
                    return Some(sibling);
                }
            }
            // 2. Nested layout: .../@promptdriven/pdd/node_modules/@promptdriven/pdd-<platform>
            if let Some(enclosing) = pkg_dir
                .parent()
                .and_then(|scope| scope.parent())
                .filter(|nm| nm.file_name().and_then(|n| n.to_str()) == Some("node_modules"))
                .and_then(|nm| nm.parent())
            {
                if is_main_pdd_package(enclosing) {
                    return Some(enclosing.to_path_buf());
                }
            }
        }
        return Some(pkg_dir.to_path_buf());
    }
    None
}

const SKIP_SKILL_SYNC_ROUTES: &[&str] = &[
    "help",
    "version",
    "version-detailed",
    "completion",
    "autopilot",
    "metrics",
    "file-owner",
    "status",
    "init",
    "lint",
    "draw",
    "prove",
    "vector-export",
    "mcp",
    "setup",
    "install",
    "uninstall",
    "request-access",
    "telemetry",
    "doctor",
    "update",
];

pub struct RunCliOptions<'a> {
    pub cwd: &'a Path,
    pub env: &'a BTreeMap<String, String>,
    pub package_root: Option<&'a Path>,
    pub current_bin: Option<&'a Path>,
    pub stdin_is_tty: bool,
    pub stdout_is_tty: bool,
    pub stderr_is_tty: bool,
}

fn non_scenario_json_name_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:\..+|cases|.*-cases|tsconfig(?:\.[^/]+)?|jsconfig|package(?:-lock)?|npm-shrinkwrap|composer|biome|deno|jsr|eslint|prettier|vitest|jest|babel|firebase|firestore\.indexes|vercel|netlify|wrangler)\.json$").expect("re")
    })
}

fn find_local_project_root(cwd: &Path) -> Option<PathBuf> {
    let mut dir = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    for _ in 0..32 {
        if dir.join(".git").exists() {
            return Some(dir);
        }
        let Some(parent) = dir.parent() else {
            break;
        };
        if parent == dir {
            break;
        }
        dir = parent.to_path_buf();
    }
    let base = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    if ["user_stories", "tests", "test", "prompts", "pdd.json"]
        .iter()
        .any(|sub| base.join(sub).exists())
    {
        return Some(base);
    }
    None
}

fn entry_operand_for_cwd(root: &Path, cwd: &Path, entry: &str) -> String {
    let real_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let abs_entry = real_root.join(entry);
    relative_posix_between(&real_cwd, &abs_entry).unwrap_or_else(|| entry.to_string())
}

fn resolve_entry_for_cwd(cwd: &Path) -> (PathBuf, ProjectEntryResolution) {
    let root = find_local_project_root(cwd).unwrap_or_else(|| cwd.to_path_buf());
    let mut resolved = resolve_project_entry_in_dir(&root);
    if resolved.present && resolved.valid {
        if let Some(entry) = resolved.entry.as_deref() {
            resolved.entry = Some(entry_operand_for_cwd(&root, cwd, entry));
        }
    }
    (root, resolved)
}

fn walk_project_rel_files(
    root: &Path,
    start_dir: &str,
    skip_test_fixture_dirs: bool,
    suffix: &str,
) -> Vec<String> {
    let abs_start = root.join(start_dir);
    let Ok(meta) = fs::symlink_metadata(&abs_start) else {
        return Vec::new();
    };
    if !meta.file_type().is_dir() || meta.file_type().is_symlink() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut stack = vec![(start_dir.to_string(), 0usize)];
    while let Some((rel_dir, depth)) = stack.pop() {
        if depth > 6 || out.len() >= 2000 {
            continue;
        }
        let Ok(entries) = fs::read_dir(root.join(&rel_dir)) else {
            continue;
        };
        let mut sorted: Vec<_> = entries.flatten().collect();
        sorted.sort_by_key(|e| e.file_name());
        for entry in sorted {
            if out.len() >= 2000 {
                break;
            }
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            if ft.is_symlink() {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            let rel = format!("{rel_dir}/{name}");
            if ft.is_dir() {
                if !SKIP_DIRECT_WALK_DIRS.contains(&name.as_str())
                    && (!skip_test_fixture_dirs
                        || !NON_SCENARIO_TEST_DIRS.contains(&name.to_ascii_lowercase().as_str()))
                {
                    stack.push((rel, depth + 1));
                }
            } else if ft.is_file() && (suffix.is_empty() || name.ends_with(suffix)) {
                out.push(rel);
            }
        }
    }
    out.sort();
    out
}

fn relative_posix_between(from: &Path, to: &Path) -> Option<String> {
    let from_comps: Vec<_> = from.components().collect();
    let to_comps: Vec<_> = to.components().collect();
    let mut common = 0usize;
    while common < from_comps.len()
        && common < to_comps.len()
        && from_comps[common] == to_comps[common]
    {
        common += 1;
    }
    if common == 0 && (from.is_absolute() || to.is_absolute()) {
        return None;
    }
    let mut parts: Vec<String> = Vec::new();
    for _ in common..from_comps.len() {
        parts.push("..".to_string());
    }
    for comp in &to_comps[common..] {
        parts.push(comp.as_os_str().to_str()?.to_string());
    }
    if parts.is_empty() {
        Some(".".to_string())
    } else {
        Some(parts.join("/"))
    }
}

/// Resolve a bare operand like a Story slug, Story/test path (excluding fixtures),
/// or unique prompt stem into a `ResolvedDirectTarget`.
pub fn resolve_local_direct_target(word: &str, cwd: &Path) -> Option<ResolvedDirectTarget> {
    if word.is_empty()
        || word.trim().is_empty()
        || word.starts_with('-')
        || word
            .chars()
            .any(|c| (c as u32) <= 0x1f || (c as u32) == 0x7f)
    {
        return None;
    }
    let root = find_local_project_root(cwd)?;
    let real_root = fs::canonicalize(&root).ok()?;
    let real_cwd = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let clean = word.replace('\\', "/");
    let clean = clean.strip_prefix("./").unwrap_or(&clean);

    if clean.contains('/') || clean.ends_with(".md") || clean.ends_with(".json") {
        let mut candidates = vec![real_cwd.join(word)];
        let from_root = root.join(clean);
        if from_root != candidates[0] {
            candidates.push(from_root);
        }
        for (idx, candidate) in candidates.iter().enumerate() {
            let Ok(real_cand) = fs::canonicalize(candidate) else {
                continue;
            };
            if !real_cand.is_file() {
                continue;
            }
            let Some(rel) = rel_posix(&real_root, &real_cand) else {
                continue;
            };
            if rel.is_empty() || rel == ".." || rel.starts_with("../") {
                continue;
            }
            let parts: Vec<&str> = rel.split('/').collect();
            let base = *parts.last().unwrap_or(&"");
            let dirs = &parts[..parts.len().saturating_sub(1)];
            let operand = if idx == 0 {
                word.to_string()
            } else {
                rel.clone()
            };
            if rel.ends_with(".md")
                && dirs.contains(&"user_stories")
                && !base.eq_ignore_ascii_case("plan.md")
                && !base.eq_ignore_ascii_case("readme.md")
            {
                return Some(ResolvedDirectTarget {
                    kind: "story".to_string(),
                    operand,
                });
            }
            if let Some(t_idx) = dirs.iter().position(|&p| p == "test" || p == "tests") {
                if rel.ends_with(".json")
                    && !non_scenario_json_name_re().is_match(base)
                    && !dirs[t_idx + 1..]
                        .iter()
                        .any(|p| NON_SCENARIO_TEST_DIRS.contains(&p.to_ascii_lowercase().as_str()))
                {
                    return Some(ResolvedDirectTarget {
                        kind: "story".to_string(),
                        operand,
                    });
                }
            }
        }
        return None;
    }

    let story_files = walk_project_rel_files(&root, "user_stories", false, ".md");
    if story_files.iter().any(|rel| {
        let base = posix_basename(rel);
        !base.eq_ignore_ascii_case("plan.md")
            && !base.eq_ignore_ascii_case("readme.md")
            && base.strip_suffix(".md") == Some(clean)
    }) {
        return Some(ResolvedDirectTarget {
            kind: "story".to_string(),
            operand: word.to_string(),
        });
    }

    for test_dir in ["tests", "test"] {
        let test_files = walk_project_rel_files(&root, test_dir, true, ".json");
        if test_files.iter().any(|rel| {
            let base = posix_basename(rel);
            !non_scenario_json_name_re().is_match(base) && base.strip_suffix(".json") == Some(clean)
        }) {
            return Some(ResolvedDirectTarget {
                kind: "story".to_string(),
                operand: word.to_string(),
            });
        }
    }

    let prompt_files = walk_project_rel_files(&root, "prompts", false, ".prompt.md");
    let matching_prompts: Vec<&String> = prompt_files
        .iter()
        .filter(|rel| posix_basename(rel).strip_suffix(".prompt.md") == Some(clean))
        .collect();
    if matching_prompts.len() == 1 {
        let abs_p = real_root.join(matching_prompts[0]);
        let operand = relative_posix_between(&real_cwd, &abs_p)
            .unwrap_or_else(|| matching_prompts[0].clone());
        return Some(ResolvedDirectTarget {
            kind: "prompt".to_string(),
            operand,
        });
    }
    None
}

/// Resolve existing `(SKILL.md, references/prompting.md)` paths for help output without
/// ever falling back to `cwd`.
pub fn resolve_help_doc_paths(opts: &RunCliOptions<'_>) -> Option<(PathBuf, PathBuf)> {
    const SKILL_REL: &str = "skills/pdd/SKILL.md";
    const GUIDE_REL: &str = "skills/pdd/references/prompting.md";

    let explicit_pkg_env = opts
        .env
        .get("PDD_PACKAGE_ROOT")
        .is_some_and(|s| !s.trim().is_empty());

    if let Some(root) = opts.package_root {
        let skill = root.join(SKILL_REL);
        let guide = root.join(GUIDE_REL);
        if (skill.is_file() && guide.is_file()) || explicit_pkg_env || opts.current_bin.is_none() {
            return Some((skill, guide));
        }
    }

    if let Some(bin) = opts.current_bin {
        let canonical = fs::canonicalize(bin).unwrap_or_else(|_| bin.to_path_buf());
        let mut cur = canonical.parent();
        for _ in 0..4 {
            let Some(dir) = cur else { break };
            let skill = dir.join(SKILL_REL);
            let guide = dir.join(GUIDE_REL);
            if skill.is_file() && guide.is_file() {
                return Some((skill, guide));
            }
            cur = dir.parent();
        }
    }

    let home = match opts.env.get("HOME") {
        Some(h) if !h.trim().is_empty() && Path::new(h).is_absolute() => Some(PathBuf::from(h)),
        Some(_) => None,
        None => dirs::home_dir(),
    };
    let claude_config_dir = parse_abs_env_path(opts.env, "CLAUDE_CONFIG_DIR");
    let codex_home = parse_abs_env_path(opts.env, "CODEX_HOME");

    let skill_dirs: Vec<PathBuf> = user_skill_root_paths(
        home.as_deref().unwrap_or_else(|| Path::new("")),
        claude_config_dir.as_deref(),
        codex_home.as_deref(),
    )
    .into_iter()
    .map(|root| root.join("pdd"))
    .collect();

    for skill_dir in skill_dirs {
        let skill = skill_dir.join("SKILL.md");
        let guide = skill_dir.join("references/prompting.md");
        if skill.is_file() && guide.is_file() {
            return Some((skill, guide));
        }
    }
    None
}

pub fn run_cli(argv: &[String], opts: &RunCliOptions<'_>) -> i32 {
    let mut plan = if argv.is_empty() {
        let (_root, entry_res) = resolve_entry_for_cwd(opts.cwd);
        match parse_argv_with_entry(argv, Some(&entry_res), |w| {
            resolve_local_direct_target(w, opts.cwd)
        }) {
            Ok(p) => p,
            Err(err) => {
                write_stderr_safe(&format!("{}\n", err.message));
                return err.exit_code;
            }
        }
    } else {
        match parse_argv(argv, |w| resolve_local_direct_target(w, opts.cwd)) {
            Ok(p) => p,
            Err(err) => {
                write_stderr_safe(&format!("{}\n", err.message));
                return err.exit_code;
            }
        }
    };

    if plan.local == "runtime-try"
        && plan.operands.is_empty()
        && !plan.options.contains_key("--call")
        && !plan.options.contains_key("--stop")
        && !plan.options.contains_key("--save-last")
        && !plan.options.contains_key("--product")
    {
        let (root, entry_res) = resolve_entry_for_cwd(opts.cwd);
        if entry_res.present {
            if !entry_res.valid {
                write_stderr_safe(&format!(
                    "{}\n",
                    entry_res
                        .error
                        .as_deref()
                        .unwrap_or("Invalid pdd.json \"entry\".")
                ));
                return 2;
            }
            if let Some(entry) = entry_res.entry {
                plan.operands.push(entry);
            }
        } else if !plan.options.contains_key("--cli")
            && !plan.options.contains_key("--shell")
            && !plan.options.contains_key("--live-local")
        {
            if let Some(ui_entry) = select_root_ui_prompt_in_dir(&root) {
                plan.operands
                    .push(entry_operand_for_cwd(&root, opts.cwd, &ui_entry));
            }
        }
    }

    if matches!(
        plan.local.as_str(),
        "migrate" | "file-owner" | "status" | "runtime-check"
    ) {
        use pdd_core::ownership::migrate::{
            has_owner_list, migrate_with_stories, Migration, MigrationError, MIGRATION_REQUIRED,
        };

        let root = find_local_project_root(opts.cwd).unwrap_or_else(|| opts.cwd.to_path_buf());
        if plan.local == "migrate" {
            use pdd_core::discovery::story_migrate;
            let result = (|| {
                let stories = story_migrate::prepare(&root)?;
                migrate_with_stories(&root, || stories.apply(&root))
            })();
            return match result {
                Ok((owners, changed)) => {
                    match owners {
                        Migration::NoList => {
                            let _ = write_stdout_epipe_safe("No pdd-bindings.json found.\n");
                        }
                        Migration::Migrated { unowned } => {
                            for path in unowned {
                                let _ = write_stdout_epipe_safe(&format!("Unowned: {path}\n"));
                            }
                        }
                    }
                    if changed > 0 {
                        let _ = write_stdout_epipe_safe(&format!(
                            "Named Story criteria in {changed} files.\n"
                        ));
                    }
                    0
                }
                Err(MigrationError::Invalid(message)) => {
                    write_stderr_safe(&format!("{message}\n"));
                    2
                }
                Err(MigrationError::Write(message)) => {
                    write_stderr_safe(&format!("{message}\n"));
                    1
                }
            };
        }
        if has_owner_list(&root) {
            write_stderr_safe(&format!("{MIGRATION_REQUIRED}\n"));
            return 2;
        }
    }

    let is_json = plan.options.get("--json").is_some_and(OptionValue::is_flag)
        || argv.iter().any(|a| a == "--json");
    let quiet_cleanup_notice = is_json
        || (plan.local == "runtime-try"
            && (plan
                .options
                .get("--quiet")
                .is_some_and(OptionValue::is_flag)
                || plan.options.get("-q").is_some_and(OptionValue::is_flag)))
        || (plan.local == "accounts"
            && (plan
                .options
                .get("--quiet")
                .is_some_and(OptionValue::is_flag)
                || plan
                    .options
                    .get("--print-codex-home")
                    .is_some_and(OptionValue::is_flag)
                || opts.env.get("PDD_PRINT_CODEX_HOME").map(String::as_str) == Some("1")));
    let allow_auto_switch_cleanup = !is_json
        && AUTO_SWITCH_CLEANUP_ROUTES.contains(&plan.local.as_str())
        && plan.command_id != "accounts.auto"
        && !(plan.local == "accounts"
            && plan
                .options
                .get("--verify")
                .is_some_and(OptionValue::is_flag))
        && !(plan.local == "setup"
            && plan
                .options
                .get("--update")
                .is_some_and(OptionValue::is_flag));
    if allow_auto_switch_cleanup {
        let ver = current_version(opts.package_root);
        let marker_path = pdd_infra::fs_safe::resolve_pdd_state_base(opts.env)
            .join(AUTO_SWITCH_CLEANUP_MARKER_FILE);
        let already_cleaned_for_version = fs::read_to_string(&marker_path)
            .map(|s| s.trim() == ver)
            .unwrap_or(false);
        if !already_cleaned_for_version {
            let avoid_workspace = (plan.local == "setup").then(|| {
                find_local_project_root(opts.cwd).unwrap_or_else(|| opts.cwd.to_path_buf())
            });
            let removed =
                pdd_accounts::cli::auto_switch::cleanup_installed_auto_switch_blocks_avoiding_dir(
                    opts.env,
                    avoid_workspace.as_deref(),
                );
            if !removed.is_empty() || marker_path.parent().is_some_and(|p| p.is_dir()) {
                let _ = pdd_infra::fs_safe::write_atomic_private(
                    &marker_path,
                    format!("{ver}\n").as_bytes(),
                    0o700,
                    0o600,
                );
            }
            if !quiet_cleanup_notice {
                if let Some(notice) =
                    pdd_accounts::cli::auto_switch::format_auto_switch_cleanup_notice(&removed)
                {
                    write_stderr_safe(&format!("{notice}\n"));
                }
            }
        }
    }

    let safe_home_for_handoff = lookup_env_ci(opts.env, "HOME")
        .or_else(|| lookup_env_ci(opts.env, "USERPROFILE"))
        .map(|h| !h.trim().is_empty() && Path::new(h.trim()).is_absolute())
        .unwrap_or(true);
    if safe_home_for_handoff && LEGACY_UPDATE_HANDOFF_ROUTES.contains(&plan.local.as_str()) {
        let home = lookup_env_ci(opts.env, "HOME")
            .or_else(|| lookup_env_ci(opts.env, "USERPROFILE"))
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .or_else(dirs::home_dir)
            .unwrap_or_default();
        if !home.as_os_str().is_empty() {
            let claude_dir = parse_abs_env_path(opts.env, "CLAUDE_CONFIG_DIR");
            let codex_home = parse_abs_env_path(opts.env, "CODEX_HOME");
            let state_root = lookup_env_ci(opts.env, "PDD_STATE_DIR")
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(PathBuf::from);
            let _ = complete_legacy_update_skill_handoff(&SyncSkillsOptions {
                package_root: opts.package_root,
                home: &home,
                claude_config_dir: claude_dir.as_deref(),
                codex_home: codex_home.as_deref(),
                state_root: state_root.as_deref(),
                env: opts.env,
                force: false,
            });
        }
    }

    if plan.local == "tool" {
        if plan.options.contains_key("--agent-sandbox") {
            return crate::live_local::cli_bridge::dispatch_sandboxed_agent_tool(
                &plan, opts.cwd, opts.env,
            );
        }
        use pdd_accounts::wrappers::{
            agy::run_pdd_agy_subcommand, claude::run_pdd_claude_subcommand,
            codex::run_pdd_codex_subcommand,
        };
        let mut stdout = std::io::stdout();
        let mut stderr = std::io::stderr();
        let run = match plan.command_id.as_str() {
            "agy" => run_pdd_agy_subcommand,
            "claude" => run_pdd_claude_subcommand,
            "codex" => run_pdd_codex_subcommand,
            _ => unreachable!("tool route without a wrapper"),
        };
        return run(&plan.operands, opts.cwd, opts.env, &mut stdout, &mut stderr);
    }

    if plan.local == "version" && opts.stderr_is_tty {
        for msg in path_diagnostic(
            opts.package_root,
            opts.current_bin,
            opts.cwd,
            opts.env,
            &plan.local,
        ) {
            write_stderr_safe(&format!("{msg}\n"));
        }
    }

    let pre_run = matches!(plan.local.as_str(), "runtime-try" | "runtime-check")
        .then(|| promotion::capture_pre_run(&plan, opts))
        .flatten();
    let code = match plan.local.as_str() {
        "help" => {
            let resolved_docs = resolve_help_doc_paths(opts).map(|(s, g)| {
                (
                    s.to_string_lossy().into_owned(),
                    g.to_string_lossy().into_owned(),
                )
            });
            let docs = resolved_docs
                .as_ref()
                .map(|(s, g)| (s.as_str(), g.as_str()));
            let text = if let Some(ref topic) = plan.topic {
                render_topic_with_docs(topic, docs)
            } else {
                render_help_with_docs_and_options(&plan.help_prefix, docs, plan.show_all)
            };
            let _ = write_stdout_epipe_safe(&format!("{text}\n"));
            0
        }
        "version" => dispatch_version(false, &plan, opts),
        "version-detailed" => dispatch_version(true, &plan, opts),
        "completion" => {
            let shell = plan.operands.first().map(String::as_str).unwrap_or("bash");
            match render_completion(shell) {
                Ok(script) => {
                    let _ = write_stdout_epipe_safe(&script);
                    0
                }
                Err(msg) => {
                    write_stderr_safe(&format!("{msg}\n"));
                    2
                }
            }
        }
        "status" => dispatch_status(&plan, opts),
        "file-owner" => dispatch_owner(&plan, opts),
        "lint" => dispatch_lint(&plan, opts),
        "draw" => dispatch_draw(&plan, opts),
        "vector-export" => dispatch_vector_export(&plan, opts),
        "prove" => dispatch_prove(&plan, opts),
        "live-local-connect" | "live-local-auto-approve" | "live-local-approvals" => {
            crate::live_local::cli_bridge::dispatch_live_local_access(&plan, opts.cwd, opts.env)
        }
        "runtime-check" => {
            if let Err(message) = validate_scenario_only(&plan, opts.cwd, false) {
                write_stderr_safe(&format!("{message}\n"));
                2
            } else if plan.options.get("--jit").is_some_and(OptionValue::is_flag) {
                dispatch_jit(&plan, opts)
            } else {
                refuse_offline_without_jit(&plan).unwrap_or_else(|| {
                    let mut plain = plan.clone();
                    plain.options.remove("--no-jit");
                    plain.options.remove("--interpreter-only");
                    dispatch_test(&plain, opts)
                })
            }
        }
        "jit" if promotion::handles(&plan, opts) => promotion::dispatch(&plan, opts),
        "jit" => dispatch_jit(&plan, opts),
        "runtime-try" => {
            let mut plain = plan.clone();
            plain.options.remove("--no-jit");
            plain.options.remove("--interpreter-only");
            dispatch_try(&plain, opts)
        }
        "runtime-jobs" => dispatch_jobs(opts),
        "mcp" => dispatch_mcp(opts),
        "setup" => dispatch_setup(&plan, opts),
        "uninstall" => dispatch_uninstall(&plan, opts),
        "request-access" => request_access::run(&plan.options, opts),
        "telemetry" => telemetry::dispatch_telemetry(&plan, opts),
        "init" => dispatch_init(opts),
        "doctor" => dispatch_doctor(&plan, opts),
        "update" => dispatch_update(&plan, opts),
        "install" => dispatch_install(&plan, opts),
        "accounts" => dispatch_accounts(&plan, opts),
        "metrics" => dispatch_metrics(&plan, opts),
        "autopilot" => dispatch_autopilot(&plan, opts),
        _ => {
            write_stderr_safe("Unsupported command in pdd. Run pdd --help.\n");
            2
        }
    };

    if code == 0 && matches!(plan.local.as_str(), "runtime-try" | "runtime-check") {
        promotion::background(&plan, opts, pre_run.as_ref());
    }
    let call_mode = plan.local == "runtime-try" && plan.options.contains_key("--call");
    let quiet_direct = plan.local == "runtime-try"
        && (call_mode
            || plan
                .options
                .get("--quiet")
                .is_some_and(OptionValue::is_flag)
            || plan.options.get("-q").is_some_and(OptionValue::is_flag));
    let quiet_accounts = plan.local == "accounts"
        && (plan
            .options
            .get("--quiet")
            .is_some_and(OptionValue::is_flag)
            || plan
                .options
                .get("--print-codex-home")
                .is_some_and(OptionValue::is_flag)
            || opts.env.get("PDD_PRINT_CODEX_HOME").map(String::as_str) == Some("1")
            || plan.command_id == "accounts.codex"
            || (plan.command_id == "accounts.interpreter" && code == 2));
    let json_flag = plan.options.get("--json").is_some_and(OptionValue::is_flag)
        || argv.iter().any(|a| a == "--json");

    let files_check = plan.local == "runtime-check"
        && plan
            .options
            .get("--files")
            .is_some_and(OptionValue::is_flag);

    let safe_home = opts
        .env
        .get("HOME")
        .map(|h| !h.trim().is_empty() && Path::new(h).is_absolute())
        .unwrap_or(true);
    if code == 0
        && safe_home
        && !SKIP_SKILL_SYNC_ROUTES.contains(&plan.local.as_str())
        && !quiet_direct
        && !files_check
        && !quiet_accounts
        && !json_flag
    {
        let home = opts
            .env
            .get("HOME")
            .filter(|s| !s.is_empty())
            .map(PathBuf::from)
            .or_else(dirs::home_dir)
            .unwrap_or_default();
        if !home.as_os_str().is_empty() {
            let mut sync_stderr = Vec::new();
            run_post_command_skill_sync(opts, &home, &mut sync_stderr);
            if !sync_stderr.is_empty() {
                write_stderr_safe(&String::from_utf8_lossy(&sync_stderr));
            }
        }
    }

    let eligible = code != 2
        && matches!(
            plan.local.as_str(),
            "runtime-check" | "runtime-try" | "runtime-jobs" | "jit" | "accounts"
        )
        && !quiet_direct
        && !quiet_accounts
        && !files_check
        && !is_json
        && !matches!(plan.command_id.as_str(), "jit.status" | "jit.invalidate")
        && plan.options.get("--target").and_then(OptionValue::as_str) != Some("code")
        && !argv.iter().any(|a| {
            matches!(
                a.as_str(),
                "--offline"
                    | "--read"
                    | "--help"
                    | "-h"
                    | "--version"
                    | "--non-interactive"
                    | "--quiet"
                    | "-q"
            )
        });
    if eligible {
        pdd_setup::install::auto_update::schedule(
            opts.env,
            opts.current_bin,
            [opts.stdin_is_tty, opts.stdout_is_tty, opts.stderr_is_tty],
        );
    }

    code
}

fn run_post_command_skill_sync<W: std::io::Write>(
    opts: &RunCliOptions<'_>,
    home: &Path,
    stderr: &mut W,
) {
    let claude_dir = parse_abs_env_path(opts.env, "CLAUDE_CONFIG_DIR");
    let codex_home = parse_abs_env_path(opts.env, "CODEX_HOME");
    let state_root = opts
        .env
        .get("PDD_STATE_DIR")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);
    let sync_opts = SyncSkillsOptions {
        package_root: opts.package_root,
        home,
        claude_config_dir: claude_dir.as_deref(),
        codex_home: codex_home.as_deref(),
        state_root: state_root.as_deref(),
        env: opts.env,
        force: false,
    };
    let outcome = sync_owned_user_skills_and_global_blocks(&sync_opts);
    if !opts.stderr_is_tty {
        return;
    }
    if !outcome.updated.is_empty() {
        let ver = current_version(opts.package_root);
        let names: Vec<String> = outcome
            .updated
            .iter()
            .map(|p| p.display().to_string())
            .collect();
        let _ = writeln!(
            stderr,
            "Updated PDD skills to {ver} ({}).",
            names.join(", ")
        );
    }
    if !outcome.updated_instructions.is_empty() {
        let home_str = home.to_string_lossy();
        let names: Vec<String> = outcome
            .updated_instructions
            .iter()
            .map(|p| {
                pdd_infra::path::display_path(
                    &p.to_string_lossy(),
                    (!home_str.is_empty()).then_some(home_str.as_ref()),
                )
            })
            .collect();
        let _ = writeln!(stderr, "Refreshed PDD instructions ({}).", names.join(", "));
    }
    for warning in &outcome.warnings {
        let _ = writeln!(stderr, "{warning}");
    }
}

#[cfg(test)]
mod post_command_skill_sync_tests {
    use super::*;
    use pdd_setup::skills::BUNDLED_VERSION;

    #[test]
    fn post_command_skill_sync_emits_skew_warning_only_when_stderr_is_tty() {
        let tmp = tempfile::tempdir().unwrap();
        let home = tmp.path().join("home");
        let state = tmp.path().join("state");
        let claude_pdd = home.join(".claude/skills/pdd");
        fs::create_dir_all(&claude_pdd).unwrap();
        fs::create_dir_all(&state).unwrap();
        fs::write(
            claude_pdd.join("SKILL.md"),
            "---\nname: pdd\nmetadata:\n  pdd-skills: 9.9.9\n---\nnewer skill\n",
        )
        .unwrap();
        // Seed equal-version sync stamp so the cached fast-path is also exercised.
        fs::write(
            state.join("skills-sync.json"),
            format!("{{\"version\":\"{BUNDLED_VERSION}\",\"skills\":[\"pdd\",\"autopilot\"]}}\n"),
        )
        .unwrap();

        let mut env = BTreeMap::new();
        env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
        env.insert(
            "PDD_STATE_DIR".to_string(),
            state.to_string_lossy().into_owned(),
        );

        let tty_opts = RunCliOptions {
            cwd: tmp.path(),
            env: &env,
            package_root: None,
            current_bin: None,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stderr_is_tty: true,
        };
        let mut tty_err = Vec::new();
        run_post_command_skill_sync(&tty_opts, &home, &mut tty_err);
        let tty_str = String::from_utf8_lossy(&tty_err);
        assert!(
            tty_str.contains("Warning: pdd CLI ")
                && tty_str.contains(BUNDLED_VERSION)
                && tty_str.contains("9.9.9")
                && tty_str.contains("pdd update"),
            "expected CLI-older skew warning on TTY stderr: {tty_str}"
        );

        let non_tty_opts = RunCliOptions {
            stderr_is_tty: false,
            ..tty_opts
        };
        let mut non_tty_err = Vec::new();
        run_post_command_skill_sync(&non_tty_opts, &home, &mut non_tty_err);
        assert!(
            non_tty_err.is_empty(),
            "non-TTY stderr must stay quiet: {}",
            String::from_utf8_lossy(&non_tty_err)
        );
    }
}
