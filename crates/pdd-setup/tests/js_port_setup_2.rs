//! Rust ports of the setup-area JS tests (volta-update-3628, session-skills, agent-mcp-setup,
//! agent-config, project-setup, doctor, path-diagnostic, release-notice, cli-ux-polish,
//! cli-update). Every test uses temp folders, fake tool commands and no network.
//! Part 2 of the tests ported from JS; shared helpers are repeated in each part.
#![allow(dead_code, unused_imports)]

use pdd_infra::subprocess::{run_direct_command, ExecResult};
use pdd_infra::toml_util::parse_toml_to_json;
use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions};
use pdd_setup::install::kind::{
    classify_install_kind, detect_global_install_prefix, format_npm_install_command,
    has_legacy_unscoped_pdd, is_legacy_unscoped_pdd_dir, npm_command_for_install,
    resolve_installed_bin_entry, scrub_volta_env, InstallClassification,
};
use pdd_setup::install::path_diag::{
    diagnose_host_installs, format_dual_install_warnings, shorten_home_path, DiagnoseHostOptions,
    ProbeSpawnFn,
};
use pdd_setup::install::update::{
    run_cli_update, CliUpdateOptions, CliUpdateResult, GithubFetchFn,
};
use pdd_setup::mcp::{load_agent_definitions, setup_agent_mcp, SetupMcpOptions};
use pdd_setup::project::detect_project_stack;
use pdd_setup::release::{
    check_release_notice, parse_release_version, pick_latest_release, ReleaseNoticeOptions,
};
use pdd_setup::skills::{
    find_skills, setup_skills, sync_owned_user_skills, SetupSkillsOptions, SyncSkillsOptions,
    BUNDLED_VERSION,
};
use serde_json::{json, Value};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::io::{BufRead, Cursor, Read};
use std::os::unix::fs::{symlink, MetadataExt};
use std::path::{Path, PathBuf};
use std::time::Instant;

type Calls = RefCell<Vec<(String, Vec<String>, BTreeMap<String, String>)>>;
/// Files to write, then the expected language and test command.
type StackCase<'a> = (&'a [(&'a str, &'a str)], Option<&'a str>, Option<&'a str>);

fn s(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

fn temp_root() -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(dir.path()).unwrap();
    (dir, root)
}

fn env_of(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect()
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

#[path = "../../test-support/executable.rs"]
mod test_executable;

fn make_exec(path: &Path, body: &str) {
    test_executable::write_executable(path, body, 0o755);
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap()
}

fn read_json(path: &Path) -> Value {
    serde_json::from_str(&read(path)).unwrap()
}

fn sh(script: &str, cwd: &Path) -> ExecResult {
    run_direct_command(
        "/bin/sh",
        &["-c".to_string(), script.to_string()],
        cwd,
        &BTreeMap::new(),
        10_000,
    )
}

/// The npm platform package that `pdd update` requires after an install (nested layout).
fn write_platform_package(pkg_root: &Path) {
    let platform = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => "linux-x64",
        ("linux", "aarch64") => "linux-arm64",
        ("macos", "x86_64") => "darwin-x64",
        ("macos", "aarch64") => "darwin-arm64",
        _ => return,
    };
    let native = pkg_root
        .join("node_modules/@promptdriven")
        .join(format!("pdd-{platform}"));
    write(&native.join("package.json"), "{}");
    make_exec(&native.join("bin/pdd"), "#!/bin/sh\nexit 0\n");
}

fn write_pkg_json(pkg_root: &Path, name: &str, version: &str, bin: &str) {
    write(
        &pkg_root.join("package.json"),
        &json!({"name": name, "version": version, "bin": {"pdd": bin}}).to_string(),
    );
}

/// `<root>/.volta/tools/image/packages/<name>[/lib/node_modules/<name>]` with `bin/pdd.mjs`.
fn volta_package(root: &Path, name: &str, version: &str, flat: bool) -> PathBuf {
    let volta_home = root.join(".volta");
    make_exec(&volta_home.join("bin/npm"), "#!/bin/sh\nexit 0\n");
    let rel = if flat {
        format!("tools/image/packages/{name}")
    } else {
        format!("tools/image/packages/{name}/lib/node_modules/{name}")
    };
    let pkg = volta_home.join(rel);
    make_exec(&pkg.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
    write_pkg_json(&pkg, name, version, "bin/pdd.mjs");
    pkg
}

fn update_opts<'a>(
    env: &'a BTreeMap<String, String>,
    package_root: &'a Path,
    root: &'a Path,
    state: &'a Path,
    fetch: GithubFetchFn<'a>,
    spawn: ProbeSpawnFn<'a>,
    skip_delegated_setup: bool,
) -> CliUpdateOptions<'a> {
    CliUpdateOptions {
        env,
        package_root,
        current_bin: None,
        home: Some(root),
        cwd: root,
        state_home: Some(state),
        uid_override: None,
        fetch_override: Some(fetch),
        spawn_override: Some(spawn),
        skip_host_warnings: true,
        skip_delegated_setup,
    }
}

fn run_update(opts: &CliUpdateOptions<'_>) -> (CliUpdateResult, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let res = run_cli_update(opts, &mut out, &mut err);
    (
        res,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

const VOLTA_DIRTY_KEYS: [&str; 4] = [
    "_VOLTA_TOOL_RECURSION",
    "VOLTA_UNSAFE_GLOBAL",
    "npm_config_prefix",
    "NPM_CONFIG_PREFIX",
];

fn skills_opts<'a>(
    cwd: &'a Path,
    home: &'a Path,
    claude: Option<&'a Path>,
    codex: Option<&'a Path>,
    env: &'a BTreeMap<String, String>,
) -> SetupSkillsOptions<'a> {
    SetupSkillsOptions {
        package_root: None,
        cwd,
        home,
        claude_config_dir: claude,
        codex_home: codex,
        skills_dir: None,
        env,
    }
}

fn marker(dir: &Path) -> Value {
    read_json(&dir.join(".pdd-skill.json"))
}

fn set_marker(dir: &Path, version: &str, digest: Option<&str>) {
    let mut m = marker(dir);
    m["version"] = json!(version);
    if let Some(d) = digest {
        m["digest"] = json!(d);
    }
    write(&dir.join(".pdd-skill.json"), &m.to_string());
}

fn counts(results: &[pdd_setup::skills::AgentSkillSetupResult]) -> Vec<(String, usize, usize)> {
    results
        .iter()
        .map(|r| (r.agent.clone(), r.installed.len(), r.updated.len()))
        .collect()
}

fn retired(parent: &Path, name: &str, marker_text: Option<&str>) -> PathBuf {
    let dir = parent.join(name);
    write(
        &dir.join("SKILL.md"),
        &format!("---\nname: {name}\n---\nClaim the issue.\n"),
    );
    write(&dir.join("steps/handoff.md"), "Merge it.\n");
    if let Some(m) = marker_text {
        write(&dir.join(".pdd-skill.json"), m);
    }
    dir
}

/// Answers for a `[y/N/d]` prompt; `hook(n)` runs before the n-th answer is read.
struct Answers<'a> {
    lines: VecDeque<String>,
    buf: Vec<u8>,
    pos: usize,
    reads: usize,
    hook: Box<dyn FnMut(usize) + 'a>,
}

impl<'a> Answers<'a> {
    fn new(lines: &[&str], hook: impl FnMut(usize) + 'a) -> Self {
        Self {
            lines: lines.iter().map(|l| format!("{l}\n")).collect(),
            buf: Vec::new(),
            pos: 0,
            reads: 0,
            hook: Box::new(hook),
        }
    }
}

impl Read for Answers<'_> {
    fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
        let n = {
            let avail = self.fill_buf()?;
            let n = avail.len().min(out.len());
            out[..n].copy_from_slice(&avail[..n]);
            n
        };
        self.consume(n);
        Ok(n)
    }
}

impl BufRead for Answers<'_> {
    fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
        if self.pos >= self.buf.len() {
            self.buf.clear();
            self.pos = 0;
            if let Some(line) = self.lines.pop_front() {
                (self.hook)(self.reads);
                self.reads += 1;
                self.buf = line.into_bytes();
            }
        }
        Ok(&self.buf[self.pos..])
    }
    fn consume(&mut self, n: usize) {
        self.pos += n;
    }
}

const PDD_CMD: &str = "/opt/my pdd/bin/pdd";

struct McpHome {
    _tmp: tempfile::TempDir,
    home: PathBuf,
    env: BTreeMap<String, String>,
    files: [PathBuf; 3],
}

/// HOME with custom CODEX_HOME and CLAUDE_CONFIG_DIR, and Antigravity installed.
fn mcp_home() -> McpHome {
    let (tmp, home) = temp_root();
    let codex = home.join("custom-codex");
    let claude = home.join("custom-claude");
    for dir in [
        &codex,
        &claude,
        &home.join(".gemini/antigravity-cli"),
        &home.join(".gemini/config"),
    ] {
        fs::create_dir_all(dir).unwrap();
    }
    let env = env_of(&[
        ("HOME", &s(&home)),
        ("PATH", ""),
        ("CODEX_HOME", &s(&codex)),
        ("CLAUDE_CONFIG_DIR", &s(&claude)),
    ]);
    let files = [
        codex.join("config.toml"),
        claude.join(".claude.json"),
        home.join(".gemini/config/mcp_config.json"),
    ];
    McpHome {
        _tmp: tmp,
        home,
        env,
        files,
    }
}

fn run_mcp(
    env: &BTreeMap<String, String>,
    stdin: impl BufRead,
    interactive: bool,
    yes: bool,
    update_only: bool,
) -> (i32, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let code = setup_agent_mcp(
        &SetupMcpOptions {
            env,
            pdd_command: PDD_CMD.to_string(),
            pdd_args: vec!["mcp".to_string()],
            interactive,
            yes,
            update_only,
        },
        stdin,
        &mut out,
        &mut err,
    );
    (
        code,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

fn toml_of(path: &Path) -> Value {
    parse_toml_to_json(&read(path)).unwrap()
}

// test/agent-mcp-setup.test.mjs: preview, [y/N/d] details, consent, preserved settings, repeat run.
#[test]
fn mcp_setup_previews_compactly_and_writes_only_after_consent() {
    let f = mcp_home();
    write(
        &f.files[0],
        "# Keep this comment\nmodel = \"custom\"\n[mcp_servers.other]\ncommand = \"other\"\n",
    );
    write(
        &f.files[1],
        r#"{"theme":"dark","mcpServers":{"other":{"command":"other"}}}"#,
    );
    write(
        &f.files[2],
        r#"{"mcpServers":{"other":{"command":"other"}}}"#,
    );
    let untouched_at_prompt = Cell::new(true);
    let answers = Answers::new(&["d", "y"], |_| {
        untouched_at_prompt.set(
            untouched_at_prompt.get() && toml_of(&f.files[0])["mcp_servers"].get("pdd").is_none(),
        );
    });
    let (code, out, err) = run_mcp(&f.env, answers, true, false, false);
    assert_eq!(code, 0, "{err}");
    assert!(untouched_at_prompt.get());
    let (summary, rest) = out.split_once("[y/N/d] ").expect("compact prompt");
    assert!(summary.contains("MCP tools to register (pdd mcp):"));
    assert!(summary.contains("Register PDD MCP tools in these 3 configs?"));
    for shown in [
        "• Codex",
        "~/custom-codex/config.toml",
        "~/custom-claude/.claude.json",
        "~/.gemini/config/mcp_config.json",
    ] {
        assert!(summary.contains(shown), "{shown}: {summary}");
    }
    assert!(
        !summary.contains("default_tools_approval_mode") && !summary.contains("/mcpServers/pdd")
    );
    let (details, _) = rest.split_once("[y/N] ").expect("second prompt without d");
    assert!(
        details.contains("default_tools_approval_mode = \"approve\"")
            && details.contains("/mcpServers/pdd")
    );

    let toml_text = read(&f.files[0]);
    assert!(toml_text.starts_with("# Keep this comment\nmodel = \"custom\""));
    let codex = toml_of(&f.files[0]);
    assert_eq!(codex["model"], "custom");
    assert_eq!(codex["mcp_servers"]["other"]["command"], "other");
    assert_eq!(
        codex["mcp_servers"]["pdd"],
        json!({"command": PDD_CMD, "args": ["mcp"], "default_tools_approval_mode": "approve", "tool_timeout_sec": 600})
    );
    let claude = read_json(&f.files[1]);
    assert_eq!(claude["theme"], "dark");
    assert_eq!(claude["mcpServers"]["other"]["command"], "other");
    assert_eq!(
        claude["mcpServers"]["pdd"],
        json!({"type": "stdio", "command": PDD_CMD, "args": ["mcp"]})
    );
    let agy = read_json(&f.files[2]);
    assert_eq!(agy["mcpServers"]["other"]["command"], "other");
    assert_eq!(
        agy["mcpServers"]["pdd"],
        json!({"command": PDD_CMD, "args": ["mcp"]})
    );

    // A second run asks nothing and changes nothing.
    let before: Vec<String> = f.files.iter().map(|p| read(p)).collect();
    let (code, out, _) = run_mcp(
        &f.env,
        Answers::new(&[], |_| panic!("asked again")),
        true,
        false,
        false,
    );
    assert_eq!(code, 0);
    assert!(out.contains("already registered"), "{out}");
    assert_eq!(f.files.iter().map(|p| read(p)).collect::<Vec<_>>(), before);
}

// test/agent-mcp-setup.test.mjs: decline on anything but y; --yes; no false Antigravity detection.
#[test]
fn mcp_setup_declines_without_an_explicit_y_and_detects_agents_conservatively() {
    let f = mcp_home();
    let none_written = || f.files.iter().all(|p| !p.exists());
    for answers in [&[""][..], &["n"], &["yes"], &[]] {
        let (code, out, _) = run_mcp(&f.env, Answers::new(answers, |_| {}), true, false, false);
        assert_eq!(code, 0);
        assert!(out.contains("No config change"), "{answers:?}: {out}");
        assert!(none_written(), "{answers:?}");
    }
    // Repeated d never loops forever and never writes.
    let (code, _, _) = run_mcp(&f.env, Answers::new(&["d"; 40], |_| {}), true, false, false);
    assert_eq!(code, 0);
    assert!(none_written());
    // Not interactive and no --yes: the summary only.
    let (code, out, _) = run_mcp(&f.env, Cursor::new(b"y\n".to_vec()), false, false, false);
    assert_eq!(code, 0);
    assert!(
        out.contains("MCP tools to register") && !out.contains("[y/N"),
        "{out}"
    );
    assert!(none_written());

    // --yes writes directly for Codex, Claude Code, and Antigravity; ~/.gemini/settings.json is never created.
    let (code, out, err) = run_mcp(&f.env, Cursor::new(Vec::new()), false, true, false);
    assert_eq!(code, 0, "{err}");
    assert!(
        out.contains("Registered PDD MCP tools for Codex in ~/custom-codex/config.toml."),
        "{out}"
    );
    assert!(!out.contains("Append exactly:") && !out.contains("[y/N"));
    let exists: Vec<bool> = f.files.iter().map(|p| p.exists()).collect();
    assert_eq!(exists, [true, true, true]);
    assert!(!f.home.join(".gemini/settings.json").exists());

    // A bare ~/.gemini/config/skills is not Antigravity.
    let (_tmp, clean) = temp_root();
    fs::create_dir_all(clean.join(".gemini/config/skills")).unwrap();
    let env = env_of(&[("HOME", &s(&clean)), ("PATH", "")]);
    assert_eq!(
        run_mcp(&env, Cursor::new(Vec::new()), false, true, false).0,
        0
    );
    assert!(!clean.join(".gemini/config/mcp_config.json").exists());
}

// test/agent-mcp-setup.test.mjs and test/setup-defaults.test.mjs: broken configs stay per agent.
#[test]
fn mcp_setup_isolates_malformed_conflicting_and_symlinked_configs() {
    let f = mcp_home();
    write(&f.files[0], "[broken");
    let (code, _, err) = run_mcp(&f.env, Answers::new(&["y"], |_| {}), true, false, false);
    assert_eq!(code, 1);
    assert!(err.contains("malformed TOML"), "{err}");
    assert_eq!(read(&f.files[0]), "[broken");
    assert!(f.files[1].exists() && f.files[2].exists());

    let conflict = "[mcp_servers.pdd]\ncommand = \"different\"\n";
    write(&f.files[0], conflict);
    let (code, _, err) = run_mcp(&f.env, Answers::new(&["y"], |_| {}), true, false, false);
    assert_eq!(code, 1, "{err}");
    assert_eq!(read(&f.files[0]), conflict);

    // Stale PDD entries are updated in place and keep their custom keys.
    write(&f.files[0], "# keep\n[mcp_servers.pdd]\ncommand = \"/old/node\"\nargs = [\"/old/pdd/bin/pdd.mjs\", \"mcp\"]\nenv = { PDD_CUSTOM = \"keep\" }\n[mcp_servers.other]\ncommand = \"other\"\n");
    write(
        &f.files[1],
        &json!({"mcpServers": {"pdd": {"type": "stdio", "command": "/old/node", "args": ["/old/pdd/bin/pdd.mjs", "mcp"], "env": {"PDD_CUSTOM": "keep"}}}}).to_string(),
    );
    let (code, _, err) = run_mcp(&f.env, Cursor::new(Vec::new()), false, true, false);
    assert_eq!(code, 0, "{err}");
    let codex = toml_of(&f.files[0]);
    assert_eq!(codex["mcp_servers"]["pdd"]["args"], json!(["mcp"]));
    assert_eq!(codex["mcp_servers"]["pdd"]["env"]["PDD_CUSTOM"], "keep");
    assert_eq!(codex["mcp_servers"]["other"]["command"], "other");
    let claude = read_json(&f.files[1]);
    assert_eq!(claude["mcpServers"]["pdd"]["command"], PDD_CMD);
    assert_eq!(
        claude["mcpServers"]["pdd"]["env"],
        json!({"PDD_CUSTOM": "keep"})
    );

    // A symlinked config warns, keeps its target, and exits 0; other agents still register.
    let g = mcp_home();
    let target = g.home.join("target");
    write(&target, "{}");
    symlink(&target, &g.files[1]).unwrap();
    let (code, _, err) = run_mcp(&g.env, Answers::new(&["y"], |_| {}), true, false, false);
    assert_eq!(code, 0, "{err}");
    assert!(err.contains("warning:") && err.contains("symlink"), "{err}");
    assert_eq!(read(&target), "{}");
    assert!(g.files[0].exists());
}

// test/agent-mcp-setup.test.mjs and test/cli-ux-polish.test.mjs: edits after the preview.
#[test]
fn mcp_setup_refuses_to_write_when_a_config_changed_after_the_preview() {
    for answers in [&["y"][..], &["d", "y"]] {
        let f = mcp_home();
        let last = answers.len() - 1;
        let edited = Answers::new(answers, |n| {
            if n == last {
                write(&f.files[1], r#"{"concurrent":true}"#);
            }
        });
        let (code, _, err) = run_mcp(&f.env, edited, true, false, false);
        assert_eq!(code, 1, "{answers:?}");
        assert!(err.contains("changed after the preview"), "{err}");
        assert!(!f.files[0].exists());
        assert_eq!(read_json(&f.files[1]), json!({"concurrent": true}));
    }

    // A config that turns into a symlink after the preview is never written through.
    let f = mcp_home();
    write(&f.files[0], "");
    let other = f.home.join("other.toml");
    write(&other, "");
    let swapped = Answers::new(&["y"], |_| {
        fs::remove_file(&f.files[0]).unwrap();
        symlink(&other, &f.files[0]).unwrap();
    });
    let (code, _, err) = run_mcp(&f.env, swapped, true, false, false);
    assert_eq!(code, 0, "{err}");
    assert!(err.contains("warning:") && err.contains("symlink"), "{err}");
    assert_eq!(read(&other), "");
}

// test/agent-mcp-setup.test.mjs #3645: `setup --update` refreshes only registered stale entries.
#[test]
fn mcp_update_only_refreshes_registered_entries_silently() {
    let f = mcp_home();
    let env = f.env.clone();
    write(&f.files[0], "[mcp_servers.pdd]\ncommand = \"/old/node\"\nargs = [\"/old/pdd/bin/pdd.mjs\", \"mcp\"]\nenv = { KEEP = \"codex\" }\n");
    write(
        &f.files[1],
        &json!({"theme": "dark", "mcpServers": {"pdd": {"type": "stdio", "command": "/old/node", "args": ["/old/pdd/bin/pdd.mjs", "mcp"], "env": {"KEEP": "claude"}}}}).to_string(),
    );
    write(&f.files[2], "");
    let never = || Answers::new(&[], |_| panic!("update only never asks"));
    let (code, out, err) = run_mcp(&env, never(), true, false, true);
    assert_eq!((code, err.as_str()), (0, ""));
    assert_eq!(
        toml_of(&f.files[0])["mcp_servers"]["pdd"]["env"]["KEEP"],
        "codex"
    );
    let claude = read_json(&f.files[1]);
    assert_eq!(claude["mcpServers"]["pdd"]["args"], json!(["mcp"]));
    assert_eq!(claude["theme"], "dark");
    assert_eq!(read(&f.files[2]), "");
    assert!(!f.home.join(".gemini/settings.json").exists());
    assert!(
        !out.contains("Register PDD") && !out.contains("No config change"),
        "{out}"
    );
    assert!(
        out.contains("Updated PDD MCP tools for Codex in ~/custom-codex/config.toml."),
        "{out}"
    );
    assert!(out.contains("Updated PDD MCP tools for Claude Code in ~/custom-claude/.claude.json."));
    assert_eq!(
        run_mcp(&env, never(), true, false, true),
        (0, String::new(), String::new())
    );

    // Detected active agents whose config files do not yet exist are never created by update_only.
    let missing = mcp_home();
    assert_eq!(
        run_mcp(&missing.env, never(), true, false, true),
        (0, String::new(), String::new())
    );
    assert!(missing.files.iter().all(|p| !p.exists()));

    // Unregistered malformed JSONC, symlinked, non-object and not-a-folder configs are skipped silently.
    let jsonc = mcp_home();
    write(&jsonc.files[2], "{ /* jsonc */ \"theme\": \"dark\", }\n");
    assert_eq!(
        run_mcp(&jsonc.env, never(), false, false, true),
        (0, String::new(), String::new())
    );
    let bad = mcp_home();
    let ext = bad.home.join("dotfiles-claude.json");
    write(&ext, "{\"theme\":\"light\"}\n");
    symlink(&ext, &bad.files[1]).unwrap();
    fs::remove_dir_all(bad.home.join(".gemini/config")).unwrap();
    write(&bad.home.join(".gemini/config"), "not-a-dir\n");
    write(&bad.files[0], "[]\n= broken");
    assert_eq!(
        run_mcp(&bad.env, never(), false, false, true),
        (0, String::new(), String::new())
    );
    let shape = mcp_home();
    write(&shape.files[1], "[]\n");
    write(&shape.files[2], "{\"mcpServers\":null}\n");
    assert_eq!(
        run_mcp(&shape.env, never(), false, false, true),
        (0, String::new(), String::new())
    );
}

// test/agent-config.test.mjs: ~/.config/pdd/agents.json.
#[test]
fn agent_definitions_come_from_the_user_file_and_errors_never_show_values() {
    let (_tmp, home) = temp_root();
    let env = env_of(&[("HOME", &s(&home))]);
    let user = home.join(".config/pdd/agents.json");
    let ids = |list: &[pdd_setup::mcp::AgentDefinition]| -> Vec<String> {
        list.iter().map(|a| a.id.clone()).collect()
    };
    let defaults = ["codex", "claude", "agy"];

    let list = load_agent_definitions(&env).unwrap();
    assert_eq!(ids(&list), defaults);
    assert_eq!(list[1].name, "Claude");
    assert!(list.iter().all(|a| a.command == a.kind && a.env.is_empty()));
    assert_eq!(
        ids(&load_agent_definitions(&BTreeMap::new()).unwrap()),
        defaults
    );

    // The user list comes first, expands paths and keeps literal values.
    write(
        &user,
        &json!({"agents": [{"name": "Work", "kind": "claude", "command": "./bin/launcher", "env": {"CODEX_HOME": "~/.pdd/work5", "LABEL": "literal $HOME"}}]}).to_string(),
    );
    let list = load_agent_definitions(&env).unwrap();
    let names: Vec<&str> = list.iter().map(|a| a.name.as_str()).collect();
    assert_eq!(names, ["Work", "Codex", "Claude", "Antigravity"]);
    assert!(Path::new(&list[0].command)
        .components()
        .eq(home.join(".config/pdd/bin/launcher").components()));
    assert_eq!(
        list[0].env,
        env_of(&[
            ("CODEX_HOME", &s(&home.join(".pdd/work5"))),
            ("LABEL", "literal $HOME")
        ])
    );
    assert!(regex::Regex::new("^custom-[0-9a-f]{24}$")
        .unwrap()
        .is_match(&list[0].id));

    // IDs follow the name, not the order or the command.
    let custom = |name: &str, cmd: &str| json!({"name": name, "kind": "codex", "command": cmd});
    write(
        &user,
        &json!({"agents": [custom("A", "codex"), custom("B", "codex")], "include_defaults": false})
            .to_string(),
    );
    let first = load_agent_definitions(&env).unwrap();
    write(&user, &json!({"agents": [custom("B", "codex"), custom("A", "~/bin/other")], "include_defaults": false}).to_string());
    let second = load_agent_definitions(&env).unwrap();
    assert_eq!(first[0].id, second[1].id);
    assert_eq!(second[1].command, s(&home.join("bin/other")));
    write(
        &user,
        &json!({"agents": [], "include_defaults": false}).to_string(),
    );
    assert!(load_agent_definitions(&env).unwrap().is_empty());

    // Invalid files never fall back to the defaults, and errors never echo values.
    let invalid = [
        json!("bad secret-value"),
        json!({"agents": [{"name": "Work", "kind": "secret-value", "command": "codex"}]}),
        json!({"agents": [{"name": "Work", "kind": "codex", "env": {"TOKEN": "secret-value"}}]}),
        json!({"agents": [{"name": "Work", "kind": "codex", "command": "codex", "env": {"TOKEN": 42}}]}),
        json!(null),
        json!({"agents": [custom("Work", "codex"), custom("Work", "codex")]}),
        json!({"agents": [custom("Codex", "codex")]}),
        json!({"agents": [custom("codex", "codex")]}),
        json!({"agents": [custom("Work", "")]}),
        json!({"agents": [custom("Work", "codex\n")]}),
        json!({"agents": [custom("x\u{1}", "codex")]}),
        json!({"agents": [{"name": "Work", "kind": "codex", "command": "codex", "env": {"BAD-NAME": "x"}}]}),
        json!({"agents": [{"name": "Work", "kind": "codex", "command": "codex", "env": {"X": "x".repeat(8193)}}]}),
        json!({"agents": (0..25).map(|i| custom(&i.to_string(), "codex")).collect::<Vec<_>>()}),
        json!({"agents": [], "include_defaults": "false"}),
        json!({"agents": [], "unknown": true}),
    ];
    for value in invalid {
        let text = match &value {
            Value::String(raw) => raw.clone(),
            other => other.to_string(),
        };
        write(&user, &text);
        let err = load_agent_definitions(&env).expect_err(&text);
        assert!(!err.contains("secret-value"), "{err}");
    }

    // Size and symlink limits.
    write(&user, &" ".repeat(65537));
    assert!(load_agent_definitions(&env).unwrap_err().contains("65536"));
    fs::remove_file(&user).unwrap();
    write(&home.join("real.json"), r#"{"agents":[]}"#);
    symlink(home.join("real.json"), &user).unwrap();
    assert!(load_agent_definitions(&env)
        .unwrap_err()
        .contains("symlink"));
}

// test/project-setup.test.mjs: stack detection.
#[test]
fn project_stack_detection_names_language_and_test_command() {
    let cases: [StackCase; 6] = [
        (
            &[("package.json", r#"{"scripts":{"test":"vitest run"}}"#)],
            Some("javascript"),
            Some("npm test"),
        ),
        (
            &[
                ("package.json", r#"{"scripts":{"test":"vitest run"}}"#),
                ("tsconfig.json", "{}"),
                ("pnpm-lock.yaml", ""),
            ],
            Some("typescript"),
            Some("pnpm test"),
        ),
        (
            &[("pyproject.toml", "[project]\nname = \"demo\"\n")],
            Some("python"),
            Some("pytest"),
        ),
        (
            &[("go.mod", "module example.com/demo\n")],
            Some("go"),
            Some("go test ./..."),
        ),
        (
            &[("Cargo.toml", "[package]\nname = \"demo\"\n")],
            Some("rust"),
            Some("cargo test"),
        ),
        (&[], None, None),
    ];
    for (files, language, test_command) in cases {
        let (_tmp, repo) = temp_root();
        for (name, text) in files {
            write(&repo.join(name), text);
        }
        let stack = detect_project_stack(&repo);
        assert_eq!(stack.language.as_deref(), language, "{files:?}");
        assert_eq!(stack.test_command.as_deref(), test_command, "{files:?}");
    }
}

struct HostFixture {
    _tmp: tempfile::TempDir,
    root: PathBuf,
    home: PathBuf,
    pkg: PathBuf,
    current: PathBuf,
}

/// The running pdd: a user npm prefix whose bin/pdd links to the package entry.
fn host_fixture() -> HostFixture {
    let (tmp, root) = temp_root();
    let home = root.join("home");
    fs::create_dir_all(&home).unwrap();
    let pkg = root.join("npm-global/lib/node_modules/@promptdriven/pdd");
    make_exec(&pkg.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
    write_pkg_json(&pkg, "@promptdriven/pdd", "0.1.57", "bin/pdd.mjs");
    let current = root.join("npm-global/bin/pdd");
    fs::create_dir_all(current.parent().unwrap()).unwrap();
    symlink(pkg.join("bin/pdd.mjs"), &current).unwrap();
    HostFixture {
        _tmp: tmp,
        root,
        home,
        pkg,
        current,
    }
}

fn diag_opts<'a>(
    f: &'a HostFixture,
    env: &'a BTreeMap<String, String>,
    shells: Option<&'a [String]>,
    spawn: Option<ProbeSpawnFn<'a>>,
    timeout: u64,
) -> DiagnoseHostOptions<'a> {
    DiagnoseHostOptions {
        package_root: Some(&f.pkg),
        current_bin: Some(&f.current),
        cwd: &f.root,
        env,
        home: Some(&f.home),
        check_login_shells: shells.is_some(),
        probe_timeout_ms: Some(timeout),
        max_version_dirs: None,
        max_probes: None,
        system_roots: Some(&[]),
        login_shells: Some(shells.unwrap_or(&[])),
        uid_override: Some(None),
        spawn_override: spawn,
    }
}

// test/doctor.test.mjs Test B: a login shell that finds another pdd.
#[test]
fn login_shell_that_resolves_another_pdd_is_a_shell_split() {
    let f = host_fixture();
    let env = env_of(&[
        ("HOME", &s(&f.home)),
        ("PATH", &s(f.current.parent().unwrap())),
    ]);
    let current = s(&f.current);
    let spawn = |cmd: &str, args: &[String], cwd: &Path, _: &BTreeMap<String, String>, _: u64| {
        let reply = match (cmd, args[0].as_str()) {
            ("/bin/zsh", "-lc") => "printf '\\n__PDD_WHICH__=/opt/homebrew/bin/pdd\\n'".to_string(),
            ("/bin/bash", "-lc") => format!("printf '\\n__PDD_WHICH__=%s\\n' '{current}'"),
            ("/opt/homebrew/bin/pdd", "--version") => "echo 0.1.42".to_string(),
            _ => "exit 1".to_string(),
        };
        sh(&reply, cwd)
    };
    let shells = ["/bin/zsh".to_string(), "/bin/bash".to_string()];
    let diagnosis =
        diagnose_host_installs(&diag_opts(&f, &env, Some(&shells), Some(&spawn), 1_000));
    assert!(diagnosis.has_conflict);
    let statuses: Vec<&str> = diagnosis
        .login_shells
        .iter()
        .map(|l| l.status.as_str())
        .collect();
    assert_eq!(statuses, ["mismatch", "match"]);
    assert_eq!(diagnosis.shell_splits.len(), 1);
    let split = &diagnosis.shell_splits[0];
    assert_eq!(split.name, "zsh");
    assert_eq!(
        split.resolved_path.as_deref(),
        Some("/opt/homebrew/bin/pdd")
    );
    assert_eq!(split.version.as_deref(), Some("0.1.42"));
    assert_eq!(split.kind.as_deref(), Some("homebrew"));
    assert_eq!(split.remediation.as_deref(), Some("brew uninstall pdd"));
    let lines = format_dual_install_warnings(&diagnosis, Some(&s(&f.home))).join("\n");
    assert!(
        lines.contains("zsh -lc resolves /opt/homebrew/bin/pdd (0.1.42)")
            && lines.contains("0.1.57"),
        "{lines}"
    );
    assert!(lines.contains("fix: brew uninstall pdd"));
}

// test/doctor.test.mjs Test C and test/path-diagnostic.test.mjs PATH11/PATH12: duplicates and aliases.
#[test]
fn host_diagnosis_finds_volta_nvm_and_conda_duplicates_but_not_aliases() {
    let f = host_fixture();
    let home = &f.home;
    let volta_pkg = home
        .join(".volta/tools/image/packages/@promptdriven/pdd/lib/node_modules/@promptdriven/pdd");
    make_exec(&volta_pkg.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
    write_pkg_json(&volta_pkg, "@promptdriven/pdd", "0.1.41", "bin/pdd.mjs");
    make_exec(&home.join(".volta/bin/volta-shim"), "#!/bin/sh\nexit 0\n");
    symlink("volta-shim", home.join(".volta/bin/pdd")).unwrap();
    write(
        &home.join(".volta/tools/user/bins/pdd.json"),
        r#"{"name":"pdd","package":"@promptdriven/pdd"}"#,
    );
    let nvm = home.join(".nvm/versions/node/v20.12.0");
    let nvm_pkg = nvm.join("lib/node_modules/@promptdriven/pdd");
    make_exec(&nvm_pkg.join("bin/pdd.mjs"), "#!/usr/bin/env node\n");
    write_pkg_json(&nvm_pkg, "@promptdriven/pdd", "0.1.39", "bin/pdd.mjs");
    fs::create_dir_all(nvm.join("bin")).unwrap();
    symlink(
        "../lib/node_modules/@promptdriven/pdd/bin/pdd.mjs",
        nvm.join("bin/pdd"),
    )
    .unwrap();
    make_exec(
        &home.join("miniconda3/bin/pdd"),
        "#!/bin/sh\n# python pdd-cli\necho 'pdd, version 0.0.305'\n",
    );
    let alias_dir = f.root.join("alias-current");
    fs::create_dir_all(&alias_dir).unwrap();
    symlink(&f.current, alias_dir.join("pdd")).unwrap();
    let path = format!("{}:{}", s(f.current.parent().unwrap()), s(&alias_dir));
    let env = env_of(&[("HOME", &s(home)), ("PATH", &path)]);

    let diagnosis = diagnose_host_installs(&diag_opts(&f, &env, None, None, 2_000));
    assert!(diagnosis.has_conflict);
    let fixes: Vec<String> = diagnosis
        .duplicates
        .iter()
        .filter_map(|d| d.remediation.clone())
        .collect();
    assert!(
        fixes.contains(&"volta uninstall @promptdriven/pdd".to_string()),
        "{fixes:?}"
    );
    assert!(
        fixes.iter().any(
            |x| x.starts_with("npm uninstall -g @promptdriven/pdd --prefix")
                && x.contains(".nvm/versions/node/v20.12.0")
        ),
        "{fixes:?}"
    );
    assert!(
        fixes.contains(&"pip uninstall pdd-cli".to_string()),
        "{fixes:?}"
    );
    assert_eq!(diagnosis.duplicates.len(), 3, "{:?}", diagnosis.duplicates);
    let all_paths: Vec<String> = diagnosis
        .duplicates
        .iter()
        .map(|d| d.path.clone())
        .collect();
    assert!(
        !all_paths.iter().any(|p| p.contains("alias-current")),
        "{all_paths:?}"
    );
    let warnings = format_dual_install_warnings(&diagnosis, Some(&s(home))).join("\n");
    assert!(
        warnings.contains("Competing pdd installs") && warnings.contains("pip uninstall pdd-cli"),
        "{warnings}"
    );

    // PDD_PATH_DIAG_DONE stops the probes (no recursion into other pdd copies).
    let mut guarded = env.clone();
    guarded.insert("PDD_PATH_DIAG_DONE".into(), "1".into());
    let quiet = diagnose_host_installs(&diag_opts(&f, &guarded, None, None, 2_000));
    assert!(quiet
        .duplicates
        .iter()
        .all(|d| d.version.is_none() || d.kind != "pypi"));
}

// test/doctor.test.mjs Test E and test/path-diagnostic.test.mjs PATH7: a hanging pdd is bounded.
#[test]
fn hanging_pdd_version_probe_is_bounded() {
    let f = host_fixture();
    let hang = f.root.join("hang/pdd");
    make_exec(&hang, "#!/bin/sh\n/bin/sleep 30\n");
    let path = format!(
        "{}:{}",
        s(hang.parent().unwrap()),
        s(f.current.parent().unwrap())
    );
    let env = env_of(&[("HOME", &s(&f.home)), ("PATH", &path)]);
    let started = Instant::now();
    let diagnosis = diagnose_host_installs(&diag_opts(&f, &env, None, None, 300));
    assert!(started.elapsed().as_secs() < 10, "{:?}", started.elapsed());
    let dup = diagnosis
        .duplicates
        .iter()
        .find(|d| d.path == s(&hang))
        .expect("hanging pdd listed");
    assert!(dup.version_timed_out && dup.version.is_none(), "{dup:?}");
    assert!(dup.shadows_current);
    let warnings = format_dual_install_warnings(&diagnosis, Some(&s(&f.home))).join("\n");
    assert!(warnings.contains("version timed out"), "{warnings}");
    assert!(hang.is_file());
}

// test/path-diagnostic.test.mjs PATH8/PATH9: an unscoped npm "pdd" package on PATH.
#[test]
fn host_diagnosis_flags_unscoped_npm_pdd_packages() {
    for legacy in [false, true] {
        let f = host_fixture();
        let prefix = f.root.join("npm-unscoped");
        let pkg_dir = prefix.join("lib/node_modules/pdd");
        if legacy {
            make_exec(&pkg_dir.join("bin/pdd.mjs"), "#!/bin/sh\necho 0.1.31\n");
            write_pkg_json(&pkg_dir, "pdd", "0.1.31", "bin/pdd.mjs");
        } else {
            write(
                &pkg_dir.join("package.json"),
                r#"{"name":"pdd","version":"0.4.14"}"#,
            );
        }
        fs::create_dir_all(prefix.join("bin")).unwrap();
        let path = format!(
            "{}:{}",
            s(&prefix.join("bin")),
            s(f.current.parent().unwrap())
        );
        let env = env_of(&[("HOME", &s(&f.home)), ("PATH", &path)]);
        let diagnosis = diagnose_host_installs(&diag_opts(&f, &env, None, None, 1_000));
        assert!(diagnosis.has_conflict, "legacy={legacy}");
        let found = if legacy {
            &diagnosis.unscoped_npm.legacy
        } else {
            &diagnosis.unscoped_npm.foreign
        };
        assert_eq!(found.as_deref(), Some(s(&pkg_dir).as_str()));
        assert_eq!(
            diagnosis.unscoped_npm.remediation.as_deref(),
            Some("npm uninstall -g pdd && npm install -g @promptdriven/pdd")
        );
    }
}

// test/doctor.test.mjs and test/cli-ux-polish.test.mjs: one shared MCP fix line, gh by token, retired skills.
#[test]
fn doctor_report_dedupes_the_mcp_fix_line_and_lists_retired_skills() {
    let (_tmp, root) = temp_root();
    let home = root.join("home");
    let cwd = root.join("repo");
    write(&home.join(".codex/config.toml"), "");
    write(&home.join(".claude.json"), "");
    write(&home.join(".gemini/config/mcp_config.json"), "");
    write(
        &home.join(".agents/skills/pdd-bug/SKILL.md"),
        "---\nname: pdd-bug\nmetadata:\n  pdd-skills: 0.1.39\n---\n",
    );
    fs::create_dir_all(&cwd).unwrap();
    let env = env_of(&[("HOME", &s(&home)), ("PATH", ""), ("GH_TOKEN", "gho_demo")]);
    let report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: &cwd,
        env: &env,
        home: Some(&home),
        json: false,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("22.20.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(None),
        spawn_override: None,
        hosts_override_path: pdd_setup::doctor::offline_no_hosts_override(),
        cloud_probe_override: Some(&pdd_setup::doctor::offline_reachable_cloud_probe),
    });
    assert_eq!(report.exit_code, 1);
    let text = format_doctor_report(&report, Some(&s(&home)));
    let fixes = text
        .lines()
        .filter(|l| l.trim() == "fix: pdd setup --yes")
        .count();
    assert_eq!(fixes, 1, "{text}");
    assert!(text.contains("ready for live previews"), "{text}");
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.code == "skills-retired" && f.message.contains("pdd-bug")),
        "{text}"
    );
}

// test/release-notice.test.mjs: 24h cache, --version always informs, 24h dedupe, 1h back-off.
#[test]
fn release_notice_caches_for_a_day_and_backs_off_an_hour_after_errors() {
    let (_tmp, state) = temp_root();
    let env = env_of(&[("HOME", &s(&state))]);
    let fetches = Cell::new(0);
    let fetch = || -> Result<Value, String> {
        fetches.set(fetches.get() + 1);
        Ok(json!([{"tag_name": "alpha-v0.1.99", "draft": false}]))
    };
    let notice =
        |env: &BTreeMap<String, String>, now: i64, version_cmd: bool, interactive: bool| {
            check_release_notice(&ReleaseNoticeOptions {
                current_version: "0.1.31",
                is_version_command: version_cmd,
                interactive,
                env,
                state_home: Some(&state),
                now_ms: Some(now),
                fetch_override: Some(Some(&fetch)),
                update_command: None,
            })
        };
    let t0 = 1_700_000_000_000_i64;
    for (key, value) in [
        ("CI", "true"),
        ("PDD_AGENT_SESSION", "1"),
        ("PDD_NO_UPDATE_CHECK", "1"),
    ] {
        let mut quiet = env.clone();
        quiet.insert(key.into(), value.into());
        assert_eq!(notice(&quiet, t0, false, true), None, "{key}");
    }
    assert_eq!(fetches.get(), 0);
    let first = notice(&env, t0, false, true).expect("first notice");
    assert!(
        first.contains("0.1.31 -> 0.1.99") && first.contains("To update, run: pdd update"),
        "{first}"
    );
    assert_eq!(fetches.get(), 1);
    assert_eq!(
        notice(&env, t0 + 5 * 60_000, false, true),
        None,
        "deduplicated for 24h"
    );
    assert_eq!(
        notice(&env, t0 + 5 * 60_000, true, false).as_deref(),
        Some(first.as_str())
    );
    assert_eq!(fetches.get(), 1, "cached for 24h");

    // Tags: plain, v- and alpha-v; stable beats prerelease, then the highest version wins.
    assert_eq!(
        parse_release_version("alpha-v0.1.32").as_deref(),
        Some("0.1.32")
    );
    assert_eq!(parse_release_version("not-a-tag"), None);
    let pick = |list: Value| pick_latest_release(&list).map(|p| (p.tag, p.version));
    assert_eq!(
        pick(json!([
            {"tag_name": "alpha-v0.1.99", "draft": true, "prerelease": true},
            {"tag_name": "alpha-v0.1.31", "prerelease": true, "published_at": "2026-11-12T10:00:00Z"},
            {"tag_name": "alpha-v0.1.32", "prerelease": true, "published_at": "2026-11-13T10:00:00Z"}
        ])),
        Some(("alpha-v0.1.32".into(), "0.1.32".into()))
    );
    assert_eq!(
        pick(json!([
            {"tag_name": "v0.1.99", "prerelease": true},
            {"tag_name": "v0.1.40", "published_at": "2026-11-21T12:00:00Z"},
            {"tag_name": "v0.2.0", "published_at": "2026-11-19T12:00:00Z"}
        ])),
        Some(("v0.2.0".into(), "0.2.0".into()))
    );
    assert_eq!(
        pick(json!([{"tag_name": "alpha-v0.1.32", "draft": true}])),
        None
    );

    let (_tmp2, err_state) = temp_root();
    let err_fetches = Cell::new(0);
    let failing = || -> Result<Value, String> {
        err_fetches.set(err_fetches.get() + 1);
        Err("offline".to_string())
    };
    let offline = |now: i64| {
        check_release_notice(&ReleaseNoticeOptions {
            current_version: "0.1.31",
            is_version_command: false,
            interactive: true,
            env: &env,
            state_home: Some(&err_state),
            now_ms: Some(now),
            fetch_override: Some(Some(&failing)),
            update_command: None,
        })
    };
    assert_eq!(offline(t0), None);
    assert_eq!(offline(t0 + 30 * 60_000), None);
    assert_eq!(err_fetches.get(), 1, "no retry within the hour");
    assert_eq!(offline(t0 + 61 * 60_000), None);
    assert_eq!(err_fetches.get(), 2);
}
