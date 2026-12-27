// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::{
    builder::{Adapter, Generated, Proof, Request},
    sandbox::{prepare_builder_command, resolve_build_sandbox, resolve_builder_read_limit},
};
use crate::compiled_test::binding::{
    load_code_config, resolve_code_binding, validate_command_spec,
};
use pdd_core::code_jit::Binding;
use serde_json::Value;
use std::{
    fs,
    io::{self, Read, Seek, Write},
    path::{Path, PathBuf},
    process::Command,
    thread,
    time::Duration,
};

pub struct ProcessAdapter {
    pub builder: Option<PathBuf>,
    pub pdd: PathBuf,
    pub repo_root: Option<PathBuf>,
}
pub fn targets(root: &Path) -> io::Result<serde_json::Map<String, Value>> {
    let cfg = load_code_config(root, None);
    if let Some(e) = cfg.error {
        return Err(io::Error::other(e));
    }
    let mut all = cfg.commands;
    all.extend(cfg.entries);
    all.extend(cfg.targets);
    Ok(all)
}
pub fn interpret_only(target: &Value) -> bool {
    target["kind"] == "interpret-only" || target["interpret_only"] == true
}
pub fn parse_binding(target: &Value) -> io::Result<Binding> {
    let command = |v: &Value| validate_command_spec(v, false).map_err(io::Error::other);
    Ok(Binding {
        kind: target["kind"].as_str().unwrap_or("cli").into(),
        start: command(
            target
                .get("start")
                .or_else(|| target.get("command"))
                .unwrap_or(target),
        )?,
        build: target
            .get("build")
            .filter(|v| !v.is_null() && !v.as_array().is_some_and(Vec::is_empty))
            .map(command)
            .transpose()?
            .unwrap_or_default(),
        env: if target["env"].is_array() {
            serde_json::from_value(target["env"].clone())?
        } else {
            vec![]
        },
    })
}
pub fn binding(root: &Path, owner: &str) -> io::Result<Option<Binding>> {
    targets(root)?
        .get(owner)
        .filter(|v| !interpret_only(v))
        .map(parse_binding)
        .transpose()
}

fn run(
    cmd: &mut Command,
    root: &Path,
    input: &[u8],
    cancel: &dyn Fn() -> bool,
) -> io::Result<Vec<u8>> {
    let mut stdin = tempfile::tempfile()?;
    stdin.write_all(input)?;
    stdin.rewind()?;
    let mut stdout = tempfile::tempfile()?;
    for key in [
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_OBJECT_DIRECTORY",
        "PDD_JIT_RUN_ID",
    ] {
        cmd.env_remove(key);
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    let mut child = cmd
        .current_dir(root)
        .stdin(stdin)
        .stdout(stdout.try_clone()?)
        .spawn()?;
    loop {
        if cancel() {
            #[cfg(unix)]
            // The child owns a new process group. Stop its verification children too.
            unsafe {
                libc::kill(-(child.id() as i32), libc::SIGKILL);
            }
            let _ = child.kill();
            child.wait()?;
            return Err(io::Error::other("conflict"));
        }
        if let Some(status) = child.try_wait()? {
            if !status.success() {
                return Err(io::Error::other(format!("command failed ({status})")));
            }
            break;
        }
        thread::sleep(Duration::from_millis(20));
    }
    stdout.rewind()?;
    let mut bytes = vec![];
    stdout.read_to_end(&mut bytes)?;
    Ok(bytes)
}

fn copy_answers(from: &Path, to: &Path) -> io::Result<()> {
    if !from.exists() || from == to {
        return Ok(());
    }
    fs::create_dir_all(to)?;
    for e in fs::read_dir(from)? {
        let e = e?;
        let dst = to.join(e.file_name());
        if e.file_type()?.is_dir() {
            copy_answers(&e.path(), &dst)?
        } else if e.file_type()?.is_file() {
            fs::copy(e.path(), dst)?;
        }
    }
    Ok(())
}
/// Language-neutral instructions for the built-in Code-Space JIT builder.
pub fn builder_instructions(owner: &str, request_json: &str) -> String {
    let example_config = serde_json::json!({
        "code": {
            "targets": {
                owner: {
                    "kind": "cli",
                    "build": ["<build-program>", "<build-argument>"],
                    "command": ["<program>", "<argument>"]
                }
            }
        }
    });
    format!(
        "Look at the project first. Use the language, build tool and style of the code around it, and never add a new language. \
Return only JSON {{\"files\":{{\"<relative/path>\":\"<full source>\",\"pdd.json\":\"<full pdd.json>\"}},\"binding\":{{\"kind\":\"cli\",\"build\":[\"<build-program>\",\"<build-argument>\"],\"start\":[\"<program>\",\"<argument>\"],\"env\":[]}},\"needs_package\":false}} (set \"build\":[] when no build step is needed). \
Include a complete pdd.json entry keyed by the exact prompt path \"{owner}\" whose \"build\" and \"command\" match binding.build and binding.start, for example: {example_config}. \
Preserve any other entries already in pdd.json. \
When prompt_diff is non-null edit only that change, preserving helpers. \
Put // Prompt: {owner} (# Prompt: {owner} for Python) on line one of each prompt-owned file; do not add a Prompt header to existing shared files such as src/lib.rs. \
Use cli, http, mcp or pdd.door.v2. Never install packages. Report needs_package if required. Request: {request_json}"
    )
}

impl Adapter for ProcessAdapter {
    fn validate_binding(&self, copy: &Path, owner: &str, expected: &Binding) -> io::Result<()> {
        if binding(copy, owner)?.as_ref() != Some(expected) || expected.start.is_empty() {
            return Err(io::Error::other(
                "candidate does not match its Story command",
            ));
        }
        let cfg = load_code_config(copy, None);
        if let Some(err) = cfg.error {
            return Err(io::Error::other(err));
        }
        let resolved = resolve_code_binding(owner, None, &cfg);
        if let Some(err) = resolved.error {
            return Err(io::Error::other(err));
        }
        if resolved.binding.is_none() {
            return Err(io::Error::other(
                "candidate does not match its Story command",
            ));
        }
        Ok(())
    }
    fn generate(
        &self,
        copy: &Path,
        r: &Request,
        cancel: &dyn Fn() -> bool,
    ) -> io::Result<Generated> {
        let raw_request = serde_json::to_string(r)?;
        let scratch_parent = copy.parent().unwrap_or(copy);
        let scratch = tempfile::Builder::new()
            .prefix("builder-tmp-")
            .tempdir_in(scratch_parent)?;
        let limit = resolve_builder_read_limit(
            copy,
            scratch.path(),
            self.builder.as_deref(),
            dirs::home_dir().as_deref(),
            self.repo_root.as_deref(),
        );
        let (program, args, input) = if let Some(bin) = &self.builder {
            (
                bin.to_string_lossy().into_owned(),
                Vec::new(),
                raw_request.into_bytes(),
            )
        } else {
            let mut args = vec![
                "exec".to_string(),
                "--skip-git-repo-check".to_string(),
                "--sandbox".to_string(),
                "read-only".to_string(),
            ];
            if let Some(m) = &r.model {
                args.push("--model".to_string());
                args.push(m.clone());
            }
            if let Some(e) = &r.effort {
                args.push("-c".to_string());
                args.push(format!(
                    "model_reasoning_effort={}",
                    serde_json::to_string(e)?
                ));
            }
            args.push("-".to_string());
            let prompt_bytes = builder_instructions(&r.owner, &raw_request).into_bytes();
            ("codex".to_string(), args, prompt_bytes)
        };
        let mut cmd = prepare_builder_command(&program, &args, &limit)?;
        Ok(serde_json::from_slice(&run(
            &mut cmd, copy, &input, cancel,
        )?)?)
    }
    fn verify(
        &self,
        owner: &str,
        copy: &Path,
        local: bool,
        answers: &Path,
        cancel: &dyn Fn() -> bool,
    ) -> io::Result<Proof> {
        // The existing Story runner requires a Git root and parity requires a
        // commit. Only empty metadata is created, never a checkout or stash.
        run(
            Command::new("git")
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .args(["init", "-q", "--template="]),
            copy,
            &[],
            cancel,
        )?;
        if !local {
            run(
                Command::new("git")
                    .env("GIT_CONFIG_NOSYSTEM", "1")
                    .env("GIT_CONFIG_GLOBAL", "/dev/null")
                    .args([
                        "-c",
                        "user.name=pdd",
                        "-c",
                        "user.email=pdd@local",
                        "-c",
                        "commit.gpgSign=false",
                        "-c",
                        "core.hooksPath=/dev/null",
                        "commit",
                        "--allow-empty",
                        "-qm",
                        "Temporary verification root",
                    ]),
                copy,
                &[],
                cancel,
            )?;
        }
        // Build once inside the isolated build sandbox (minimal allowlisted env,
        // zero ambient credentials, zero outbound network, no host/repo access).
        // Only start commands belong to individual Story steps.
        if let Some(bound) = binding(copy, owner)? {
            if let Some((program, args)) = bound.build.split_first() {
                let mut build_args = args.to_vec();
                let target_dir = copy.join("target");
                let is_cargo = Path::new(program)
                    .file_name()
                    .and_then(|s| s.to_str())
                    .is_some_and(|n| {
                        n.eq_ignore_ascii_case("cargo") || n.eq_ignore_ascii_case("cargo.exe")
                    });
                if is_cargo && !build_args.iter().any(|a| a == "--target-dir") {
                    build_args.push("--target-dir".to_string());
                    build_args.push(target_dir.to_string_lossy().into_owned());
                }
                let scratch_parent = copy.parent().unwrap_or(copy);
                let build_scratch = tempfile::Builder::new()
                    .prefix("build-tmp-")
                    .tempdir_in(scratch_parent)?;
                let limit = resolve_build_sandbox(
                    copy,
                    build_scratch.path(),
                    program,
                    dirs::home_dir().as_deref(),
                    self.repo_root.as_deref(),
                );
                let mut build = prepare_builder_command(program, &build_args, &limit)?;
                run(&mut build, copy, &[], cancel)?;
            }
        }
        let cache = copy.join(".pdd/cache/test");
        copy_answers(answers, &cache)?;
        let target = if local { "code" } else { "both" };
        let mut test_cmd = Command::new(&self.pdd);
        test_cmd.env_clear();
        for (k, v) in std::env::vars_os() {
            if let Some(name) = k.to_str() {
                if name.starts_with("PDD_")
                    || matches!(
                        name,
                        "PATH"
                            | "HOME"
                            | "USER"
                            | "LOGNAME"
                            | "LANG"
                            | "LC_ALL"
                            | "LC_CTYPE"
                            | "TERM"
                            | "TZ"
                            | "TMPDIR"
                            | "TEMP"
                            | "TMP"
                            | "XDG_STATE_HOME"
                            | "XDG_CONFIG_HOME"
                            | "XDG_CACHE_HOME"
                            | "XDG_DATA_HOME"
                            | "NO_COLOR"
                            | "CLICOLOR"
                            | "RUST_BACKTRACE"
                            | "SSL_CERT_FILE"
                            | "SSL_CERT_DIR"
                            | "HTTP_PROXY"
                            | "HTTPS_PROXY"
                            | "NO_PROXY"
                            | "http_proxy"
                            | "https_proxy"
                            | "no_proxy"
                    )
                {
                    test_cmd.env(name, v);
                }
            }
        }
        test_cmd
            .args(["test", "--target", target, "--json"])
            .env("CARGO_TARGET_DIR", copy.join("target"))
            .env("PDD_JIT_VERIFY", "1");
        let result = run(&mut test_cmd, copy, &[], cancel);
        if !local {
            copy_answers(&cache, answers)?;
        }
        let report: Value = serde_json::from_slice(
            &result.map_err(|_| io::Error::other(if local { "stories" } else { "parity" }))?,
        )?;
        // A global green report alone cannot authorize an untested owner.
        let found = pdd_core::discovery::discover_project(copy, true)
            .map_err(|e| io::Error::other(e.message().to_owned()))?;
        let code = crate::compiled_test::exact_json::parse_exact_json(&fs::read_to_string(
            copy.join(".pdd/code-test/latest.json"),
        )?)
        .map_err(io::Error::other)?;
        let checked = crate::compiled_test::checked_scenarios(&code);
        let covered = found
            .tests()
            .iter()
            .filter(|case| pdd_core::verification_records::scenario_prompts(case).contains(owner))
            .collect::<Vec<_>>();
        if covered.is_empty() || covered.iter().any(|case| !checked.contains(case.path())) {
            return Err(io::Error::other(
                "no complete Story proof for selected prompt",
            ));
        }
        let rows = report["stories"]
            .as_array()
            .ok_or_else(|| io::Error::other("stories"))?;
        let passed = rows
            .iter()
            .filter(|s| {
                if local {
                    s["status"] == "passed"
                } else {
                    s["code_status"] == "passed" && s["interpreter_status"] == "passed"
                }
            })
            .count();
        let summary = &report["summary"];
        Ok(Proof {
            stories: rows.len(),
            passed,
            parity: !local
                && summary["disagree"] == 0
                && summary["not_compared"] == 0
                && summary["compared"].as_u64().is_some_and(|n| n > 0)
                && rows.iter().all(|s| s["status"] == "agree")
                && report["interpreter"]["exit_code"] == 0,
        })
    }
}
