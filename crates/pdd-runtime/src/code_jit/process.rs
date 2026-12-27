// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::{
    builder::{Adapter, Generated, Proof, Request},
    language::{detect_project_languages, native_start_artifact_path},
    patch_store::{is_secret_path, is_workspace_input, safe},
    sandbox::{
        prepare_builder_command, resolve_build_sandbox, resolve_builder_read_limit,
        resolve_hosted_inference_sandbox,
    },
};
use crate::compiled_test::binding::{
    load_code_config, resolve_code_binding, validate_command_spec,
};
use pdd_core::code_jit::Binding;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, Read, Seek, Write},
    path::{Path, PathBuf},
    process::Command,
    thread,
    time::{Duration, Instant},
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

const DEFAULT_PROCESS_TIMEOUT_SECS: u64 = 300;

fn process_timeout() -> Duration {
    std::env::var("PDD_JIT_PROCESS_TIMEOUT_SECS")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .map(|s| Duration::from_secs(s.clamp(1, 3600)))
        .unwrap_or_else(|| Duration::from_secs(DEFAULT_PROCESS_TIMEOUT_SECS))
}

fn kill_child_tree(child: &mut std::process::Child) {
    #[cfg(unix)]
    unsafe {
        // The child owns its own process group (`process_group(0)` / `setpgid(0, 0)`).
        // Kill the entire group so grandchild processes never outlive timeout or cancel.
        libc::kill(-(child.id() as i32), libc::SIGKILL);
    }
    let _ = child.kill();
    let _ = child.wait();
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
    let deadline = Instant::now() + process_timeout();
    loop {
        if cancel() {
            kill_child_tree(&mut child);
            return Err(io::Error::other("conflict"));
        }
        if Instant::now() >= deadline {
            kill_child_tree(&mut child);
            return Err(io::Error::other("process timed out"));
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

/// Collect a bounded, secret-free snapshot of project layout, detected languages, and key
/// manifest/source files from `copy` so hosted inference can run inside an EMPTY isolated
/// directory without direct filesystem access to the repository or host.
pub(crate) fn collect_bounded_project_context(copy: &Path, owner: &str) -> io::Result<Value> {
    const MAX_TOTAL_BYTES: usize = 48 * 1024;
    const MAX_FILE_BYTES: usize = 8 * 1024;
    let langs: Vec<&'static str> = detect_project_languages(copy, Some(owner), &[])?
        .into_iter()
        .map(|l| l.label())
        .collect();
    let mut file_list = Vec::new();
    let mut snippets: BTreeMap<String, String> = BTreeMap::new();
    let mut remaining = MAX_TOTAL_BYTES;
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        let Ok(entries) = fs::read_dir(copy.join(&dir)) else {
            continue;
        };
        let mut items: Vec<_> = entries.flatten().collect();
        items.sort_by_key(|e| e.file_name());
        for entry in items {
            let rel = dir.join(entry.file_name());
            let Some(name) = rel.to_str() else { continue };
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !safe(&rel_slash) || is_secret_path(&rel_slash) {
                continue;
            }
            let Ok(ty) = entry.file_type() else {
                continue;
            };
            if ty.is_dir() {
                dirs.push(rel);
            } else if ty.is_file() {
                if file_list.len() < 200 {
                    file_list.push(rel_slash.clone());
                }
                if remaining > 0 && is_workspace_input(&rel_slash) {
                    if let Ok(bytes) = fs::read(entry.path()) {
                        if bytes.len() <= MAX_FILE_BYTES && bytes.len() <= remaining {
                            if let Ok(text) = String::from_utf8(bytes) {
                                remaining = remaining.saturating_sub(text.len());
                                snippets.insert(rel_slash, text);
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(json!({
        "project_languages": langs,
        "files": file_list,
        "context_snippets": snippets,
    }))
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
        let scratch_parent = copy.parent().unwrap_or(copy);
        let scratch = tempfile::Builder::new()
            .prefix("builder-tmp-")
            .tempdir_in(scratch_parent)?;

        if let Some(bin) = &self.builder {
            // Custom local builder runs inside the strictly network-denied sandbox with
            // read-only access to the secret-filtered workspace copy.
            let raw_request = serde_json::to_string(r)?;
            let limit = resolve_builder_read_limit(
                copy,
                scratch.path(),
                Some(bin.as_path()),
                dirs::home_dir().as_deref(),
                self.repo_root.as_deref(),
            );
            let mut cmd = prepare_builder_command(&bin.to_string_lossy(), &[], &limit)?;
            return Ok(serde_json::from_slice(&run(
                &mut cmd,
                copy,
                raw_request.as_bytes(),
                cancel,
            )?)?);
        }

        // Default hosted inference (`codex exec`): separate project inspection from hosted
        // inference. Collect a bounded, secret-stripped project context first, then run
        // `codex exec` inside an EMPTY working directory with zero filesystem access to the
        // repository or workspace copy, minimal allowlisted env, and HTTPS/DNS-only egress.
        let context = collect_bounded_project_context(copy, &r.owner)?;
        let mut req_val = serde_json::to_value(r)?;
        if let Some(obj) = req_val.as_object_mut() {
            obj.insert("project_context".to_string(), context);
        }
        let raw_request = serde_json::to_string(&req_val)?;
        let empty_dir = tempfile::Builder::new()
            .prefix("hosted-infer-")
            .tempdir_in(scratch_parent)?;
        let limit = resolve_hosted_inference_sandbox(
            empty_dir.path(),
            scratch.path(),
            dirs::home_dir().as_deref(),
            self.repo_root.as_deref(),
        );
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
        let mut cmd = prepare_builder_command("codex", &args, &limit)?;
        Ok(serde_json::from_slice(&run(
            &mut cmd,
            empty_dir.path(),
            &prompt_bytes,
            cancel,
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
        // Discover the complete expected suite BEFORE running verification so incomplete
        // reports or dropped Stories can never satisfy proof.
        let found = pdd_core::discovery::discover_project(copy, true)
            .map_err(|e| io::Error::other(e.message().to_owned()))?;
        let expected_scenarios: BTreeSet<String> =
            found.tests().iter().map(|c| c.path().to_owned()).collect();
        let owner_scenarios: BTreeSet<String> = found
            .tests()
            .iter()
            .filter(|case| pdd_core::verification_records::scenario_prompts(case).contains(owner))
            .map(|c| c.path().to_owned())
            .collect();
        let expected_stories: BTreeSet<String> = found
            .stories()
            .iter()
            .map(|s| s.path().to_owned())
            .chain(
                found
                    .tests()
                    .iter()
                    .flat_map(|c| c.story_paths().iter().cloned()),
            )
            .collect();
        if owner_scenarios.is_empty()
            || expected_scenarios.is_empty()
            || expected_stories.is_empty()
        {
            return Err(io::Error::other(
                "no complete Story proof for selected prompt",
            ));
        }

        // Build once inside the isolated, network-denied build sandbox, and when the start
        // command invokes a native compiled artifact, prove the build produced it freshly.
        if let Some(bound) = binding(copy, owner)? {
            let project_langs = detect_project_languages(copy, Some(owner), &[])?;
            let native_artifact = native_start_artifact_path(&bound.start, &project_langs)?;
            if let Some(rel) = native_artifact.as_deref() {
                if bound.build.is_empty() {
                    return Err(io::Error::other(
                        "native start artifact requires a build command",
                    ));
                }
                let primary = copy.join(rel);
                let win_exe = copy.join(format!("{rel}.exe"));
                if primary.symlink_metadata().is_ok() || win_exe.symlink_metadata().is_ok() {
                    return Err(io::Error::other(
                        "start artifact must be produced by build, not pre-existing",
                    ));
                }
            }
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
            if let Some(rel) = native_artifact.as_deref() {
                let produced = [copy.join(rel), copy.join(format!("{rel}.exe"))]
                    .into_iter()
                    .find_map(|p| {
                        let meta = p.symlink_metadata().ok()?;
                        if !meta.is_file() {
                            return None;
                        }
                        #[cfg(unix)]
                        {
                            use std::os::unix::fs::PermissionsExt;
                            if (meta.permissions().mode() & 0o111) == 0 {
                                return None;
                            }
                        }
                        Some(p)
                    });
                if produced.is_none() {
                    return Err(io::Error::other(
                        "build did not produce declared start artifact",
                    ));
                }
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
        let report: Value = serde_json::from_slice(&result.map_err(|e| {
            if matches!(e.to_string().as_str(), "process timed out" | "conflict") {
                e
            } else {
                io::Error::other(if local { "stories" } else { "parity" })
            }
        })?)?;
        // Require complete coverage of EVERY discovered scenario and Story, with zero
        // missing or duplicate rows.
        let code = crate::compiled_test::exact_json::parse_exact_json(&fs::read_to_string(
            copy.join(".pdd/code-test/latest.json"),
        )?)
        .map_err(io::Error::other)?;
        let checked = crate::compiled_test::checked_scenarios(&code);
        if expected_scenarios
            .iter()
            .any(|path| !checked.contains(path))
        {
            return Err(io::Error::other(
                "no complete Story proof for selected prompt",
            ));
        }
        let rows = report["stories"]
            .as_array()
            .ok_or_else(|| io::Error::other("stories"))?;
        let mut reported_stories: BTreeSet<String> = BTreeSet::new();
        for row in rows {
            let Some(story_path) = row.get("story").and_then(Value::as_str) else {
                return Err(io::Error::other("incomplete Story report"));
            };
            if !reported_stories.insert(story_path.to_owned()) {
                return Err(io::Error::other("duplicate Story entry in report"));
            }
        }
        if reported_stories != expected_stories {
            return Err(io::Error::other("incomplete Story suite coverage"));
        }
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
        let parity_rows_complete = rows.iter().all(|s| {
            s["status"] == "agree"
                && s["code_status"] == "passed"
                && s["interpreter_status"] == "passed"
                && s["not_compared"]
                    .as_array()
                    .is_none_or(|arr| arr.is_empty())
        });
        Ok(Proof {
            stories: expected_stories.len(),
            passed,
            parity: !local
                && summary["disagree"] == 0
                && summary["not_compared"] == 0
                && summary["compared"].as_u64().is_some_and(|n| n > 0)
                && parity_rows_complete
                && report["interpreter"]["exit_code"] == 0,
        })
    }
}
