// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::builder::{Adapter, Generated, Proof, Request};
use crate::compiled_test::binding::{load_code_config, validate_command_spec};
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
impl Adapter for ProcessAdapter {
    fn validate_binding(&self, copy: &Path, owner: &str, expected: &Binding) -> io::Result<()> {
        if binding(copy, owner)?.as_ref() != Some(expected) || expected.start.is_empty() {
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
        let mut input = serde_json::to_vec(r)?;
        let mut cmd = if let Some(bin) = &self.builder {
            Command::new(bin)
        } else {
            let mut cmd = Command::new("codex");
            cmd.args(["exec", "--skip-git-repo-check", "--sandbox", "read-only"]);
            if let Some(m) = &r.model {
                cmd.arg("--model").arg(m);
            }
            if let Some(e) = &r.effort {
                cmd.arg("-c").arg(format!(
                    "model_reasoning_effort={}",
                    serde_json::to_string(e)?
                ));
            }
            cmd.arg("-");
            input=format!(r#"Return only JSON {{"files":{{"relative/path":"full source"}},"binding":{{"kind":"cli","start":["python3","relative/path"],"build":[],"env":[]}},"needs_package":false}}. Implement the prompt as readable project code in its natural layout. When prompt_diff is non-null edit only that change, preserving helpers. Use // Prompt: <owner> (# for Python) on line one. Include pdd.json with code.commands or code.targets matching the binding. Use cli, http, mcp or pdd.door.v2. Never install packages. Report needs_package if required. Request: {}"#,String::from_utf8_lossy(&input)).into_bytes();
            cmd
        };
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
            Command::new("git").args(["init", "-q", "--template="]),
            copy,
            &[],
            cancel,
        )?;
        if !local {
            run(
                Command::new("git").args([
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
        // Build once before running the suite. Only start commands belong to
        // individual Story steps. Keep tool outputs in the disposable tree.
        if let Some(bound) = binding(copy, owner)? {
            if let Some((program, args)) = bound.build.split_first() {
                let mut build = Command::new(program);
                build.args(args);
                if program == "cargo" && !args.iter().any(|a| a == "--target-dir") {
                    build.arg("--target-dir").arg(copy.join("target"));
                }
                run(&mut build, copy, &[], cancel)?;
            }
        }
        let cache = copy.join(".pdd/cache/test");
        copy_answers(answers, &cache)?;
        let target = if local { "code" } else { "both" };
        let result = run(
            Command::new(&self.pdd)
                .args(["test", "--target", target, "--json"])
                .env("PDD_JIT_VERIFY", "1"),
            copy,
            &[],
            cancel,
        );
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
