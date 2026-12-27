// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::{
    builder::{Adapter, Generated, Proof, Request},
    language::{
        detect_project_languages, extension_language, manifest_language, native_start_artifact_path,
    },
    patch_store::{is_secret_path, safe},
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
    let start_argv = match (target.get("start"), target.get("command")) {
        (Some(s), Some(c)) => {
            let sv = command(s)?;
            let cv = command(c)?;
            if sv != cv {
                return Err(io::Error::other(
                    "target defines conflicting start and command values",
                ));
            }
            sv
        }
        (Some(s), None) => command(s)?,
        (None, Some(c)) => command(c)?,
        (None, None) => command(target)?,
    };
    Ok(Binding {
        kind: target["kind"].as_str().unwrap_or("cli").into(),
        start: start_argv,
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

const MAX_SUBPROCESS_OUTPUT_BYTES: u64 = 16 * 1024 * 1024;

#[cfg(unix)]
struct ProcessTreeGuard {
    pgid: libc::pid_t,
}

#[cfg(unix)]
impl Drop for ProcessTreeGuard {
    fn drop(&mut self) {
        // Terminate any lingering descendants on EVERY exit path, including normal success (P1-4).
        if self.pgid > 0 {
            unsafe {
                libc::kill(-self.pgid, libc::SIGKILL);
            }
        }
    }
}

#[cfg(windows)]
mod win_job {
    use std::os::windows::io::AsRawHandle;

    type Handle = *mut core::ffi::c_void;
    const JOB_OBJECT_EXTENDED_LIMIT_INFORMATION: u32 = 9;
    const JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE: u32 = 0x2000;

    #[repr(C)]
    struct IoCounters {
        read_operation_count: u64,
        write_operation_count: u64,
        other_operation_count: u64,
        read_transfer_count: u64,
        write_transfer_count: u64,
        other_transfer_count: u64,
    }

    #[repr(C)]
    struct JobObjectBasicLimitInformation {
        per_process_user_time_limit: i64,
        per_job_user_time_limit: i64,
        limit_flags: u32,
        minimum_working_set_size: usize,
        maximum_working_set_size: usize,
        active_process_limit: u32,
        affinity: usize,
        priority_class: u32,
        scheduling_class: u32,
    }

    #[repr(C)]
    struct JobObjectExtendedLimitInformation {
        basic_limit_information: JobObjectBasicLimitInformation,
        io_info: IoCounters,
        process_memory_limit: usize,
        job_memory_limit: usize,
        peak_process_memory_used: usize,
        peak_job_memory_used: usize,
    }

    #[link(name = "kernel32")]
    extern "system" {
        fn CreateJobObjectW(attrs: *mut core::ffi::c_void, name: *const u16) -> Handle;
        fn SetInformationJobObject(
            job: Handle,
            class: u32,
            info: *const core::ffi::c_void,
            len: u32,
        ) -> i32;
        fn AssignProcessToJobObject(job: Handle, process: Handle) -> i32;
        fn CloseHandle(handle: Handle) -> i32;
    }

    pub(super) struct ProcessTreeGuard {
        job: Handle,
    }

    impl ProcessTreeGuard {
        pub(super) fn attach(child: &std::process::Child) -> Self {
            let job = unsafe { CreateJobObjectW(core::ptr::null_mut(), core::ptr::null()) };
            if !job.is_null() {
                let mut info: JobObjectExtendedLimitInformation = unsafe { core::mem::zeroed() };
                info.basic_limit_information.limit_flags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
                unsafe {
                    let _ = SetInformationJobObject(
                        job,
                        JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
                        &info as *const _ as *const core::ffi::c_void,
                        core::mem::size_of::<JobObjectExtendedLimitInformation>() as u32,
                    );
                    let _ = AssignProcessToJobObject(job, child.as_raw_handle());
                }
            }
            Self { job }
        }
    }

    impl Drop for ProcessTreeGuard {
        fn drop(&mut self) {
            if !self.job.is_null() {
                unsafe {
                    let _ = CloseHandle(self.job);
                }
            }
        }
    }
}

fn kill_child_tree(child: &mut std::process::Child) {
    #[cfg(unix)]
    unsafe {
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
    #[cfg(unix)]
    let _tree_guard = ProcessTreeGuard {
        pgid: child.id() as libc::pid_t,
    };
    #[cfg(windows)]
    let _tree_guard = win_job::ProcessTreeGuard::attach(&child);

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
    drop(_tree_guard);
    stdout.rewind()?;
    let mut bytes = vec![];
    stdout
        .take(MAX_SUBPROCESS_OUTPUT_BYTES + 1)
        .read_to_end(&mut bytes)?;
    if bytes.len() as u64 > MAX_SUBPROCESS_OUTPUT_BYTES {
        return Err(io::Error::other("subprocess output exceeded limit"));
    }
    Ok(bytes)
}

const MAX_ANSWER_FILE_BYTES: u64 = 4 * 1024 * 1024;

fn ensure_no_symlinks_under(base: &Path, rel: &Path) -> io::Result<()> {
    let mut cur = base.to_path_buf();
    for comp in rel.components() {
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_dir() {
                    return Err(io::Error::other(
                        "unsafe symlink or non-directory in answer cache path",
                    ));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => break,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

fn create_dir_all_no_symlinks(base: &Path, rel: &Path) -> io::Result<()> {
    let mut cur = base.to_path_buf();
    for comp in rel.components() {
        cur.push(comp);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_dir() {
                    return Err(io::Error::other(
                        "unsafe symlink in answer cache destination",
                    ));
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                fs::create_dir(&cur)?;
            }
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

fn read_regular_nofollow(path: &Path, max_bytes: u64) -> io::Result<Vec<u8>> {
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(libc::O_NOFOLLOW);
    }
    let file = opts.open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::other("answer cache entry is not a regular file"));
    }
    if meta.len() > max_bytes {
        return Err(io::Error::other("answer cache entry exceeds size limit"));
    }
    let mut buf = Vec::with_capacity(meta.len() as usize);
    file.take(max_bytes + 1).read_to_end(&mut buf)?;
    if buf.len() as u64 > max_bytes {
        return Err(io::Error::other("answer cache entry exceeds size limit"));
    }
    Ok(buf)
}

fn copy_answers_inner(from: &Path, to: &Path, require_json: bool) -> io::Result<()> {
    let meta = match fs::symlink_metadata(from) {
        Ok(m) => m,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(io::Error::other("unsafe symlink in answer cache source"));
    }
    if from == to {
        return Ok(());
    }
    match fs::symlink_metadata(to) {
        Ok(m) => {
            if m.file_type().is_symlink() || !m.is_dir() {
                return Err(io::Error::other(
                    "unsafe symlink in answer cache destination",
                ));
            }
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            fs::create_dir(to)?;
        }
        Err(e) => return Err(e),
    }
    for e in fs::read_dir(from)? {
        let e = e?;
        let name = e.file_name();
        let ty = e.file_type()?;
        if ty.is_symlink() {
            return Err(io::Error::other("symlink rejected inside answer cache"));
        }
        let dst = to.join(&name);
        if ty.is_dir() {
            copy_answers_inner(&e.path(), &dst, require_json)?;
        } else if ty.is_file() {
            let bytes = read_regular_nofollow(&e.path(), MAX_ANSWER_FILE_BYTES)?;
            if require_json && serde_json::from_slice::<Value>(&bytes).is_err() {
                continue;
            }
            if let Ok(dst_meta) = fs::symlink_metadata(&dst) {
                if dst_meta.file_type().is_symlink() || !dst_meta.is_file() {
                    return Err(io::Error::other(
                        "unsafe symlink at answer cache destination",
                    ));
                }
            }
            let mut tmp = tempfile::Builder::new()
                .prefix(".pdd-ans-")
                .tempfile_in(to)?;
            tmp.write_all(&bytes)?;
            tmp.as_file().sync_all()?;
            tmp.persist(&dst).map_err(|err| err.error)?;
        }
    }
    Ok(())
}

fn copy_answers(
    from_base: &Path,
    from_rel: &Path,
    to_base: &Path,
    to_rel: &Path,
    require_json: bool,
) -> io::Result<()> {
    ensure_no_symlinks_under(from_base, from_rel)?;
    let from = from_base.join(from_rel);
    if fs::symlink_metadata(&from).is_err() {
        return Ok(());
    }
    create_dir_all_no_symlinks(to_base, to_rel)?;
    copy_answers_inner(&from, &to_base.join(to_rel), require_json)
}

/// Collect a bounded, secret-free snapshot of project layout, detected languages, and key
/// manifest/source files from `copy` so hosted inference can run inside an EMPTY isolated
/// directory without direct filesystem access to the repository or host.
/// Conservative allowlist for files serialized into hosted inference `context_snippets` (P0-4):
/// ONLY source code, build manifests, `pdd.json`, prompts, and contracts — NEVER ordinary
/// application configuration/data files (such as `appsettings.json`, `auth.json`, `.dev.vars`,
/// or `application_default_credentials.json`).
fn is_hosted_context_snippet_file(rel_slash: &str) -> bool {
    if !safe(rel_slash) || is_secret_path(rel_slash) {
        return false;
    }
    if extension_language(rel_slash).is_some() {
        return true;
    }
    let lower = rel_slash.to_ascii_lowercase();
    if lower == "pdd.json"
        || lower.starts_with("prompts/")
        || lower.starts_with("contracts/")
        || lower.ends_with(".prompt.md")
    {
        return true;
    }
    let Some(filename) = Path::new(rel_slash).file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    manifest_language(filename).is_some()
        || matches!(
            filename.to_ascii_lowercase().as_str(),
            "makefile" | "gnumakefile" | "rust-toolchain.toml" | "tsconfig.json" | "jsconfig.json"
        )
}

fn contains_inline_secret_marker(text: &str) -> bool {
    text.contains("-----BEGIN ")
        || text.contains("PRIVATE KEY")
        || text.contains("AKIA")
        || text.contains("ghp_")
        || text.contains("gho_")
        || text.contains("github_pat_")
        || text.contains("sk-ant-")
        || text.contains("sk-proj-")
}

pub fn collect_bounded_project_context(copy: &Path, owner: &str) -> io::Result<Value> {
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
                if remaining > 0 && is_hosted_context_snippet_file(&rel_slash) {
                    let limit = MAX_FILE_BYTES.min(remaining);
                    if let Ok(meta) = entry.metadata() {
                        if meta.len() as usize <= limit {
                            if let Ok(bytes) = read_regular_nofollow(&entry.path(), limit as u64) {
                                if let Ok(text) = String::from_utf8(bytes) {
                                    if !contains_inline_secret_marker(&text) {
                                        remaining = remaining.saturating_sub(text.len());
                                        snippets.insert(rel_slash, text);
                                    }
                                }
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
        let Some(code_binding) = resolved.binding else {
            return Err(io::Error::other(
                "candidate does not match its Story command",
            ));
        };
        if code_binding.kind != expected.kind
            || code_binding.command.as_deref() != Some(expected.start.as_slice())
        {
            return Err(io::Error::other(
                "production resolved binding does not match validated candidate binding",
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
                        // Verify genuine compiled native binary magic (ELF, Mach-O, or PE)
                        // so a script cannot masquerade as a compiled native artifact (P1-6).
                        let mut f = fs::File::open(&p).ok()?;
                        let mut magic = [0u8; 4];
                        f.read_exact(&mut magic).ok()?;
                        let is_native_magic = magic == [0x7f, b'E', b'L', b'F']
                            || magic == [0xfe, 0xed, 0xfa, 0xce]
                            || magic == [0xce, 0xfa, 0xed, 0xfe]
                            || magic == [0xfe, 0xed, 0xfa, 0xcf]
                            || magic == [0xcf, 0xfa, 0xed, 0xfe]
                            || magic == [0xca, 0xfe, 0xba, 0xbe]
                            || magic == [0xbe, 0xba, 0xfe, 0xca]
                            || &magic[..2] == b"MZ";
                        if !is_native_magic {
                            return None;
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
        let cache_rel = Path::new(".pdd/cache/test");
        if let Some(ans_parent) = answers.parent() {
            let ans_name = answers
                .file_name()
                .unwrap_or_else(|| std::ffi::OsStr::new("answers"));
            copy_answers(ans_parent, Path::new(ans_name), copy, cache_rel, false)?;
        }
        let target = if local { "code" } else { "both" };
        let scratch_parent = copy.parent().unwrap_or(copy);
        let test_scratch = tempfile::Builder::new()
            .prefix("verify-tmp-")
            .tempdir_in(scratch_parent)?;
        let mut test_cmd = Command::new(&self.pdd);
        test_cmd.env_clear();
        // Explicit minimal allowlist (never forwarding wildcard `PDD_*` or ambient secrets) (P1-3).
        const ALLOWED_TEST_ENV: &[&str] = &[
            "PATH",
            "USER",
            "LOGNAME",
            "LANG",
            "LC_ALL",
            "LC_CTYPE",
            "TERM",
            "TZ",
            "NO_COLOR",
            "CLICOLOR",
            "RUST_BACKTRACE",
            "SSL_CERT_FILE",
            "SSL_CERT_DIR",
            "CARGO_HOME",
            "RUSTUP_HOME",
            "PDD_RUNTIME_URL",
            "PDD_STATE_DIR",
            "PDD_NO_UPDATE_CHECK",
            "PDD_RUNTIME_CLIENT_NO_BG_REFRESH",
            "PDD_RUNTIME_CLIENT_NO_INSTALL",
            "PDD_RUNTIME_CLIENT_PATH",
            "PDD_INTERPRETER_URL",
            "PDD_INTERPRETER_TOKEN",
            "PDD_NO_REPO_METADATA",
            "PDD_TELEMETRY",
        ];
        for key in ALLOWED_TEST_ENV {
            if let Some(v) = std::env::var_os(key) {
                test_cmd.env(key, v);
            }
        }
        if local {
            let local_home = test_scratch.path().join("home");
            fs::create_dir_all(&local_home)?;
            test_cmd
                .env("HOME", &local_home)
                .env("XDG_CONFIG_HOME", local_home.join(".config"))
                .env("XDG_CACHE_HOME", local_home.join(".cache"))
                .env("XDG_DATA_HOME", local_home.join(".local/share"))
                .env("TMPDIR", test_scratch.path());
            if let Some(v) = std::env::var_os("XDG_STATE_HOME") {
                test_cmd.env("XDG_STATE_HOME", v);
            }
        } else {
            for key in [
                "HOME",
                "TMPDIR",
                "TEMP",
                "TMP",
                "XDG_STATE_HOME",
                "XDG_CONFIG_HOME",
                "XDG_CACHE_HOME",
                "XDG_DATA_HOME",
                "HTTP_PROXY",
                "HTTPS_PROXY",
                "NO_PROXY",
                "http_proxy",
                "https_proxy",
                "no_proxy",
            ] {
                if let Some(v) = std::env::var_os(key) {
                    test_cmd.env(key, v);
                }
            }
        }
        test_cmd
            .args(["test", "--target", target, "--json"])
            .env("CARGO_TARGET_DIR", copy.join("target"))
            .env("PDD_JIT_VERIFY", "1");
        let result = run(&mut test_cmd, copy, &[], cancel);
        let cancelled_or_timed_out = matches!(
            &result,
            Err(e) if matches!(e.to_string().as_str(), "conflict" | "process timed out")
        );
        if !local && !cancelled_or_timed_out {
            if let Some(ans_parent) = answers.parent() {
                let ans_name = answers
                    .file_name()
                    .unwrap_or_else(|| std::ffi::OsStr::new("answers"));
                copy_answers(copy, cache_rel, ans_parent, Path::new(ans_name), true)?;
            }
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
