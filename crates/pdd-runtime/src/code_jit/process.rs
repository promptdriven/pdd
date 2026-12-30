// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::{
    builder::{Adapter, Generated, Proof, Request},
    cache::{hash, read, save},
    language::{
        detect_project_languages, extension_language, is_package_install_command,
        manifest_language, native_start_artifact_path, validate_binding_languages,
    },
    patch_store::{
        artifact_dir, filter_fresh_build_outputs, is_secret_path, is_workspace_input, safe,
        snapshot_stories,
    },
    sandbox::{
        prepare_builder_command, resolve_build_sandbox, resolve_builder_read_limit,
        resolve_hosted_inference_sandbox, resolve_package_install_sandbox, safe_git_command,
        trusted_git_bin,
    },
};
use crate::compiled_test::binding::{
    load_code_config, resolve_code_binding, validate_command_spec,
};
use pdd_core::code_jit::Binding;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, Read, Write},
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    },
    thread,
    time::{Duration, Instant},
};

pub struct ProcessAdapter {
    pub builder: Option<PathBuf>,
    pub pdd: PathBuf,
    pub repo_root: Option<PathBuf>,
    /// Optional explicit per-adapter subprocess timeout (avoids mutating process-global env
    /// in concurrent tests) (P2-3).
    pub timeout: Option<Duration>,
}

impl ProcessAdapter {
    fn effective_timeout(&self) -> Duration {
        self.timeout.unwrap_or_else(process_timeout)
    }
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

fn validate_target_invokes(invokes: &Value) -> io::Result<()> {
    let Some(arr) = invokes.as_array() else {
        return Err(io::Error::other("target invokes must be an array"));
    };
    for item in arr {
        let valid = if let Some(pair) = item.as_array() {
            pair.len() == 2
                && pair[0]
                    .as_str()
                    .is_some_and(|p| safe(p) && p.ends_with(".prompt.md"))
                && pair[1].as_str().is_some_and(|o| !o.trim().is_empty())
        } else if let Some(map) = item.as_object() {
            map.keys().all(|k| matches!(k.as_str(), "prompt" | "op"))
                && map
                    .get("prompt")
                    .and_then(Value::as_str)
                    .is_some_and(|p| safe(p) && p.ends_with(".prompt.md"))
                && map
                    .get("op")
                    .and_then(Value::as_str)
                    .is_some_and(|o| !o.trim().is_empty())
        } else {
            false
        };
        if !valid {
            return Err(io::Error::other(
                "target invokes entries must be [prompt, op] or {prompt, op}",
            ));
        }
    }
    Ok(())
}

/// Validate complete target field types consistently before parsing or comparing bindings (P2-1).
pub fn validate_target_entry_types(entry: &Value) -> io::Result<()> {
    if entry.is_string() {
        validate_command_spec(entry, false).map_err(io::Error::other)?;
        return Ok(());
    }
    if entry.is_array() {
        validate_command_spec(entry, false).map_err(io::Error::other)?;
        return Ok(());
    }
    let Some(obj) = entry.as_object() else {
        return Err(io::Error::other(
            "pdd.json target entry must be an object, array, or string",
        ));
    };
    const ALLOWED_KEYS: &[&str] = &[
        "kind",
        "build",
        "start",
        "command",
        "inputs",
        "env",
        "url",
        "ready",
        "ready_timeout_ms",
        "headers",
        "tool",
        "ports",
        "timeout_ms",
        "unowned",
        "interpret_only",
        "invokes",
        "seed",
        "setup",
        "fixed_time",
        "statements",
        "actions",
        "errors",
    ];
    for key in obj.keys() {
        if !ALLOWED_KEYS.contains(&key.as_str()) {
            return Err(io::Error::other(format!(
                "pdd.json target entry contains unsupported key: {key}"
            )));
        }
    }
    if let Some(kind) = obj.get("kind") {
        let Some(k) = kind.as_str() else {
            return Err(io::Error::other("target kind must be a string"));
        };
        if !matches!(k, "cli" | "http" | "mcp" | "door" | "interpret-only") {
            return Err(io::Error::other(format!("unsupported target kind: {k}")));
        }
    }
    if let Some(build) = obj.get("build") {
        if !build.is_null() && !build.as_array().is_some_and(Vec::is_empty) {
            validate_command_spec(build, false).map_err(io::Error::other)?;
        }
    }
    let start_spec = obj
        .get("start")
        .map(|v| validate_command_spec(v, false).map_err(io::Error::other))
        .transpose()?;
    let cmd_spec = obj
        .get("command")
        .map(|v| validate_command_spec(v, false).map_err(io::Error::other))
        .transpose()?;
    if let (Some(s), Some(c)) = (start_spec.as_ref(), cmd_spec.as_ref()) {
        if s != c {
            return Err(io::Error::other(
                "pdd.json target entry cannot define conflicting start and command values",
            ));
        }
    }
    if let Some(inputs) = obj.get("inputs") {
        let Some(arr) = inputs.as_array() else {
            return Err(io::Error::other("target inputs must be an array of paths"));
        };
        for item in arr {
            let Some(path) = item.as_str() else {
                return Err(io::Error::other("target inputs must contain only strings"));
            };
            if !safe(path) || is_secret_path(path) {
                return Err(io::Error::other("unsafe target input"));
            }
        }
    }
    if let Some(env_val) = obj.get("env") {
        let Some(arr) = env_val.as_array() else {
            return Err(io::Error::other("target env must be an array of strings"));
        };
        for item in arr {
            if !item.as_str().is_some_and(|s| !s.is_empty()) {
                return Err(io::Error::other(
                    "target env must contain only non-empty strings",
                ));
            }
        }
    }
    for bool_key in ["unowned", "interpret_only"] {
        if let Some(v) = obj.get(bool_key) {
            if !v.is_boolean() {
                return Err(io::Error::other(format!(
                    "target {bool_key} must be a boolean"
                )));
            }
        }
    }
    for str_key in ["url", "tool"] {
        if let Some(v) = obj.get(str_key) {
            if !v.as_str().is_some_and(|s| !s.is_empty()) {
                return Err(io::Error::other(format!(
                    "target {str_key} must be a non-empty string"
                )));
            }
        }
    }
    if let Some(ready) = obj.get("ready") {
        if !ready.is_string() && !ready.is_object() {
            return Err(io::Error::other("target ready must be a string or object"));
        }
    }
    for ms_key in ["ready_timeout_ms", "timeout_ms"] {
        if let Some(v) = obj.get(ms_key) {
            if !v.as_u64().is_some_and(|n| n > 0) {
                return Err(io::Error::other(format!(
                    "target {ms_key} must be a positive integer"
                )));
            }
        }
    }
    if let Some(headers) = obj.get("headers") {
        let Some(map) = headers.as_object() else {
            return Err(io::Error::other("target headers must be an object"));
        };
        if !map.values().all(Value::is_string) {
            return Err(io::Error::other("target headers values must be strings"));
        }
    }
    if let Some(ports) = obj.get("ports") {
        let Some(arr) = ports.as_array() else {
            return Err(io::Error::other("target ports must be an array"));
        };
        if !arr
            .iter()
            .all(|v| v.as_u64().is_some_and(|p| (1..=65535).contains(&p)))
        {
            return Err(io::Error::other(
                "target ports must contain valid TCP port numbers",
            ));
        }
    }
    if let Some(invokes) = obj.get("invokes") {
        validate_target_invokes(invokes)?;
    }
    for str_key in ["seed", "fixed_time"] {
        if let Some(v) = obj.get(str_key) {
            let Some(s) = v.as_str() else {
                return Err(io::Error::other(format!(
                    "target {str_key} must be a string"
                )));
            };
            if s.bytes().any(|b| b < 0x20 || b == 0x7f) {
                return Err(io::Error::other(format!(
                    "target {str_key} contains control characters"
                )));
            }
            if str_key == "fixed_time" {
                let probe = super::door::DoorSetup {
                    fixed_time: Some(s.to_owned()),
                    ..Default::default()
                };
                super::door::validate_door_setup(&probe, None)?;
            }
        }
    }
    for list_key in ["actions", "errors"] {
        if let Some(v) = obj.get(list_key) {
            let Some(arr) = v.as_array() else {
                return Err(io::Error::other(format!(
                    "target {list_key} must be an array of strings"
                )));
            };
            if !arr
                .iter()
                .all(|item| item.as_str().is_some_and(|s| !s.trim().is_empty()))
            {
                return Err(io::Error::other(format!(
                    "target {list_key} must contain only non-empty strings"
                )));
            }
        }
    }
    if let Some(statements) = obj.get("statements") {
        let Some(map) = statements.as_object() else {
            return Err(io::Error::other("target statements must be an object"));
        };
        if !map.values().all(Value::is_string) {
            return Err(io::Error::other("target statements values must be strings"));
        }
    }
    if let Some(setup) = obj.get("setup") {
        if !setup.is_object() {
            return Err(io::Error::other("target setup must be an object"));
        }
        let parsed: super::door::DoorSetup = serde_json::from_value(setup.clone())
            .map_err(|_| io::Error::other("target setup has invalid schema"))?;
        super::door::validate_door_setup(&parsed, None)?;
    }
    Ok(())
}

pub fn parse_binding(target: &Value) -> io::Result<Binding> {
    validate_target_entry_types(target)?;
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
    let env = match target.get("env") {
        None => vec![],
        Some(v) => serde_json::from_value(v.clone())?,
    };
    Ok(Binding {
        kind: target
            .get("kind")
            .and_then(Value::as_str)
            .unwrap_or("cli")
            .into(),
        start: start_argv,
        build: target
            .get("build")
            .filter(|v| !v.is_null() && !v.as_array().is_some_and(Vec::is_empty))
            .map(command)
            .transpose()?
            .unwrap_or_default(),
        env,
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
const MAX_SUBPROCESS_OUTPUT_BYTES: usize = 16 * 1024 * 1024;
const MAX_SUBPROCESS_STDERR_BYTES: usize = 256 * 1024;
const MAX_HOSTED_REQUEST_BYTES: usize = 256 * 1024;

fn process_timeout() -> Duration {
    std::env::var("PDD_JIT_PROCESS_TIMEOUT_SECS")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
        .map(|s| Duration::from_secs(s.clamp(1, 3600)))
        .unwrap_or_else(|| Duration::from_secs(DEFAULT_PROCESS_TIMEOUT_SECS))
}

#[cfg(target_os = "linux")]
fn collect_linux_tree_pids(root_pid: libc::pid_t, root_pgid: libc::pid_t) -> Vec<libc::pid_t> {
    let mut parent_of: BTreeMap<libc::pid_t, (libc::pid_t, libc::pid_t)> = BTreeMap::new();
    let Ok(entries) = fs::read_dir("/proc") else {
        return Vec::new();
    };
    for entry in entries.flatten() {
        let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
            continue;
        };
        let Ok(pid) = name.parse::<libc::pid_t>() else {
            continue;
        };
        let Ok(stat) = fs::read_to_string(entry.path().join("stat")) else {
            continue;
        };
        let Some(rparen) = stat.rfind(')') else {
            continue;
        };
        let fields: Vec<&str> = stat[rparen + 1..].split_whitespace().collect();
        // fields[0]=state, fields[1]=ppid, fields[2]=pgrp
        if fields.len() >= 3 {
            if let (Ok(ppid), Ok(pgrp)) = (
                fields[1].parse::<libc::pid_t>(),
                fields[2].parse::<libc::pid_t>(),
            ) {
                parent_of.insert(pid, (ppid, pgrp));
            }
        }
    }
    let mut matched = BTreeSet::new();
    if root_pid > 0 {
        matched.insert(root_pid);
    }
    for (&pid, &(_, pgrp)) in &parent_of {
        if root_pgid > 0 && pgrp == root_pgid {
            matched.insert(pid);
        }
    }
    loop {
        let mut added = false;
        for (&pid, &(ppid, _)) in &parent_of {
            if matched.contains(&ppid) && matched.insert(pid) {
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    matched.into_iter().collect()
}

#[cfg(unix)]
fn terminate_unix_process_tree(root_pid: libc::pid_t, root_pgid: libc::pid_t) {
    // Freeze and sweep both the process group AND any descendants that moved out of the
    // original process group (P1-4).
    #[cfg(target_os = "linux")]
    {
        if root_pgid > 0 {
            unsafe {
                libc::kill(-root_pgid, libc::SIGSTOP);
            }
        }
        let first = collect_linux_tree_pids(root_pid, root_pgid);
        for &pid in &first {
            if pid > 1 {
                unsafe {
                    libc::kill(pid, libc::SIGSTOP);
                }
            }
        }
        let second = collect_linux_tree_pids(root_pid, root_pgid);
        let mut all = BTreeSet::new();
        all.extend(first);
        all.extend(second);
        if root_pgid > 0 {
            unsafe {
                libc::kill(-root_pgid, libc::SIGKILL);
            }
        }
        for pid in all {
            if pid > 1 {
                unsafe {
                    libc::kill(pid, libc::SIGKILL);
                }
            }
        }
    }
    #[cfg(target_os = "macos")]
    {
        extern "C" {
            fn proc_listchildpids(
                ppid: libc::pid_t,
                buffer: *mut libc::c_void,
                buffersize: libc::c_int,
            ) -> libc::c_int;
        }
        let collect_macos_tree = |seed: libc::pid_t| -> Vec<libc::pid_t> {
            let mut visited = BTreeSet::new();
            let mut queue = std::collections::VecDeque::new();
            if seed > 1 {
                visited.insert(seed);
                queue.push_back(seed);
            }
            while let Some(ppid) = queue.pop_front() {
                let mut cap = 64usize;
                loop {
                    let mut buf: Vec<libc::pid_t> = vec![0; cap];
                    let bytes = (cap * std::mem::size_of::<libc::pid_t>()) as libc::c_int;
                    let nbytes = unsafe {
                        proc_listchildpids(ppid, buf.as_mut_ptr() as *mut libc::c_void, bytes)
                    };
                    if nbytes <= 0 {
                        break;
                    }
                    let count = (nbytes as usize) / std::mem::size_of::<libc::pid_t>();
                    if count >= cap && cap < 4096 {
                        cap *= 2;
                        continue;
                    }
                    for &child_pid in &buf[..count.min(buf.len())] {
                        if child_pid > 1 && visited.insert(child_pid) {
                            queue.push_back(child_pid);
                        }
                    }
                    break;
                }
            }
            visited.into_iter().collect()
        };
        if root_pgid > 0 {
            unsafe {
                libc::kill(-root_pgid, libc::SIGSTOP);
            }
        }
        let first = collect_macos_tree(root_pid);
        for &pid in &first {
            if pid > 1 {
                unsafe {
                    libc::kill(pid, libc::SIGSTOP);
                }
            }
        }
        let second = collect_macos_tree(root_pid);
        let mut all = BTreeSet::new();
        all.extend(first);
        all.extend(second);
        if root_pgid > 0 {
            unsafe {
                libc::kill(-root_pgid, libc::SIGKILL);
            }
        }
        for pid in all {
            if pid > 1 {
                unsafe {
                    libc::kill(pid, libc::SIGKILL);
                }
            }
        }
    }
    #[cfg(all(unix, not(any(target_os = "linux", target_os = "macos"))))]
    {
        if root_pgid > 0 {
            unsafe {
                libc::kill(-root_pgid, libc::SIGKILL);
            }
        }
        if root_pid > 1 {
            unsafe {
                libc::kill(root_pid, libc::SIGKILL);
            }
        }
    }
}

#[cfg(unix)]
struct ProcessTreeGuard {
    pid: libc::pid_t,
    pgid: libc::pid_t,
}

#[cfg(unix)]
impl Drop for ProcessTreeGuard {
    fn drop(&mut self) {
        terminate_unix_process_tree(self.pid, self.pgid);
    }
}

#[cfg(windows)]
mod win_job {
    use std::{io, os::windows::io::AsRawHandle};

    type Handle = *mut core::ffi::c_void;
    pub(super) const CREATE_SUSPENDED: u32 = 0x0000_0004;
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
        fn TerminateProcess(process: Handle, exit_code: u32) -> i32;
        fn CloseHandle(handle: Handle) -> i32;
    }

    #[link(name = "ntdll")]
    extern "system" {
        fn NtResumeProcess(process: Handle) -> i32;
    }

    pub(super) struct ProcessTreeGuard {
        job: Handle,
    }

    impl ProcessTreeGuard {
        /// Attach a `CREATE_SUSPENDED` child to a `KILL_ON_JOB_CLOSE` Job Object BEFORE
        /// resuming it, checking every Win32 error and terminating the child on failure (P1-4).
        pub(super) fn attach_and_resume(child: &mut std::process::Child) -> io::Result<Self> {
            let proc_handle = child.as_raw_handle();
            let job = unsafe { CreateJobObjectW(core::ptr::null_mut(), core::ptr::null()) };
            if job.is_null() {
                let err = io::Error::last_os_error();
                unsafe {
                    let _ = TerminateProcess(proc_handle, 1);
                }
                let _ = child.wait();
                return Err(err);
            }
            let mut info: JobObjectExtendedLimitInformation = unsafe { core::mem::zeroed() };
            info.basic_limit_information.limit_flags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
            let set_ok = unsafe {
                SetInformationJobObject(
                    job,
                    JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
                    &info as *const _ as *const core::ffi::c_void,
                    core::mem::size_of::<JobObjectExtendedLimitInformation>() as u32,
                )
            };
            if set_ok == 0 {
                let err = io::Error::last_os_error();
                unsafe {
                    let _ = TerminateProcess(proc_handle, 1);
                    let _ = CloseHandle(job);
                }
                let _ = child.wait();
                return Err(err);
            }
            let assign_ok = unsafe { AssignProcessToJobObject(job, proc_handle) };
            if assign_ok == 0 {
                let err = io::Error::last_os_error();
                unsafe {
                    let _ = TerminateProcess(proc_handle, 1);
                    let _ = CloseHandle(job);
                }
                let _ = child.wait();
                return Err(err);
            }
            let resume_rc = unsafe { NtResumeProcess(proc_handle) };
            if resume_rc < 0 {
                unsafe {
                    let _ = TerminateProcess(proc_handle, 1);
                    let _ = CloseHandle(job);
                }
                let _ = child.wait();
                return Err(io::Error::other(format!(
                    "failed to resume suspended child process (NTSTATUS {resume_rc:#x})"
                )));
            }
            Ok(Self { job })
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
    {
        let pid = child.id() as libc::pid_t;
        terminate_unix_process_tree(pid, pid);
    }
    let _ = child.kill();
    let _ = child.wait();
}

#[derive(Debug)]
struct RunOutput {
    status: ExitStatus,
    stdout: Vec<u8>,
}

/// Run a subprocess with process-tree containment, streaming in-memory bounded stdout/stderr
/// (zero unbounded temp-file disk consumption), timeout, and cancellation (P1-4, P1-5).
fn run_capturing(
    cmd: &mut Command,
    root: &Path,
    input: &[u8],
    timeout: Duration,
    cancel: &dyn Fn() -> bool,
) -> io::Result<RunOutput> {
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
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        cmd.creation_flags(win_job::CREATE_SUSPENDED);
    }
    let has_input = !input.is_empty();
    let mut child = cmd
        .current_dir(root)
        .stdin(if has_input {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;

    #[cfg(unix)]
    let _tree_guard = ProcessTreeGuard {
        pid: child.id() as libc::pid_t,
        pgid: child.id() as libc::pid_t,
    };
    #[cfg(windows)]
    let _tree_guard = win_job::ProcessTreeGuard::attach_and_resume(&mut child)?;

    #[cfg(unix)]
    let root_pid = child.id() as libc::pid_t;
    let (stdin_tx, stdin_rx) = std::sync::mpsc::sync_channel::<()>(1);
    if has_input {
        let mut child_stdin = child.stdin.take();
        let data = input.to_vec();
        thread::spawn(move || {
            if let Some(mut s) = child_stdin.take() {
                let _ = s.write_all(&data);
            }
            let _ = stdin_tx.send(());
        });
    } else {
        let _ = stdin_tx.send(());
    }

    let stdout_exceeded = Arc::new(AtomicBool::new(false));
    let exceeded_flag = Arc::clone(&stdout_exceeded);
    let child_stdout = child.stdout.take();
    let (stdout_tx, stdout_rx) = std::sync::mpsc::sync_channel::<io::Result<Vec<u8>>>(1);
    thread::spawn(move || {
        let res = (|| -> io::Result<Vec<u8>> {
            let mut out = Vec::new();
            let Some(mut pipe) = child_stdout else {
                return Ok(out);
            };
            let mut buf = [0u8; 8192];
            loop {
                match pipe.read(&mut buf) {
                    Ok(0) => break,
                    Ok(n) => {
                        if out.len().saturating_add(n) > MAX_SUBPROCESS_OUTPUT_BYTES {
                            exceeded_flag.store(true, Ordering::Release);
                            break;
                        }
                        out.extend_from_slice(&buf[..n]);
                    }
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e),
                }
            }
            Ok(out)
        })();
        let _ = stdout_tx.send(res);
    });

    let stderr_exceeded = Arc::new(AtomicBool::new(false));
    let stderr_flag = Arc::clone(&stderr_exceeded);
    let child_stderr = child.stderr.take();
    let (stderr_tx, stderr_rx) = std::sync::mpsc::sync_channel::<()>(1);
    thread::spawn(move || {
        if let Some(mut pipe) = child_stderr {
            let mut buf = [0u8; 8192];
            let mut total = 0usize;
            loop {
                match pipe.read(&mut buf) {
                    Ok(0) => break,
                    Ok(n) => {
                        total = total.saturating_add(n);
                        if total > MAX_SUBPROCESS_STDERR_BYTES {
                            stderr_flag.store(true, Ordering::Release);
                            break;
                        }
                        let _ = io::stderr().write_all(&buf[..n]);
                    }
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                    Err(_) => break,
                }
            }
        }
        let _ = stderr_tx.send(());
    });

    let deadline = Instant::now() + timeout;
    let drain_briefly = |rx_out: &std::sync::mpsc::Receiver<io::Result<Vec<u8>>>,
                         rx_err: &std::sync::mpsc::Receiver<()>,
                         rx_in: &std::sync::mpsc::Receiver<()>| {
        let brief = Instant::now() + Duration::from_millis(150);
        let _ = rx_out.recv_timeout(brief.saturating_duration_since(Instant::now()));
        let _ = rx_err.recv_timeout(brief.saturating_duration_since(Instant::now()));
        let _ = rx_in.recv_timeout(brief.saturating_duration_since(Instant::now()));
    };
    let status = loop {
        if cancel() {
            kill_child_tree(&mut child);
            drop(_tree_guard);
            drain_briefly(&stdout_rx, &stderr_rx, &stdin_rx);
            return Err(io::Error::other("conflict"));
        }
        if stdout_exceeded.load(Ordering::Acquire) || stderr_exceeded.load(Ordering::Acquire) {
            kill_child_tree(&mut child);
            drop(_tree_guard);
            drain_briefly(&stdout_rx, &stderr_rx, &stdin_rx);
            return Err(io::Error::other("subprocess output exceeded limit"));
        }
        if Instant::now() >= deadline {
            kill_child_tree(&mut child);
            drop(_tree_guard);
            drain_briefly(&stdout_rx, &stderr_rx, &stdin_rx);
            return Err(io::Error::other("process timed out"));
        }
        if let Some(st) = child.try_wait()? {
            break st;
        }
        thread::sleep(Duration::from_millis(15));
    };
    // Drop `_tree_guard` BEFORE draining pipes so any lingering descendants that inherited
    // stdout/stderr descriptors are terminated immediately (P1-9).
    drop(_tree_guard);

    // Wait for pipe EOF strictly within the overall `deadline` and `cancel` budget; NEVER block
    // unboundedly on `.join()` if an escaped descendant retained a pipe descriptor (P1-9).
    let bytes = loop {
        if cancel() {
            #[cfg(unix)]
            terminate_unix_process_tree(root_pid, root_pid);
            return Err(io::Error::other("conflict"));
        }
        if stdout_exceeded.load(Ordering::Acquire) || stderr_exceeded.load(Ordering::Acquire) {
            #[cfg(unix)]
            terminate_unix_process_tree(root_pid, root_pid);
            return Err(io::Error::other("subprocess output exceeded limit"));
        }
        let rem = deadline.saturating_duration_since(Instant::now());
        if rem.is_zero() {
            #[cfg(unix)]
            terminate_unix_process_tree(root_pid, root_pid);
            return Err(io::Error::other("process timed out"));
        }
        match stdout_rx.recv_timeout(rem.min(Duration::from_millis(25))) {
            Ok(res) => break res?,
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => continue,
            Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                return Err(io::Error::other("stdout reader thread panicked"));
            }
        }
    };
    loop {
        if cancel() {
            #[cfg(unix)]
            terminate_unix_process_tree(root_pid, root_pid);
            return Err(io::Error::other("conflict"));
        }
        let rem = deadline.saturating_duration_since(Instant::now());
        if rem.is_zero() {
            #[cfg(unix)]
            terminate_unix_process_tree(root_pid, root_pid);
            return Err(io::Error::other("process timed out"));
        }
        match stderr_rx.recv_timeout(rem.min(Duration::from_millis(25))) {
            Ok(()) | Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => break,
            Err(std::sync::mpsc::RecvTimeoutError::Timeout) => continue,
        }
    }
    let _ = stdin_rx.recv_timeout(
        deadline
            .saturating_duration_since(Instant::now())
            .min(Duration::from_millis(100)),
    );
    if stdout_exceeded.load(Ordering::Acquire) || stderr_exceeded.load(Ordering::Acquire) {
        return Err(io::Error::other("subprocess output exceeded limit"));
    }
    Ok(RunOutput {
        status,
        stdout: bytes,
    })
}

fn run_with_timeout(
    cmd: &mut Command,
    root: &Path,
    input: &[u8],
    timeout: Duration,
    cancel: &dyn Fn() -> bool,
) -> io::Result<Vec<u8>> {
    let out = run_capturing(cmd, root, input, timeout, cancel)?;
    if !out.status.success() {
        return Err(io::Error::other(format!("command failed ({})", out.status)));
    }
    Ok(out.stdout)
}

/// Execute a command with an explicit wall-clock deadline and full process-tree cleanup on
/// timeout or exit (used for Git cleanliness checks and synchronous consumer bookkeeping) (P1-10).
pub fn run_bounded_status(cmd: &mut Command, timeout: Duration) -> io::Result<ExitStatus> {
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        cmd.creation_flags(win_job::CREATE_SUSPENDED);
    }
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()?;
    #[cfg(unix)]
    let _tree_guard = ProcessTreeGuard {
        pid: child.id() as libc::pid_t,
        pgid: child.id() as libc::pid_t,
    };
    #[cfg(windows)]
    let _tree_guard = win_job::ProcessTreeGuard::attach_and_resume(&mut child)?;
    let deadline = Instant::now() + timeout;
    loop {
        if let Some(st) = child.try_wait()? {
            return Ok(st);
        }
        if Instant::now() >= deadline {
            kill_child_tree(&mut child);
            return Err(io::Error::other("process timed out"));
        }
        thread::sleep(Duration::from_millis(15));
    }
}

const MAX_ANSWER_FILE_BYTES: u64 = 4 * 1024 * 1024;
const ANSWERS_MANIFEST_NAME: &str = ".pdd-answers-manifest.json";

#[derive(Debug, Serialize, Deserialize)]
struct AnswersManifest {
    owner: String,
    #[serde(default)]
    service_id: String,
    expected_stories: BTreeSet<String>,
    story_hashes: BTreeMap<String, String>,
    files: BTreeMap<String, String>,
}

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

/// Validate that an answer cache record read from `.pdd/cache/test` is a genuine JSON object
/// bound to the expected Stories or scenarios (P1-2), never an arbitrary workspace-planted blob.
fn is_valid_answer_cache_record(
    val: &Value,
    expected_stories: &BTreeSet<String>,
    expected_scenarios: &BTreeSet<String>,
) -> bool {
    let Some(obj) = val.as_object() else {
        return false;
    };
    if let Some(story) = obj.get("story").and_then(Value::as_str) {
        if !expected_stories.contains(story) {
            return false;
        }
        return obj.get("status").is_some()
            || obj.get("passed").is_some()
            || obj.get("fingerprint").is_some()
            || obj.get("result").is_some();
    }
    if let Some(scenario) = obj.get("scenario").and_then(Value::as_str) {
        if !expected_scenarios.contains(scenario) {
            return false;
        }
        return obj.get("status").is_some()
            || obj.get("passed").is_some()
            || obj.get("fingerprint").is_some()
            || obj.get("result").is_some();
    }
    false
}

/// Stage authenticated entries from persistent `answers` (outside `copy`) into `copy/.pdd/cache/test`
/// ONLY when they match the signed manifest for `(owner, expected_stories, story_hashes)` (P1-2).
fn stage_verified_answers(
    answers_dir: &Path,
    copy: &Path,
    cache_rel: &Path,
    owner: &str,
    expected_stories: &BTreeSet<String>,
    story_hashes: &BTreeMap<String, String>,
) -> io::Result<()> {
    ensure_no_symlinks_under(copy, cache_rel)?;
    let manifest_path = answers_dir.join(ANSWERS_MANIFEST_NAME);
    let Some(manifest) = read::<AnswersManifest>(&manifest_path)? else {
        return Ok(());
    };
    let current_service_id = pdd_core::code_jit::jit_interpreter_service_identity();
    if manifest.owner != owner
        || manifest.service_id != current_service_id
        || &manifest.expected_stories != expected_stories
        || &manifest.story_hashes != story_hashes
    {
        return Ok(());
    }
    create_dir_all_no_symlinks(copy, cache_rel)?;
    let dst_dir = copy.join(cache_rel);
    for (name, expected_sha) in &manifest.files {
        if name.contains('/')
            || name.contains('\\')
            || name.starts_with('.')
            || !name.ends_with(".json")
        {
            continue;
        }
        let src = answers_dir.join(name);
        let Ok(bytes) = read_regular_nofollow(&src, MAX_ANSWER_FILE_BYTES) else {
            continue;
        };
        if hash(&bytes) != *expected_sha {
            continue;
        }
        let dst = dst_dir.join(name);
        if let Ok(dst_meta) = fs::symlink_metadata(&dst) {
            if dst_meta.file_type().is_symlink() || !dst_meta.is_file() {
                return Err(io::Error::other(
                    "unsafe symlink at answer cache destination",
                ));
            }
        }
        let mut tmp = tempfile::Builder::new()
            .prefix(".pdd-ans-")
            .tempfile_in(&dst_dir)?;
        tmp.write_all(&bytes)?;
        tmp.as_file().sync_all()?;
        tmp.persist(&dst).map_err(|err| err.error)?;
    }
    Ok(())
}

/// Admit validated Prompt Interpreter answer cache entries into persistent `answers` (outside `copy`)
/// ONLY AFTER `pdd test` report validation succeeds with `interpreter.exit_code == 0` and complete
/// Story coverage, recording a SHA-256 manifest bound to `(owner, expected_stories, story_hashes)` (P1-2).
fn admit_verified_answers(
    copy: &Path,
    cache_rel: &Path,
    answers_dir: &Path,
    owner: &str,
    expected_stories: &BTreeSet<String>,
    expected_scenarios: &BTreeSet<String>,
    story_hashes: &BTreeMap<String, String>,
) -> io::Result<()> {
    ensure_no_symlinks_under(copy, cache_rel)?;
    let src_dir = copy.join(cache_rel);
    let meta = match fs::symlink_metadata(&src_dir) {
        Ok(m) => m,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e),
    };
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(io::Error::other("unsafe symlink in answer cache source"));
    }
    fs::create_dir_all(answers_dir)?;
    if fs::symlink_metadata(answers_dir)?.file_type().is_symlink() {
        return Err(io::Error::other(
            "unsafe symlink in answer cache destination",
        ));
    }
    let mut admitted_files = BTreeMap::new();
    for entry in fs::read_dir(&src_dir)? {
        let entry = entry?;
        let ty = entry.file_type()?;
        if ty.is_symlink() {
            return Err(io::Error::other("symlink rejected inside answer cache"));
        }
        if !ty.is_file() {
            continue;
        }
        let Some(name) = entry.file_name().to_str().map(str::to_owned) else {
            continue;
        };
        if name.starts_with('.') || !name.ends_with(".json") {
            continue;
        }
        let bytes = read_regular_nofollow(&entry.path(), MAX_ANSWER_FILE_BYTES)?;
        let Ok(val) = serde_json::from_slice::<Value>(&bytes) else {
            continue;
        };
        if !is_valid_answer_cache_record(&val, expected_stories, expected_scenarios) {
            continue;
        }
        let dst = answers_dir.join(&name);
        if let Ok(dst_meta) = fs::symlink_metadata(&dst) {
            if dst_meta.file_type().is_symlink() || !dst_meta.is_file() {
                return Err(io::Error::other(
                    "unsafe symlink at answer cache destination",
                ));
            }
        }
        let mut tmp = tempfile::Builder::new()
            .prefix(".pdd-ans-")
            .tempfile_in(answers_dir)?;
        tmp.write_all(&bytes)?;
        tmp.as_file().sync_all()?;
        tmp.persist(&dst).map_err(|err| err.error)?;
        admitted_files.insert(name, hash(&bytes));
    }
    if !admitted_files.is_empty() {
        save(
            &answers_dir.join(ANSWERS_MANIFEST_NAME),
            &AnswersManifest {
                owner: owner.to_owned(),
                service_id: pdd_core::code_jit::jit_interpreter_service_identity(),
                expected_stories: expected_stories.clone(),
                story_hashes: story_hashes.clone(),
                files: admitted_files,
            },
        )?;
    }
    Ok(())
}

/// Conservative allowlist for files serialized into hosted inference `context_snippets` /
/// `existing`: ONLY source code, build manifests, `pdd.json`, prompts, and contracts — NEVER
/// ordinary application configuration/data files (`appsettings.json`, `auth.json`, `.dev.vars`,
/// `application_default_credentials.json`).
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
    let lower = text.to_ascii_lowercase();
    text.contains("-----BEGIN ")
        || text.contains("PRIVATE KEY")
        || text.contains("AKIA")
        || text.contains("ASIA")
        || text.contains("ghp_")
        || text.contains("gho_")
        || text.contains("github_pat_")
        || text.contains("sk-ant-")
        || text.contains("sk-proj-")
        || text.contains("sk-live-")
        || text.contains("sk_live_")
        || text.contains("AIza")
        || text.contains("xoxb-")
        || text.contains("xoxp-")
        || text.contains("Bearer eyJ")
        || lower.contains("aws_secret_access_key")
        || lower.contains("openai_api_key=")
        || lower.contains("anthropic_api_key=")
        || lower.contains("authorization: basic ")
}

fn value_contains_inline_secret(v: &Value) -> bool {
    match v {
        Value::String(s) => contains_inline_secret_marker(s),
        Value::Array(arr) => arr.iter().any(value_contains_inline_secret),
        Value::Object(map) => map
            .iter()
            .any(|(k, val)| contains_inline_secret_marker(k) || value_contains_inline_secret(val)),
        _ => false,
    }
}

/// Single outbound-data policy applied to the ENTIRE serialized hosted inference request
/// (`owner`, `prompt`, `prompt_diff`, `existing`, and `project_context`) (P0-4).
/// Rejects any protected secret material, non-allowlisted `existing` paths, or oversized payloads.
pub(crate) fn validate_hosted_request_payload(req_val: &Value, raw_json: &str) -> io::Result<()> {
    if raw_json.len() > MAX_HOSTED_REQUEST_BYTES {
        return Err(io::Error::other(format!(
            "hosted request exceeds maximum allowed size ({} > {} bytes)",
            raw_json.len(),
            MAX_HOSTED_REQUEST_BYTES
        )));
    }
    if let Some(existing) = req_val.get("existing").and_then(Value::as_object) {
        for path in existing.keys() {
            if !is_hosted_context_snippet_file(path) {
                return Err(io::Error::other(format!(
                    "hosted request rejected: disallowed existing file path ({path})"
                )));
            }
        }
    }
    if value_contains_inline_secret(req_val) {
        return Err(io::Error::other(
            "hosted request rejected: protected secret material detected in outbound payload",
        ));
    }
    Ok(())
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

/// Snapshot all protected non-artifact workspace inputs inside `copy` before/after build
/// to prove build execution never mutated prompts, contracts, Stories, scenarios, `pdd.json`,
/// or source files (P1-1).
fn snapshot_protected_verify_inputs(copy: &Path) -> io::Result<BTreeMap<String, String>> {
    let mut files = BTreeMap::new();
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        let entries = match fs::read_dir(copy.join(&dir)) {
            Ok(e) => e,
            Err(e) if e.kind() == io::ErrorKind::NotFound && !dir.as_os_str().is_empty() => {
                continue
            }
            Err(e) => return Err(e),
        };
        for entry in entries {
            let entry = entry?;
            let rel = dir.join(entry.file_name());
            let Some(name) = rel.to_str() else { continue };
            let rel_slash = name.replace(std::path::MAIN_SEPARATOR, "/");
            if !safe(&rel_slash) || is_secret_path(&rel_slash) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_symlink() {
                return Err(io::Error::other(format!(
                    "unexpected symlink in verification copy: {rel_slash}"
                )));
            }
            if ty.is_dir() {
                if entry.file_name().to_str().is_some_and(artifact_dir) {
                    continue;
                }
                dirs.push(rel);
            } else if ty.is_file() && is_workspace_input(&rel_slash) {
                files.insert(rel_slash, hash(fs::read(entry.path())?));
            }
        }
    }
    Ok(files)
}

/// Platform-exact path resolution for a declared native start artifact (P1-6).
/// On Unix, ONLY the exact declared path `copy.join(rel)` is valid (never falling back to `.exe`).
/// On Windows, if `copy.join(rel)` exists it is validated directly; otherwise `{rel}.exe` is checked.
fn resolve_native_artifact_path(copy: &Path, rel: &str) -> Option<PathBuf> {
    let primary = copy.join(rel);
    #[cfg(not(windows))]
    {
        Some(primary)
    }
    #[cfg(windows)]
    {
        if primary.symlink_metadata().is_ok() || rel.to_ascii_lowercase().ends_with(".exe") {
            Some(primary)
        } else {
            Some(copy.join(format!("{rel}.exe")))
        }
    }
}

fn is_valid_native_executable(path: &Path) -> bool {
    let Ok(meta) = path.symlink_metadata() else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if (meta.permissions().mode() & 0o111) == 0 {
            return false;
        }
    }
    let Ok(mut f) = fs::File::open(path) else {
        return false;
    };
    let mut magic = [0u8; 4];
    if f.read_exact(&mut magic).is_err() {
        return false;
    }
    magic == [0x7f, b'E', b'L', b'F']
        || magic == [0xfe, 0xed, 0xfa, 0xce]
        || magic == [0xce, 0xfa, 0xed, 0xfe]
        || magic == [0xfe, 0xed, 0xfa, 0xcf]
        || magic == [0xcf, 0xfa, 0xed, 0xfe]
        || magic == [0xca, 0xfe, 0xba, 0xbe]
        || magic == [0xbe, 0xba, 0xfe, 0xca]
        || &magic[..2] == b"MZ"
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

/// Normalize a prompt reference from a scenario or `pdd.json` target relative to the project.
/// Strips any `#op` fragment and resolves caller-relative paths BEFORE root-relative paths.
fn normalize_prompt_ref(
    raw: &str,
    base_dir: Option<&str>,
    visible: &std::collections::HashSet<String>,
) -> Option<String> {
    let without_frag = raw.split('#').next().unwrap_or(raw);
    let trimmed = without_frag.trim().trim_start_matches("./");
    if trimmed.is_empty() || !trimmed.ends_with(".prompt.md") {
        return None;
    }
    if let Some(dir) = base_dir {
        if !trimmed.starts_with("prompts/") {
            let joined = pdd_infra::path::join_posix(dir, trimmed);
            if visible.contains(&joined) {
                return Some(joined);
            }
        }
    }
    if visible.contains(trimmed) {
        return Some(trimmed.to_owned());
    }
    let prefixed = format!("prompts/{trimmed}");
    if visible.contains(&prefixed) {
        return Some(prefixed);
    }
    safe(trimmed).then(|| trimmed.to_owned())
}

fn parse_simulation_adapter_prompt(
    val: &Value,
    visible: &std::collections::HashSet<String>,
) -> Option<String> {
    if let Some(raw) = val.as_str() {
        let s = raw.trim();
        let (head, rest) = s.split_once('(')?;
        if !matches!(head.trim(), "fake.prompt" | "http.prompt" | "port.prompt") {
            return None;
        }
        let inner = rest.trim().trim_end_matches(')').trim();
        let first = inner.split(',').next()?.trim().trim_matches(['"', '\'']);
        let prompt_part = first.split('#').next()?.trim();
        return normalize_prompt_ref(prompt_part, None, visible);
    }
    let obj = val.as_object()?;
    let action = obj
        .get("action")
        .or_else(|| obj.get("kind"))
        .and_then(Value::as_str)?
        .trim();
    if !matches!(action, "fake.prompt" | "http.prompt" | "port.prompt") {
        return None;
    }
    let raw_target = obj
        .get("target")
        .or_else(|| obj.get("target_prompt"))
        .or_else(|| obj.get("prompt"))
        .and_then(Value::as_str)?;
    let prompt_part = raw_target.split('#').next()?.trim();
    normalize_prompt_ref(prompt_part, None, visible)
}

fn collect_simulation_map_prompts(
    val: Option<&Value>,
    visible: &std::collections::HashSet<String>,
    prompts: &mut BTreeSet<String>,
) {
    match val {
        Some(Value::Object(map)) => {
            for v in map.values() {
                if let Some(p) = parse_simulation_adapter_prompt(v, visible) {
                    prompts.insert(p);
                }
            }
        }
        Some(Value::Array(arr)) => {
            for item in arr {
                let candidate = item.get("binding").unwrap_or(item);
                if let Some(p) = parse_simulation_adapter_prompt(candidate, visible) {
                    prompts.insert(p);
                }
            }
        }
        _ => {}
    }
}

fn extract_scenario_entry_prompts(
    case: &pdd_core::discovery::MatchedTest,
    visible: &std::collections::HashSet<String>,
) -> BTreeSet<String> {
    let mut prompts = pdd_core::verification_records::scenario_prompts(case);
    let Some(doc) = case.doc() else {
        return prompts;
    };
    for key in ["entry_path", "prompt"] {
        if let Some(p) = doc.get(key).and_then(Value::as_str) {
            if let Some(norm) = normalize_prompt_ref(p, None, visible) {
                prompts.insert(norm);
            }
        }
    }
    if let Some(eps) = doc.get("entry_paths").and_then(Value::as_array) {
        for ep in eps.iter().filter_map(Value::as_str) {
            if let Some(norm) = normalize_prompt_ref(ep, None, visible) {
                prompts.insert(norm);
            }
        }
    }
    if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
        for step in steps {
            for key in ["entry_path", "prompt"] {
                if let Some(p) = step.get(key).and_then(Value::as_str) {
                    if let Some(norm) = normalize_prompt_ref(p, None, visible) {
                        prompts.insert(norm);
                    }
                }
            }
            if let Some(eps) = step.get("entry_paths").and_then(Value::as_array) {
                for ep in eps.iter().filter_map(Value::as_str) {
                    if let Some(norm) = normalize_prompt_ref(ep, None, visible) {
                        prompts.insert(norm);
                    }
                }
            }
        }
    }
    prompts
}

fn extract_scenario_direct_prompts(
    case: &pdd_core::discovery::MatchedTest,
    visible: &std::collections::HashSet<String>,
) -> BTreeSet<String> {
    let mut prompts = extract_scenario_entry_prompts(case, visible);
    let Some(doc) = case.doc() else {
        return prompts;
    };
    collect_simulation_map_prompts(doc.get("simulation"), visible, &mut prompts);
    if let Some(steps) = doc.get("steps").and_then(Value::as_array) {
        for step in steps {
            collect_simulation_map_prompts(step.get("simulation"), visible, &mut prompts);
            collect_simulation_map_prompts(step.get("simulation_overrides"), visible, &mut prompts);
        }
    }
    prompts
}

fn prompt_glob_to_regex(pattern: &str) -> Option<regex::Regex> {
    let mut out = String::from("^");
    let chars: Vec<char> = pattern.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '*' {
            if chars.get(i + 1) == Some(&'*') {
                out.push_str(".*");
                i += 2;
            } else {
                out.push_str("[^/]*");
                i += 1;
            }
        } else {
            out.push_str(&regex::escape(&chars[i].to_string()));
            i += 1;
        }
    }
    out.push('$');
    regex::Regex::new(&out).ok()
}

struct PromptDependencyGraph {
    deps: BTreeMap<String, BTreeSet<String>>,
    malformed_prompts: Vec<(String, String)>,
}

/// Build the directed prompt dependency graph (`caller -> callees`) across Markdown prompt links,
/// `## Dependencies`, `## Calls`, parsed interface `calls`, and `pdd.json` `invokes` declarations.
/// Fails closed if `pdd.json` target bindings or any visible prompt file are unreadable on disk,
/// and returns any unparsable prompts alongside their raw text so the caller can fail closed if
/// they reference the proof scope.
fn build_prompt_dependency_graph(
    root: &Path,
    found: &pdd_core::discovery::DiscoveredProject,
) -> io::Result<PromptDependencyGraph> {
    let visible = found.visible_set();
    let mut deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut malformed_prompts: Vec<(String, String)> = Vec::new();
    for path in found.visible() {
        if !path.ends_with(".prompt.md") {
            continue;
        }
        let dir = pdd_infra::path::posix_dirname(path);
        match pdd_core::discovery::read_prompt(root, visible, path, found.workspace()) {
            Ok(pr) => {
                let entry = deps.entry(path.clone()).or_default();
                for target in pdd_core::discovery::prompt_markdown_targets(pr.text(), path, visible)
                {
                    if target.ends_with(".prompt.md") {
                        entry.insert(target);
                    }
                }
                for call in pdd_core::discovery::plain_prose_section_calls(pr.text(), path, visible)
                {
                    if call.target.ends_with(".prompt.md") {
                        entry.insert(call.target);
                    }
                }
                if let Some(calls) = pr
                    .interface_obj()
                    .and_then(|o| o.get("calls"))
                    .and_then(Value::as_array)
                {
                    for c in calls {
                        if let Some(t) = c.get("target").and_then(Value::as_str) {
                            if let Some(dep) = normalize_prompt_ref(t, Some(dir), visible) {
                                entry.insert(dep);
                            }
                        }
                    }
                }
                if pr.frontmatter_error().is_some()
                    || pr.refusal().is_some()
                    || pr.error().is_some_and(|e| e != "interface-missing")
                {
                    malformed_prompts.push((path.clone(), pr.text().to_owned()));
                }
            }
            Err(_) => {
                let text = fs::read_to_string(root.join(path)).map_err(|_| {
                    io::Error::other(format!("unreadable prompt in dependency graph: {path}"))
                })?;
                let entry = deps.entry(path.clone()).or_default();
                for target in pdd_core::discovery::prompt_markdown_targets(&text, path, visible) {
                    if target.ends_with(".prompt.md") {
                        entry.insert(target);
                    }
                }
                for call in pdd_core::discovery::plain_prose_section_calls(&text, path, visible) {
                    if call.target.ends_with(".prompt.md") {
                        entry.insert(call.target);
                    }
                }
                malformed_prompts.push((path.clone(), text));
            }
        }
    }
    let target_map = targets(root)?;
    for (caller_prompt, target_val) in target_map {
        if let Some(invokes) = target_val.get("invokes") {
            validate_target_invokes(invokes)?;
            let mut callees = Vec::new();
            for (callee_prompt, _op) in super::session::target_invokes(&target_val) {
                let Some(norm) = normalize_prompt_ref(&callee_prompt, None, visible) else {
                    return Err(io::Error::other(format!(
                        "pdd.json target invokes has invalid callee prompt: {callee_prompt}"
                    )));
                };
                callees.push(norm);
            }
            if caller_prompt.contains('*') {
                let is_catch_all = caller_prompt == "*";
                let re = if is_catch_all {
                    None
                } else {
                    Some(prompt_glob_to_regex(&caller_prompt).ok_or_else(|| {
                        io::Error::other(format!(
                            "pdd.json target with invokes has invalid glob key: {caller_prompt}"
                        ))
                    })?)
                };
                for p in found.visible() {
                    if !p.ends_with(".prompt.md") {
                        continue;
                    }
                    if is_catch_all || re.as_ref().is_some_and(|r| r.is_match(p)) {
                        deps.entry(p.clone())
                            .or_default()
                            .extend(callees.iter().cloned());
                    }
                }
            } else {
                let Some(caller_norm) = normalize_prompt_ref(&caller_prompt, None, visible) else {
                    return Err(io::Error::other(format!(
                        "pdd.json target with invokes has invalid prompt key: {caller_prompt}"
                    )));
                };
                deps.entry(caller_norm).or_default().extend(callees);
            }
        }
    }
    Ok(PromptDependencyGraph {
        deps,
        malformed_prompts,
    })
}

fn contains_on_path_boundary(haystack: &str, needle: &str) -> bool {
    if needle.is_empty() {
        return false;
    }
    let bytes = haystack.as_bytes();
    let mut start = 0usize;
    while let Some(rel) = haystack[start..].find(needle) {
        let idx = start + rel;
        let before_ok = idx == 0
            || (!bytes[idx - 1].is_ascii_alphanumeric()
                && !matches!(bytes[idx - 1], b'_' | b'-' | b'.'));
        let after_idx = idx + needle.len();
        let after_ok = after_idx == bytes.len()
            || (!bytes[after_idx].is_ascii_alphanumeric()
                && !matches!(bytes[after_idx], b'_' | b'-'));
        if before_ok && after_ok {
            return true;
        }
        start = idx + 1;
    }
    false
}

pub(crate) struct OwnerProofScope {
    pub direct_scenarios: BTreeSet<String>,
    pub expected_scenarios: BTreeSet<String>,
    pub expected_stories: BTreeSet<String>,
}

fn raw_mentions_any_prompt(raw: &str, prompts: &BTreeSet<String>) -> bool {
    prompts.iter().any(|p| {
        contains_on_path_boundary(raw, p)
            || p.strip_prefix("prompts/")
                .is_some_and(|short| contains_on_path_boundary(raw, short))
            || p.rsplit('/')
                .next()
                .is_some_and(|base| contains_on_path_boundary(raw, base))
    })
}

/// Collect all scenarios and Stories that reach `owner` directly OR transitively through
/// prompt links, `## Dependencies`, `## Calls`, interface calls, simulation bindings, or
/// `pdd.json` `invokes`. Also includes all sibling scenarios belonging to any reaching Story,
/// and fails closed on any malformed/unreadable prompt or scenario that references `owner`,
/// a transitive caller of `owner`, or a reaching Story.
pub(crate) fn collect_owner_reaching_proof_scope(
    root: &Path,
    found: &pdd_core::discovery::DiscoveredProject,
    owner: &str,
) -> io::Result<OwnerProofScope> {
    let PromptDependencyGraph {
        deps: prompt_deps,
        malformed_prompts,
    } = build_prompt_dependency_graph(root, found)?;
    let visible = found.visible_set();

    // Reverse closure: every prompt that can reach `owner` (including `owner` itself).
    let mut reverse_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (caller, callees) in &prompt_deps {
        for callee in callees {
            reverse_deps
                .entry(callee.clone())
                .or_default()
                .insert(caller.clone());
        }
    }
    let mut reaching_prompts = BTreeSet::from([owner.to_owned()]);
    let mut rev_q = std::collections::VecDeque::from([owner.to_owned()]);
    while let Some(cur) = rev_q.pop_front() {
        if let Some(callers) = reverse_deps.get(&cur) {
            for caller in callers {
                if reaching_prompts.insert(caller.clone()) {
                    rev_q.push_back(caller.clone());
                }
            }
        }
    }

    // Fail closed if any unparsable prompt is in `reaching_prompts` or mentions any reaching prompt
    // in its raw text (full path, `prompts/`-stripped path, or basename so same-dir relative links
    // like `x.prompt.md` or `./x.prompt.md` are never missed).
    for (path, raw) in &malformed_prompts {
        let mentions_reaching =
            reaching_prompts.contains(path) || raw_mentions_any_prompt(raw, &reaching_prompts);
        if mentions_reaching {
            return Err(io::Error::other(format!(
                "malformed prompt in proof scope: {path}"
            )));
        }
    }

    let mut direct_scenarios = BTreeSet::new();
    let mut expected_scenarios = BTreeSet::new();
    let mut expected_stories = BTreeSet::new();
    let mut malformed_cases: Vec<&pdd_core::discovery::MatchedTest> = Vec::new();
    for case in found.tests() {
        if case.doc().is_none() {
            malformed_cases.push(case);
            continue;
        }
        let entries = extract_scenario_entry_prompts(case, visible);
        if entries.contains(owner) {
            direct_scenarios.insert(case.path().to_owned());
        }
        let seeds = extract_scenario_direct_prompts(case, visible);
        if seeds.iter().any(|p| reaching_prompts.contains(p)) {
            expected_scenarios.insert(case.path().to_owned());
            expected_stories.extend(case.story_paths().iter().cloned());
        }
    }

    // Include ALL sibling scenarios that belong to any reaching Story so a multi-file Story
    // is never half-verified (fixed-point loop in case siblings belong to multiple Stories).
    loop {
        let mut added = false;
        for case in found.tests() {
            if expected_scenarios.contains(case.path()) {
                continue;
            }
            if case
                .story_paths()
                .iter()
                .any(|sp| expected_stories.contains(sp))
            {
                if case.doc().is_none() {
                    return Err(io::Error::other(format!(
                        "malformed scenario in proof scope: {}",
                        case.path()
                    )));
                }
                expected_scenarios.insert(case.path().to_owned());
                expected_stories.extend(case.story_paths().iter().cloned());
                added = true;
            }
        }
        if !added {
            break;
        }
    }

    // Fail closed if any malformed/unparseable scenario mentions a prompt reaching `owner`
    // (or belongs to a reaching Story, or cannot be read from disk).
    for case in malformed_cases {
        let touches_story = case
            .story_paths()
            .iter()
            .any(|sp| expected_stories.contains(sp));
        let raw = fs::read_to_string(root.join(case.path())).map_err(|_| {
            io::Error::other(format!(
                "unreadable scenario in proof scope: {}",
                case.path()
            ))
        })?;
        let mentions_prompt = raw_mentions_any_prompt(&raw, &reaching_prompts);
        if touches_story || mentions_prompt {
            return Err(io::Error::other(format!(
                "malformed scenario in proof scope: {}",
                case.path()
            )));
        }
    }

    Ok(OwnerProofScope {
        direct_scenarios,
        expected_scenarios,
        expected_stories,
    })
}

fn parity_cache_matches_exact_scope(
    raw: &str,
    expected_fp: &str,
    expected_scenarios: &BTreeSet<String>,
) -> bool {
    let Ok(val) = crate::compiled_test::exact_json::parse_exact_json(raw) else {
        return false;
    };
    if val
        .get("fingerprint")
        .and_then(crate::compiled_test::exact_json::ExactValue::as_str)
        != Some(expected_fp)
    {
        return false;
    }
    val.get("report")
        .and_then(|r| r.get("rows"))
        .and_then(crate::compiled_test::exact_json::ExactValue::as_array)
        .is_some_and(|rows| {
            let cached_tests: BTreeSet<String> = rows
                .iter()
                .filter_map(|r| {
                    r.get("test")
                        .and_then(crate::compiled_test::exact_json::ExactValue::as_str)
                        .map(str::to_owned)
                })
                .collect();
            &cached_tests == expected_scenarios
        })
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
        let timeout = self.effective_timeout();

        if let Some(bin) = &self.builder {
            let raw_request = serde_json::to_string(r)?;
            let limit = resolve_builder_read_limit(
                copy,
                scratch.path(),
                Some(bin.as_path()),
                dirs::home_dir().as_deref(),
                self.repo_root.as_deref(),
            );
            let mut cmd = prepare_builder_command(&bin.to_string_lossy(), &[], &limit)?;
            return Ok(serde_json::from_slice(&run_with_timeout(
                &mut cmd,
                copy,
                raw_request.as_bytes(),
                timeout,
                cancel,
            )?)?);
        }

        // Default hosted inference (`codex exec`): apply ONE outbound-data policy across the
        // ENTIRE serialized request (`prompt`, `prompt_diff`, `existing`, `project_context`)
        // before spawning `codex` in an empty isolated working directory (P0-4, P1-11).
        let context = collect_bounded_project_context(copy, &r.owner)?;
        let mut req_val = serde_json::to_value(r)?;
        if let Some(obj) = req_val.as_object_mut() {
            obj.insert("project_context".to_string(), context);
        }
        let raw_request = serde_json::to_string(&req_val)?;
        validate_hosted_request_payload(&req_val, &raw_request)?;

        let empty_dir = tempfile::Builder::new()
            .prefix("hosted-infer-")
            .tempdir_in(scratch_parent)?;
        let limit = resolve_hosted_inference_sandbox(
            empty_dir.path(),
            scratch.path(),
            dirs::home_dir().as_deref(),
            self.repo_root.as_deref(),
        )?;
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
        Ok(serde_json::from_slice(&run_with_timeout(
            &mut cmd,
            empty_dir.path(),
            &prompt_bytes,
            timeout,
            cancel,
        )?)?)
    }

    fn verify(
        &self,
        owner: &str,
        copy: &Path,
        local: bool,
        packages_approved: bool,
        answers: &Path,
        cancel: &dyn Fn() -> bool,
    ) -> io::Result<Proof> {
        let timeout = self.effective_timeout();
        let scratch_parent = copy.parent().unwrap_or(copy);
        let git_scratch = tempfile::Builder::new()
            .prefix("git-tmp-")
            .tempdir_in(scratch_parent)?;

        // P0-3: Invoke ONLY a trusted absolute system `git` binary with cleared env and
        // disabled hooks/fsmonitor/ext-protocol (never ambient `PATH` or host credentials).
        let git_bin = trusted_git_bin(self.repo_root.as_deref())?;
        let mut git_init = safe_git_command(&git_bin, copy, Some(git_scratch.path()));
        git_init.args(["init", "-q", "--template="]);
        run_with_timeout(&mut git_init, copy, &[], timeout, cancel)?;
        if !local {
            let mut git_commit = safe_git_command(&git_bin, copy, Some(git_scratch.path()));
            git_commit.args([
                "-c",
                "user.name=pdd",
                "-c",
                "user.email=pdd@local",
                "-c",
                "commit.gpgSign=false",
                "commit",
                "--allow-empty",
                "-qm",
                "Temporary verification root",
            ]);
            run_with_timeout(&mut git_commit, copy, &[], timeout, cancel)?;
        }

        // Check answer cache symlink safety BEFORE build / verification so symlinked `.pdd/`
        // paths fail closed immediately.
        let cache_rel = Path::new(".pdd/cache/test");
        ensure_no_symlinks_under(copy, cache_rel)?;
        if copy.join(".pdd").symlink_metadata().is_ok() {
            return Err(io::Error::other(
                "verification copy must not contain pre-existing .pdd metadata",
            ));
        }

        // Discover all scenarios and Stories that reach `owner` directly OR transitively
        // (through prompt links, interface calls, simulation bindings, or `pdd.json` `invokes`)
        // BEFORE running the build, without blocking on unrelated prompts that have no code yet.
        let found = pdd_core::discovery::discover_project(copy, true)
            .map_err(|e| io::Error::other(e.message().to_owned()))?;
        let OwnerProofScope {
            direct_scenarios,
            expected_scenarios,
            expected_stories,
        } = collect_owner_reaching_proof_scope(copy, &found, owner)?;
        if direct_scenarios.is_empty()
            || expected_scenarios.is_empty()
            || expected_stories.is_empty()
        {
            return Err(io::Error::other(
                "no complete Story proof for selected prompt",
            ));
        }
        let pre_build_inputs = snapshot_protected_verify_inputs(copy)?;
        let copy_story_hashes = snapshot_stories(copy, owner)?;

        // Build once inside the isolated, network-denied, READ-ONLY-copy build sandbox,
        // validating BOTH build and start commands through the full language policy (P1-1, P1-7).
        if let Some(bound) = binding(copy, owner)? {
            let project_langs = detect_project_languages(copy, Some(owner), &[])?;
            validate_binding_languages(&project_langs, &bound)?;
            if is_package_install_command(&bound.start) {
                return Err(io::Error::other(if packages_approved {
                    "start command cannot install packages"
                } else {
                    "package approval required"
                }));
            }
            let build_installs_packages = is_package_install_command(&bound.build);
            if build_installs_packages && !packages_approved {
                return Err(io::Error::other("package approval required"));
            }
            let native_artifact = native_start_artifact_path(&bound.start, &project_langs)?;
            if let Some(rel) = native_artifact.as_deref() {
                if bound.build.is_empty() {
                    return Err(io::Error::other(
                        "native start artifact requires a build command",
                    ));
                }
                if let Some(expected_path) = resolve_native_artifact_path(copy, rel) {
                    if expected_path.symlink_metadata().is_ok() {
                        return Err(io::Error::other(
                            "start artifact must be produced by build, not pre-existing",
                        ));
                    }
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
                let build_scratch = tempfile::Builder::new()
                    .prefix("build-tmp-")
                    .tempdir_in(scratch_parent)?;

                // Keep `copy/` strictly READ-ONLY during `cargo build`: when a project has no
                // Cargo.lock yet, point `copy/Cargo.lock` via symlink at a writable file in
                // `build_scratch` and remove that symlink immediately after build (P1-1).
                let mut temp_cargo_lock_symlink: Option<PathBuf> = None;
                #[cfg(unix)]
                if is_cargo && copy.join("Cargo.lock").symlink_metadata().is_err() {
                    let scratch_lock = build_scratch.path().join("Cargo.lock");
                    fs::File::create(&scratch_lock)?;
                    let link_path = copy.join("Cargo.lock");
                    std::os::unix::fs::symlink(&scratch_lock, &link_path)?;
                    temp_cargo_lock_symlink = Some(link_path);
                }

                // P1-5: Explicitly authorized package-installation builds run in the dedicated
                // dependency-preparation sandbox (RO copy, empty dep/output dirs writable,
                // HTTPS-only egress, zero host secrets/repo access); ordinary builds stay strictly
                // offline (`NetworkPolicy::DenyAll`).
                let limit = if build_installs_packages {
                    resolve_package_install_sandbox(
                        copy,
                        build_scratch.path(),
                        program,
                        dirs::home_dir().as_deref(),
                        self.repo_root.as_deref(),
                    )
                } else {
                    resolve_build_sandbox(
                        copy,
                        build_scratch.path(),
                        program,
                        dirs::home_dir().as_deref(),
                        self.repo_root.as_deref(),
                    )
                };
                let mut build = prepare_builder_command(program, &build_args, &limit)?;
                let build_res = run_with_timeout(&mut build, copy, &[], timeout, cancel);
                if let Some(link_path) = temp_cargo_lock_symlink {
                    let _ = fs::remove_file(link_path);
                }
                build_res?;
            }
            // P1-1: Prove build created zero `.pdd/` metadata and mutated zero protected inputs
            // before invoking the Story runner.
            if copy.join(".pdd").symlink_metadata().is_ok() {
                return Err(io::Error::other(
                    "build created unexpected verification metadata under .pdd",
                ));
            }
            let mut post_build_inputs = snapshot_protected_verify_inputs(copy)?;
            filter_fresh_build_outputs(&mut post_build_inputs, &pre_build_inputs);
            if post_build_inputs != pre_build_inputs
                || snapshot_stories(copy, owner)? != copy_story_hashes
            {
                return Err(io::Error::other("build modified verification inputs"));
            }
            // P1-6: Validate the exact platform-selected executable path (never `.exe` fallback on Unix).
            if let Some(rel) = native_artifact.as_deref() {
                let valid = resolve_native_artifact_path(copy, rel)
                    .is_some_and(|p| is_valid_native_executable(&p));
                if !valid {
                    return Err(io::Error::other(
                        "build did not produce declared start artifact",
                    ));
                }
            }
        }

        if !local {
            stage_verified_answers(
                answers,
                copy,
                cache_rel,
                owner,
                &expected_stories,
                &copy_story_hashes,
            )?;
        }

        let target = if local { "code" } else { "both" };
        let test_scratch = tempfile::Builder::new()
            .prefix("verify-tmp-")
            .tempdir_in(scratch_parent)?;

        // P1-7: Compute a fingerprint over ONLY Prompt Space inputs (prompts, contracts, Stories,
        // and scenarios — independent of generated code) and stage/reuse complete measured
        // Interpreter parity reports across retries with ZERO repeat Interpreter calls!
        let parity_cache_spec: Option<(PathBuf, String)> = if !local {
            let mut prompt_inputs: BTreeMap<String, String> = BTreeMap::new();
            for (rel, digest) in &pre_build_inputs {
                let lower = rel.to_ascii_lowercase();
                if lower.ends_with(".prompt.md")
                    || lower.starts_with("prompts/")
                    || lower.starts_with("contracts/")
                {
                    prompt_inputs.insert(rel.clone(), digest.clone());
                }
            }
            let service_id = pdd_core::code_jit::jit_interpreter_service_identity();
            let fp = hash(serde_json::to_vec(&(
                owner,
                &prompt_inputs,
                &copy_story_hashes,
                &expected_scenarios,
                &expected_stories,
                &service_id,
            ))?);
            let staged_path = test_scratch.path().join("parity-interp.json");
            let saved_path = answers.join("parity-interp.json");
            if let Ok(raw) = fs::read_to_string(&saved_path) {
                if parity_cache_matches_exact_scope(&raw, &fp, &expected_scenarios) {
                    let _ = fs::write(&staged_path, raw);
                }
            }
            Some((staged_path, fp))
        } else {
            None
        };
        let mut test_cmd = Command::new(&self.pdd);
        test_cmd.env_clear();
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
            .args(["test", "--target", target, "--json", "--"])
            .args(&expected_scenarios)
            .env("CARGO_TARGET_DIR", copy.join("target"))
            .env("PDD_JIT_VERIFY", "1");
        if let Some((ref cache_file, ref fp)) = parity_cache_spec {
            test_cmd
                .env("PDD_JIT_INTERP_CACHE_FILE", cache_file)
                .env("PDD_JIT_INTERP_CACHE_FP", fp);
        }
        let run_out = run_capturing(&mut test_cmd, copy, &[], timeout, cancel)?;

        // Parse & validate report BEFORE admitting any answer cache entries (P1-2, P1-7).
        let report: Value = serde_json::from_slice(&run_out.stdout)
            .map_err(|_| io::Error::other(if local { "stories" } else { "parity" }))?;
        if !run_out.status.success() && local {
            return Err(io::Error::other("stories"));
        }

        // P1-7: Admit validated passing Interpreter parity measurements BEFORE returning on
        // code-side test/parity failures so an explicit retry with fixed code reuses the exact
        // Interpreter measurements with ZERO repeat Interpreter calls!
        if let Some((ref staged_path, ref fp)) = parity_cache_spec {
            if report["interpreter"]["exit_code"] == 0 {
                if let Ok(raw) = fs::read_to_string(staged_path) {
                    if parity_cache_matches_exact_scope(&raw, fp, &expected_scenarios) {
                        let _ = fs::create_dir_all(answers);
                        let dst = answers.join("parity-interp.json");
                        if let Ok(mut tmp) = tempfile::Builder::new()
                            .prefix(".parity-interp-")
                            .tempfile_in(answers)
                        {
                            if tmp.write_all(raw.as_bytes()).is_ok()
                                && tmp.as_file().sync_all().is_ok()
                            {
                                let _ = tmp.persist(&dst);
                            }
                        }
                    }
                }
            }
        }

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

        // P1-2: Admit verified Prompt Interpreter answers ONLY after full report validation and
        // `interpreter.exit_code == 0`, validating every JSON record against expected Stories.
        if !local && report["interpreter"]["exit_code"] == 0 {
            admit_verified_answers(
                copy,
                cache_rel,
                answers,
                owner,
                &expected_stories,
                &expected_scenarios,
                &copy_story_hashes,
            )?;
        }
        if !run_out.status.success() {
            // P2-2: Distinguish pure Story failures (both sides agreed, `disagree == 0` and
            // `not_compared == 0`) from parity disagreements for clearer diagnostics.
            let disagree = report["summary"]["disagree"].as_u64().unwrap_or(0);
            let not_compared = report["summary"]["not_compared"].as_u64().unwrap_or(0);
            let story_failed = report["code"]["exit_code"] != 0
                || report["interpreter"]["exit_code"] != 0
                || rows.iter().any(|r| {
                    r.get("code_status").and_then(Value::as_str) != Some("passed")
                        || r.get("interpreter_status").and_then(Value::as_str) != Some("passed")
                });
            if disagree == 0 && not_compared == 0 && story_failed {
                return Err(io::Error::other("stories"));
            }
            return Err(io::Error::other("parity"));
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hosted_request_policy_rejects_secrets_in_existing_prompt_diff_and_oversized_payloads() {
        let ok = json!({
            "owner": "prompts/add.prompt.md",
            "prompt": "# Add two numbers",
            "existing": { "src/add.py": "# Prompt: prompts/add.prompt.md\ndef add(a,b): return a+b\n" },
            "prompt_diff": null,
            "project_context": {}
        });
        let raw_ok = serde_json::to_string(&ok).unwrap();
        assert!(validate_hosted_request_payload(&ok, &raw_ok).is_ok());

        // Secret inside `existing` (previously bypassed collect_bounded_project_context!) (P0-4).
        let secret_existing = json!({
            "owner": "prompts/add.prompt.md",
            "prompt": "# Add",
            "existing": { "src/add.py": "TOKEN = 'ghp_1234567890abcdef1234567890abcdef1234'\n" },
            "prompt_diff": null,
        });
        let raw_sec = serde_json::to_string(&secret_existing).unwrap();
        assert!(validate_hosted_request_payload(&secret_existing, &raw_sec).is_err());

        // Secret inside `prompt` or `prompt_diff`.
        let secret_prompt = json!({
            "owner": "prompts/add.prompt.md",
            "prompt": "Use -----BEGIN RSA PRIVATE KEY-----\n",
            "existing": {},
        });
        let raw_sp = serde_json::to_string(&secret_prompt).unwrap();
        assert!(validate_hosted_request_payload(&secret_prompt, &raw_sp).is_err());

        // Disallowed app config path inside `existing`.
        let bad_path = json!({
            "owner": "prompts/add.prompt.md",
            "prompt": "# Add",
            "existing": { "appsettings.json": "{\"k\":\"v\"}" },
        });
        let raw_bp = serde_json::to_string(&bad_path).unwrap();
        assert!(validate_hosted_request_payload(&bad_path, &raw_bp).is_err());

        // Oversized payload.
        let big = json!({
            "owner": "prompts/add.prompt.md",
            "prompt": "# Add",
            "existing": { "src/big.py": "x".repeat(MAX_HOSTED_REQUEST_BYTES + 1024) },
        });
        let raw_big = serde_json::to_string(&big).unwrap();
        assert!(validate_hosted_request_payload(&big, &raw_big).is_err());
    }

    #[test]
    fn parse_binding_rejects_malformed_field_types() {
        assert!(parse_binding(&json!({
            "kind": "cli",
            "command": ["python3", "add.py"],
            "env": "NOT_AN_ARRAY"
        }))
        .is_err());
        assert!(parse_binding(&json!({
            "kind": "cli",
            "command": ["python3", "add.py"],
            "inputs": "src/helper.py"
        }))
        .is_err());
        assert!(parse_binding(&json!({
            "kind": 123,
            "command": ["python3", "add.py"]
        }))
        .is_err());
        assert!(parse_binding(&json!({
            "kind": "cli",
            "command": ["python3", "add.py"],
            "env": ["FOO"],
            "inputs": ["src/helper.py"]
        }))
        .is_ok());
    }

    #[test]
    fn answer_cache_admission_rejects_unmatched_blobs_and_verifies_manifest() {
        let tmp = tempfile::tempdir().unwrap();
        let copy = tmp.path().join("copy");
        let answers = tmp.path().join("answers");
        let cache_dir = copy.join(".pdd/cache/test");
        fs::create_dir_all(&cache_dir).unwrap();
        fs::create_dir_all(&answers).unwrap();

        let stories = BTreeSet::from(["user_stories/add.md".to_string()]);
        let scenarios = BTreeSet::from(["tests/add.json".to_string()]);
        let story_hashes = BTreeMap::from([("user_stories/add.md".to_string(), "abc".to_string())]);

        // Write one valid record and two untrusted blobs (wrong story + arbitrary object).
        fs::write(
            cache_dir.join("valid.json"),
            r#"{"story":"user_stories/add.md","status":"passed","fingerprint":"abc"}"#,
        )
        .unwrap();
        fs::write(
            cache_dir.join("wrong_story.json"),
            r#"{"story":"user_stories/other.md","status":"passed"}"#,
        )
        .unwrap();
        fs::write(cache_dir.join("forged.json"), r#"{"arbitrary":"blob"}"#).unwrap();

        admit_verified_answers(
            &copy,
            Path::new(".pdd/cache/test"),
            &answers,
            "prompts/add.prompt.md",
            &stories,
            &scenarios,
            &story_hashes,
        )
        .unwrap();
        assert!(answers.join("valid.json").is_file());
        assert!(!answers.join("wrong_story.json").exists());
        assert!(!answers.join("forged.json").exists());
        assert!(answers.join(ANSWERS_MANIFEST_NAME).is_file());

        // Staging back into a fresh copy admits valid.json, rejects tampered file or changed Story hash.
        let copy2 = tmp.path().join("copy2");
        fs::create_dir_all(&copy2).unwrap();
        stage_verified_answers(
            &answers,
            &copy2,
            Path::new(".pdd/cache/test"),
            "prompts/add.prompt.md",
            &stories,
            &story_hashes,
        )
        .unwrap();
        assert!(copy2.join(".pdd/cache/test/valid.json").is_file());

        // Tamper stored answer file -> must not be staged!
        fs::write(
            answers.join("valid.json"),
            r#"{"story":"user_stories/add.md","status":"tampered"}"#,
        )
        .unwrap();
        let copy3 = tmp.path().join("copy3");
        fs::create_dir_all(&copy3).unwrap();
        stage_verified_answers(
            &answers,
            &copy3,
            Path::new(".pdd/cache/test"),
            "prompts/add.prompt.md",
            &stories,
            &story_hashes,
        )
        .unwrap();
        assert!(!copy3.join(".pdd/cache/test/valid.json").exists());
    }

    #[cfg(unix)]
    #[test]
    fn streaming_stdout_limit_terminates_noisy_subprocess_without_disk_growth() {
        let tmp = tempfile::tempdir().unwrap();
        let mut cmd = Command::new("python3");
        cmd.args([
            "-c",
            "import sys; chunk = b'A' * 65536\nfor _ in range(512):\n    sys.stdout.buffer.write(chunk)\n    sys.stdout.buffer.flush()\n",
        ]);
        let err = run_with_timeout(&mut cmd, tmp.path(), &[], Duration::from_secs(10), &|| {
            false
        })
        .unwrap_err()
        .to_string();
        assert!(
            err.contains("output exceeded limit"),
            "expected output limit error, got: {err}"
        );
    }

    #[cfg(unix)]
    #[test]
    fn run_capturing_enforces_deadline_when_grandchild_holds_stdout_open() {
        let tmp = tempfile::tempdir().unwrap();
        let mut cmd = Command::new("/bin/sh");
        cmd.args(["-c", "(sleep 30) & echo child-done; exit 0"]);
        let start = Instant::now();
        let res = run_capturing(
            &mut cmd,
            tmp.path(),
            &[],
            Duration::from_millis(500),
            &|| false,
        );
        let elapsed = start.elapsed();
        assert!(
            elapsed < Duration::from_secs(3),
            "P1-9: run_capturing must never hang waiting for a grandchild holding stdout open (took {elapsed:?}, res={res:?})"
        );
        // Either ProcessTreeGuard terminated the grandchild promptly and returned stdout,
        // or the deadline interrupted pipe draining cleanly without hanging.
        match res {
            Ok(out) => assert!(String::from_utf8_lossy(&out.stdout).contains("child-done")),
            Err(e) => assert_eq!(e.to_string(), "process timed out"),
        }
    }

    #[test]
    fn owner_reaching_proof_scope_includes_direct_and_transitive_and_skips_unrelated() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        for d in ["prompts", "user_stories", "tests"] {
            fs::create_dir_all(root.join(d)).unwrap();
        }
        assert!(Command::new("git")
            .args(["init", "-q"])
            .current_dir(root)
            .status()
            .unwrap()
            .success());

        // prompts/a.prompt.md is the target prompt being built.
        fs::write(root.join("prompts/a.prompt.md"), "# A\n\nCompute A.\n").unwrap();
        // prompts/b.prompt.md is completely unrelated.
        fs::write(root.join("prompts/b.prompt.md"), "# B\n\nCompute B.\n").unwrap();
        // prompts/c.prompt.md links to A via ## Dependencies.
        fs::write(
            root.join("prompts/c.prompt.md"),
            "# C\n\nCompute C.\n\n## Dependencies\n\n- [A](a.prompt.md)\n",
        )
        .unwrap();
        // prompts/d.prompt.md links to C via ## Calls (2-hop transitive to A!).
        fs::write(
            root.join("prompts/d.prompt.md"),
            "# D\n\nCompute D.\n\n## Calls\n\n- [C](c.prompt.md)\n",
        )
        .unwrap();
        // prompts/e.prompt.md has no Markdown link, but declares `invokes` to A in pdd.json.
        fs::write(root.join("prompts/e.prompt.md"), "# E\n\nCalls A.\n").unwrap();
        // prompts/f.prompt.md is called directly, with scenario simulation pointing to A.
        fs::write(root.join("prompts/f.prompt.md"), "# F\n\nSimulates A.\n").unwrap();

        fs::write(
            root.join("pdd.json"),
            json!({
                "code": {
                    "targets": {
                        "prompts/e.prompt.md": {
                            "kind": "door",
                            "start": ["python3", "e.py"],
                            "invokes": [{"prompt": "prompts/a.prompt.md", "op": "calc"}]
                        }
                    }
                }
            })
            .to_string(),
        )
        .unwrap();

        for name in ["a", "b", "c", "d", "e", "f"] {
            fs::write(
                root.join(format!("user_stories/{name}.md")),
                format!("# {name}\n\n## Acceptance criteria\n\n1. **ok** Works.\n"),
            )
            .unwrap();
            let mut doc = json!({
                "entry_path": format!("prompts/{name}.prompt.md"),
                "steps": [{
                    "id": "s1",
                    "op": "main",
                    "input": {},
                    "checks": {"ok": [["result", "/exit_code", "=", 0]]}
                }]
            });
            if name == "f" {
                doc["simulation"] = json!({
                    "svc.calc": "fake.prompt(prompts/a.prompt.md#calc)"
                });
            }
            fs::write(root.join(format!("tests/{name}.json")), doc.to_string()).unwrap();
        }

        let found = pdd_core::discovery::discover_project(root, true).unwrap();
        let OwnerProofScope {
            direct_scenarios,
            expected_scenarios: scenarios,
            expected_stories: stories,
        } = collect_owner_reaching_proof_scope(root, &found, "prompts/a.prompt.md").unwrap();

        assert_eq!(
            direct_scenarios,
            BTreeSet::from(["tests/a.json".to_owned()]),
            "direct_scenarios must include only scenarios directly entering owner"
        );

        assert!(
            scenarios.contains("tests/a.json"),
            "direct scenario: {scenarios:?}"
        );
        assert!(
            scenarios.contains("tests/c.json"),
            "1-hop markdown link: {scenarios:?}"
        );
        assert!(
            scenarios.contains("tests/d.json"),
            "2-hop markdown link: {scenarios:?}"
        );
        assert!(
            scenarios.contains("tests/e.json"),
            "pdd.json invokes: {scenarios:?}"
        );
        assert!(
            scenarios.contains("tests/f.json"),
            "simulation fake.prompt: {scenarios:?}"
        );
        assert!(
            !scenarios.contains("tests/b.json"),
            "unrelated prompt b must NOT be included: {scenarios:?}"
        );
        assert!(
            !stories.contains("user_stories/b.md"),
            "unrelated story b must NOT be included: {stories:?}"
        );
        assert_eq!(scenarios.len(), 5);
        assert_eq!(stories.len(), 5);

        // Sibling scenario of a reaching Story (`tests/a.extra.json` paired with `user_stories/a.md`)
        // MUST be included even if its direct entry is another prompt, so reaching Stories are never half-verified!
        fs::write(
            root.join("tests/a.extra.json"),
            json!({
                "entry_path": "prompts/b.prompt.md",
                "steps": [{
                    "id": "s1",
                    "op": "main",
                    "input": {},
                    "checks": {"ok": [["result", "/exit_code", "=", 0]]}
                }]
            })
            .to_string(),
        )
        .unwrap();
        // Step-level `simulation_overrides` array pointing to `prompts/a.prompt.md#op` MUST be included!
        fs::write(root.join("prompts/g.prompt.md"), "# G\n\nOverrides A.\n").unwrap();
        fs::write(
            root.join("user_stories/g.md"),
            "# G\n\n## Acceptance criteria\n\n1. **ok** Works.\n",
        )
        .unwrap();
        fs::write(
            root.join("tests/g.json"),
            json!({
                "entry_path": "prompts/g.prompt.md",
                "steps": [{
                    "id": "s1",
                    "op": "main",
                    "input": {},
                    "simulation_overrides": [{
                        "operation": "svc.calc",
                        "criterion_id": "ok",
                        "failure_quote": "Works",
                        "reason": "override",
                        "binding": {"action": "fake.prompt", "target": "prompts/a.prompt.md#calc"}
                    }],
                    "checks": {"ok": [["result", "/exit_code", "=", 0]]}
                }]
            })
            .to_string(),
        )
        .unwrap();
        let found2 = pdd_core::discovery::discover_project(root, true).unwrap();
        let scenarios2 = collect_owner_reaching_proof_scope(root, &found2, "prompts/a.prompt.md")
            .unwrap()
            .expected_scenarios;
        assert!(
            scenarios2.contains("tests/a.extra.json"),
            "sibling scenario of reaching story a must be included: {scenarios2:?}"
        );
        assert!(
            scenarios2.contains("tests/g.json"),
            "step simulation_overrides array targeting a must be included: {scenarios2:?}"
        );
        assert!(!scenarios2.contains("tests/b.json"));

        // Malformed JSON scenario referencing `prompts/a.prompt.md` MUST fail closed!
        fs::write(
            root.join("user_stories/broken.md"),
            "# Broken\n\n## Acceptance criteria\n\n1. **ok** Works.\n",
        )
        .unwrap();
        fs::write(
            root.join("tests/broken.json"),
            "{ \"entry_path\": \"prompts/a.prompt.md\", BROKEN_JSON",
        )
        .unwrap();
        let found_broken = pdd_core::discovery::discover_project(root, true).unwrap();
        assert!(
            collect_owner_reaching_proof_scope(root, &found_broken, "prompts/a.prompt.md").is_err(),
            "malformed scenario mentioning owner MUST fail closed"
        );
        fs::remove_file(root.join("tests/broken.json")).unwrap();
        fs::remove_file(root.join("user_stories/broken.md")).unwrap();

        // Malformed prompt mentioning owner inside Markdown emphasis/table (`**a.prompt.md**`, `|a.prompt.md|`) MUST fail closed!
        for snippet in [
            "Calls ./a.prompt.md.\n",
            "Calls **a.prompt.md**.\n",
            "|a.prompt.md|\n",
            "target=prompts/a.prompt.md\n",
        ] {
            fs::write(
                root.join("prompts/bad.prompt.md"),
                format!("---\nkind: native-only\n---\n# Bad\n\n{snippet}"),
            )
            .unwrap();
            let found_bad_prompt = pdd_core::discovery::discover_project(root, true).unwrap();
            assert!(
                collect_owner_reaching_proof_scope(root, &found_bad_prompt, "prompts/a.prompt.md")
                    .is_err(),
                "malformed prompt with `{snippet}` MUST fail closed"
            );
        }
        // Path-boundary check: an unrelated malformed prompt mentioning `data.prompt.md` must NOT
        // falsely match `a.prompt.md`!
        fs::write(
            root.join("prompts/bad.prompt.md"),
            "---\nkind: native-only\n---\n# Bad\n\nCalls ./data.prompt.md.\n",
        )
        .unwrap();
        let found_unrelated_bad = pdd_core::discovery::discover_project(root, true).unwrap();
        assert!(
            collect_owner_reaching_proof_scope(root, &found_unrelated_bad, "prompts/a.prompt.md")
                .is_ok(),
            "unrelated malformed prompt mentioning data.prompt.md must not falsely match a.prompt.md"
        );
        fs::remove_file(root.join("prompts/bad.prompt.md")).unwrap();

        // Glob-keyed `pdd.json` target (`prompts/b*.prompt.md`) with `invokes` MUST expand
        // against visible prompts and pull matching callers into proof scope!
        let saved_pdd = fs::read_to_string(root.join("pdd.json")).unwrap();
        fs::write(
            root.join("pdd.json"),
            json!({
                "code": {
                    "targets": {
                        "prompts/b*.prompt.md": {
                            "kind": "door",
                            "start": ["python3", "b.py"],
                            "invokes": [{"prompt": "prompts/a.prompt.md", "op": "calc"}]
                        }
                    }
                }
            })
            .to_string(),
        )
        .unwrap();
        let found_glob_key = pdd_core::discovery::discover_project(root, true).unwrap();
        let sc_glob_key =
            collect_owner_reaching_proof_scope(root, &found_glob_key, "prompts/a.prompt.md")
                .unwrap()
                .expected_scenarios;
        assert!(
            sc_glob_key.contains("tests/b.json"),
            "glob-keyed pdd.json target prompts/b*.prompt.md with invokes must include tests/b.json: {sc_glob_key:?}"
        );

        // Non-canonical caller key (`./prompts/e.prompt.md`) in pdd.json MUST normalize cleanly,
        // and malformed `invokes` on a non-owner target MUST fail closed!
        fs::write(
            root.join("pdd.json"),
            json!({
                "code": {
                    "targets": {
                        "./prompts/e.prompt.md": {
                            "kind": "door",
                            "start": ["python3", "e.py"],
                            "invokes": [{"prompt": "prompts/a.prompt.md", "op": "calc"}]
                        }
                    }
                }
            })
            .to_string(),
        )
        .unwrap();
        let found_rel_key = pdd_core::discovery::discover_project(root, true).unwrap();
        let sc_rel_key =
            collect_owner_reaching_proof_scope(root, &found_rel_key, "prompts/a.prompt.md")
                .unwrap()
                .expected_scenarios;
        assert!(
            sc_rel_key.contains("tests/e.json"),
            "non-canonical caller key ./prompts/e.prompt.md must normalize and include tests/e.json: {sc_rel_key:?}"
        );
        fs::write(
            root.join("pdd.json"),
            json!({
                "code": {
                    "targets": {
                        "prompts/e.prompt.md": {
                            "kind": "door",
                            "start": ["python3", "e.py"],
                            "invokes": [{"bad_key": "prompts/a.prompt.md"}]
                        }
                    }
                }
            })
            .to_string(),
        )
        .unwrap();
        let found_bad_invokes = pdd_core::discovery::discover_project(root, true).unwrap();
        assert!(
            collect_owner_reaching_proof_scope(root, &found_bad_invokes, "prompts/a.prompt.md")
                .is_err(),
            "malformed invokes on non-owner target MUST fail closed"
        );
        fs::write(root.join("pdd.json"), saved_pdd).unwrap();

        // Caller-relative resolution and `#op` fragment stripping on `normalize_prompt_ref`.
        let vis: std::collections::HashSet<String> = [
            "prompts/a.prompt.md".to_owned(),
            "prompts/sub/a.prompt.md".to_owned(),
        ]
        .into_iter()
        .collect();
        assert_eq!(
            normalize_prompt_ref("a.prompt.md#calc", Some("prompts/sub"), &vis).as_deref(),
            Some("prompts/sub/a.prompt.md")
        );
        assert_eq!(
            normalize_prompt_ref("prompts/a.prompt.md#calc", Some("prompts/sub"), &vis).as_deref(),
            Some("prompts/a.prompt.md")
        );

        // Exact-scope parity cache matching: stale report with extra scenario row MUST be rejected!
        let stale_raw = json!({
            "fingerprint": "fp-1",
            "report": {
                "rows": [
                    {"test": "tests/a.json", "state": "passed"},
                    {"test": "tests/b.json", "state": "passed"}
                ]
            }
        })
        .to_string();
        let narrowed = BTreeSet::from(["tests/a.json".to_owned()]);
        let exact = BTreeSet::from(["tests/a.json".to_owned(), "tests/b.json".to_owned()]);
        assert!(!parity_cache_matches_exact_scope(
            &stale_raw, "fp-1", &narrowed
        ));
        assert!(parity_cache_matches_exact_scope(&stale_raw, "fp-1", &exact));
        assert!(!parity_cache_matches_exact_scope(
            &stale_raw, "fp-other", &exact
        ));

        // Also verify `validate_target_entry_types` accepts Door `invokes` forms and rejects bad ones.
        assert!(validate_target_entry_types(&json!({
            "kind": "door",
            "start": ["python3", "e.py"],
            "invokes": [
                {"prompt": "prompts/a.prompt.md", "op": "calc"},
                ["prompts/a.prompt.md", "add"]
            ]
        }))
        .is_ok());
        assert!(validate_target_entry_types(&json!({
            "kind": "door",
            "start": ["python3", "e.py"],
            "invokes": [{"prompt": "../escape.prompt.md", "op": "calc"}]
        }))
        .is_err());
        assert!(validate_target_entry_types(&json!({
            "kind": "door",
            "start": ["python3", "e.py"],
            "fixed_time": "not-an-iso-timestamp"
        }))
        .is_err());
    }
}
