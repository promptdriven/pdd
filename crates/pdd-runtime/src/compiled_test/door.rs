// Prompt: prompts/cli/door-target.prompt.md

use super::binding::CodeBinding;
use super::exact_json::{
    is_valid_json_pointer, parse_strict_exact_json, stringify_exact_json, BigInt, ExactValue,
};
use pdd_infra::subprocess::signal_process_group;
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Write};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, SyncSender};
use std::thread;
use std::time::{Duration, Instant};

const VERSION: &str = "pdd.door.v1";

fn string(value: &str) -> ExactValue {
    ExactValue::String(value.to_owned())
}

fn integer(value: u64) -> ExactValue {
    ExactValue::Int(BigInt::from_u64(value))
}

fn object<const N: usize>(entries: [(&str, ExactValue); N]) -> ExactValue {
    ExactValue::Object(entries.map(|(key, value)| (key.to_owned(), value)).into())
}

pub(super) fn step_simulation(scenario: &ExactValue, step: &ExactValue) -> ExactValue {
    let mut bindings: BTreeMap<String, ExactValue> = scenario
        .get("simulation")
        .and_then(ExactValue::as_object)
        .unwrap_or_default()
        .iter()
        .cloned()
        .collect();
    if let Some(mappings) = scenario
        .get("prompt_mappings")
        .and_then(ExactValue::as_object)
    {
        for (name, binding) in mappings {
            match binding.get("action").and_then(ExactValue::as_str) {
                Some("fake.prompt") => {
                    bindings.insert(name.clone(), binding.clone());
                }
                Some("http.prompt" | "port.prompt") => {
                    bindings
                        .entry(name.clone())
                        .or_insert_with(|| binding.clone());
                }
                _ => {}
            }
        }
    }
    if let Some(overrides) = step
        .get("simulation_overrides")
        .and_then(ExactValue::as_array)
    {
        for entry in overrides {
            if let (Some(name), Some(binding)) = (
                entry.get("operation").and_then(ExactValue::as_str),
                entry.get("binding").filter(|v| v.is_object()),
            ) {
                bindings.insert(name.to_owned(), binding.clone());
            } else if let Some(name) = entry.get("port").and_then(ExactValue::as_str) {
                let binding = entry
                    .as_object()
                    .unwrap_or_default()
                    .iter()
                    .filter(|(key, _)| {
                        !matches!(
                            key.as_str(),
                            "port" | "criterion_id" | "failure_quote" | "reason"
                        )
                    })
                    .cloned()
                    .collect();
                bindings.insert(name.to_owned(), ExactValue::Object(binding));
            }
        }
    } else if let Some(overrides) = step.get("simulation").and_then(ExactValue::as_object) {
        bindings.extend(overrides.iter().cloned());
    }
    ExactValue::Object(bindings.into_iter().collect())
}

enum CallName {
    Resource(String),
    EntryResource(String),
    Internal(String),
}

impl CallName {
    fn parse(raw: &str) -> Option<Self> {
        if let Some(path) = raw.strip_prefix('/') {
            let (bucket, token) = path.split_once('/')?;
            if token.is_empty() || token.contains('/') || !is_valid_json_pointer(raw) {
                return None;
            }
            let key = token.replace("~1", "/").replace("~0", "~");
            return match bucket {
                "resources" => Some(Self::Resource(key)),
                "internal" => Some(Self::Internal(key)),
                _ => None,
            };
        }
        if let Some(node) = raw.strip_prefix("internal:") {
            return (!node.is_empty()).then(|| Self::Internal(node.to_owned()));
        }
        let parts: Vec<_> = raw.split('.').collect();
        match parts.as_slice() {
            [port, operation] if !port.is_empty() && !operation.is_empty() => {
                Some(Self::EntryResource(format!("{port}-{operation}")))
            }
            [node, port, operation]
                if !node.is_empty() && !port.is_empty() && !operation.is_empty() =>
            {
                Some(Self::Resource(format!("{node}-{port}-{operation}")))
            }
            _ => None,
        }
    }
}

pub(super) struct DoorReply {
    pub result: Option<ExactValue>,
    pub error: Option<ExactValue>,
    pub world: ExactValue,
    pub calls: ExactValue,
}

pub(super) struct DoorSession {
    child: Child,
    requests: Option<SyncSender<String>>,
    replies: Receiver<Result<ExactValue, String>>,
    names: BTreeMap<String, CallName>,
    next_id: u64,
    command: Vec<String>,
    env: BTreeMap<String, String>,
}

fn read_frame(reader: &mut impl BufRead) -> Result<ExactValue, String> {
    let mut line = String::new();
    let bytes = reader
        .read_line(&mut line)
        .map_err(|_| "Door harness stdout could not be read as UTF-8.".to_owned())?;
    if bytes == 0 {
        return Err("Door harness exited or closed stdout.".to_owned());
    }
    if !line.ends_with('\n') {
        return Err("Door harness exited with an incomplete JSON line.".to_owned());
    }
    parse_strict_exact_json(&line).map_err(|_| "Door harness sent invalid JSON.".to_owned())
}

fn timeout(binding: &CodeBinding) -> Duration {
    Duration::from_millis(binding.timeout_ms.unwrap_or(30_000))
}

impl DoorSession {
    pub fn start(
        binding: &CodeBinding,
        cwd: &Path,
        base_env: &BTreeMap<String, String>,
    ) -> Result<Self, String> {
        let words = binding.command.as_deref().unwrap_or_default();
        let (program, args) = words
            .split_first()
            .ok_or_else(|| "Door harness requires a command.".to_owned())?;
        let mut command = Command::new(program);
        command
            .args(args)
            .current_dir(cwd)
            .env_clear()
            .envs(base_env)
            .envs(&binding.env)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
        }
        let mut child = command
            .spawn()
            .map_err(|err| format!("Door harness failed to start: {err}"))?;
        let mut stdin = child.stdin.take().expect("piped harness stdin");
        let mut stdout = BufReader::new(child.stdout.take().expect("piped harness stdout"));
        let (requests, work) = mpsc::sync_channel::<String>(1);
        let (output, replies) = mpsc::sync_channel(1);
        let mut session = Self {
            child,
            requests: Some(requests),
            replies,
            names: BTreeMap::new(),
            next_id: 1,
            command: words.to_vec(),
            env: binding.env.clone(),
        };
        // Both pipe directions can block. The owning thread enforces the deadline and
        // kills the process on timeout, including when it never drains stdin.
        thread::Builder::new()
            .spawn(move || {
                if output.send(read_frame(&mut stdout)).is_err() {
                    return;
                }
                for line in work {
                    let reply = stdin
                        .write_all(line.as_bytes())
                        .and_then(|()| stdin.write_all(b"\n"))
                        .map_err(|_| "Door harness exited or closed stdin.".to_owned())
                        .and_then(|()| read_frame(&mut stdout));
                    let failed = reply.is_err();
                    if output.send(reply).is_err() || failed {
                        break;
                    }
                }
            })
            .map_err(|err| format!("Door harness could not start stdio worker: {err}"))?;
        let hello = session.receive(binding)?;
        if hello.get("v").and_then(ExactValue::as_str) != Some(VERSION) {
            return Err("Door harness did not announce pdd.door.v1.".to_owned());
        }
        let names = hello
            .get("hello")
            .and_then(|v| v.get("calls"))
            .and_then(ExactValue::as_array)
            .ok_or_else(|| "Door harness hello requires a calls array.".to_owned())?;
        for value in names {
            let raw = value
                .as_str()
                .ok_or_else(|| "Door harness hello call names must be strings.".to_owned())?;
            let name = CallName::parse(raw)
                .ok_or_else(|| format!("Invalid door harness call name {raw}."))?;
            session.names.insert(raw.to_owned(), name);
        }
        Ok(session)
    }

    fn receive(&self, binding: &CodeBinding) -> Result<ExactValue, String> {
        self.replies
            .recv_timeout(timeout(binding))
            .map_err(|err| match err {
                RecvTimeoutError::Timeout => "Door harness timed out.".to_owned(),
                RecvTimeoutError::Disconnected => {
                    "Door harness exited or closed stdout.".to_owned()
                }
            })?
    }

    pub fn invoke(
        &mut self,
        binding: &CodeBinding,
        step: &ExactValue,
        input: &ExactValue,
        world: &ExactValue,
        simulation: ExactValue,
    ) -> Result<DoorReply, String> {
        if binding.command.as_deref() != Some(&self.command) || binding.env != self.env {
            return Err(
                "Door harness command and environment must stay the same within a scenario."
                    .to_owned(),
            );
        }
        let entry_path = step
            .get("entry_path")
            .and_then(ExactValue::as_str)
            .unwrap_or("");
        let operation = step
            .get("operation")
            .and_then(ExactValue::as_str)
            .unwrap_or("");
        let id = integer(self.next_id);
        self.next_id += 1;
        let request = object([
            ("v", string(VERSION)),
            ("id", id.clone()),
            ("entry_path", string(entry_path)),
            ("operation", string(operation)),
            ("input", input.clone()),
            ("world", world.clone()),
            ("simulation", simulation),
        ]);
        self.requests
            .as_ref()
            .expect("live harness")
            .send(stringify_exact_json(&request))
            .map_err(|_| "Door harness exited before the request.".to_owned())?;
        let reply = self.receive(binding)?;
        if !matches!((reply.get("id"), &id), (Some(ExactValue::Int(a)), ExactValue::Int(b)) if a == b)
        {
            return Err("Door harness reply id does not match the request.".to_owned());
        }
        let world = reply
            .get("world")
            .ok_or_else(|| "Door harness reply requires world.".to_owned())?;
        let (result, error) = match (reply.get("result"), reply.get("error")) {
            (Some(result), None) => (Some(result.clone()), None),
            (None, Some(error))
                if error.get("code").and_then(ExactValue::as_str).is_some()
                    && error.get("message").and_then(ExactValue::as_str).is_some() =>
            {
                (None, Some(error.clone()))
            }
            _ => {
                return Err(
                    "Door harness reply requires one result or structured error.".to_owned(),
                )
            }
        };
        let calls = reply
            .get("calls")
            .and_then(ExactValue::as_array)
            .ok_or_else(|| "Door harness reply requires a calls array.".to_owned())?;
        Ok(DoorReply {
            result,
            error,
            world: world.clone(),
            calls: self.count_calls(entry_path, calls)?,
        })
    }

    pub fn finish(mut self) {
        // Closing stdin lets a cooperative harness release scenario-local resources.
        self.requests.take();
        let deadline = Instant::now() + Duration::from_millis(100);
        while matches!(self.child.try_wait(), Ok(None)) && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(5));
        }
    }

    fn count_calls(&self, entry_path: &str, calls: &[ExactValue]) -> Result<ExactValue, String> {
        let mut reported = BTreeMap::<&str, u64>::new();
        for event in calls {
            let name = event
                .as_str()
                .ok_or_else(|| "Door harness call events must be names.".to_owned())?;
            if !self.names.contains_key(name) {
                return Err(format!(
                    "Door harness reported undeclared call target {name}."
                ));
            }
            *reported.entry(name).or_default() += 1;
        }

        let filename = entry_path.rsplit('/').next().unwrap_or(entry_path);
        let stem = filename.strip_suffix(".prompt.md").unwrap_or(filename);
        let mut resources = BTreeMap::new();
        let mut internal = BTreeMap::new();
        for (name, call) in &self.names {
            let count = reported.get(name.as_str()).copied().unwrap_or_default();
            let (bucket, key) = match call {
                CallName::Resource(key) => (&mut resources, key.clone()),
                CallName::EntryResource(key) => (&mut resources, format!("{stem}-{key}")),
                CallName::Internal(key) => (&mut internal, key.clone()),
            };
            *bucket.entry(key).or_insert(0) += count;
        }

        let counters = |bucket: BTreeMap<String, u64>| {
            ExactValue::Object(
                bucket
                    .into_iter()
                    .map(|(key, count)| (key, integer(count)))
                    .collect(),
            )
        };
        Ok(object([
            ("resources", counters(resources)),
            ("internal", counters(internal)),
        ]))
    }
}

impl Drop for DoorSession {
    fn drop(&mut self) {
        signal_process_group(self.child.id(), true);
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
