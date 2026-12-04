//! Owner-local command bridge over `RuntimeClient`:
//! `/v1/local-commands/registrations`, `resource_setup`, `/v1/{kind}/{job}/local-commands/connect`,
//! `/pending`, `/{rid}/events` (`poll`, `started`, `reply`), private journal fuse, and `/revoke`.
//! Exact pure-Rust port of `@promptdriven/runtime-client@1.1.4/src/runtime/live-local-bridge.mjs` (`#3687`).

use crate::client::auth::{authenticate, now_epoch_ms, read_gh_token, sha256_hex, RuntimeIdentity};
use crate::client::{capacity_has_feature, CapacityInfo, RuntimeClient};
use crate::live_local::{
    execute_local_command, resolve_executable_on_path, spawn_local_command,
    validate_local_manifest, validate_local_request, LiveLocalError, LiveLocalPorts,
    LocalCommandOutcome,
};
use pdd_infra::fs_safe::write_atomic;
use pdd_infra::redact::{redact_secrets, remember_secret};
use pdd_infra::subprocess::write_stderr_safe;
use percent_encoding::{utf8_percent_encode, AsciiSet, NON_ALPHANUMERIC};

const URI_COMPONENT_ENCODE_SET: &AsciiSet = &NON_ALPHANUMERIC
    .remove(b'-')
    .remove(b'_')
    .remove(b'.')
    .remove(b'~');
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use uuid::Uuid;

const PROTOCOL: &str = "prompt-runtime.local-commands.v1";
const CAPABILITY: &str = "execute-command-v1";
const DEFAULT_HEARTBEAT_INTERVAL_MS: u64 = 10_000;
const OWNER_RECHECK_MIN_INTERVAL_MS: u64 = 5_000;

static BRIDGE_SIGINT_FLAG: AtomicBool = AtomicBool::new(false);

#[cfg(unix)]
extern "C" fn handle_bridge_sigint(_sig: libc::c_int) {
    BRIDGE_SIGINT_FLAG.store(true, Ordering::SeqCst);
}

#[cfg(unix)]
struct SigintGuard {
    prev: libc::sighandler_t,
}

#[cfg(unix)]
impl SigintGuard {
    fn install() -> Self {
        BRIDGE_SIGINT_FLAG.store(false, Ordering::SeqCst);
        // SAFETY: Installs an async-signal-safe handler that only sets an AtomicBool.
        let prev = unsafe {
            libc::signal(
                libc::SIGINT,
                handle_bridge_sigint as *const () as libc::sighandler_t,
            )
        };
        Self { prev }
    }
}

#[cfg(unix)]
impl Drop for SigintGuard {
    fn drop(&mut self) {
        // SAFETY: Restores the previous SIGINT handler captured on install.
        unsafe {
            libc::signal(libc::SIGINT, self.prev);
        }
    }
}

#[cfg(not(unix))]
struct SigintGuard;

#[cfg(not(unix))]
impl SigintGuard {
    fn install() -> Self {
        BRIDGE_SIGINT_FLAG.store(false, Ordering::SeqCst);
        Self
    }
}

pub type OwnerCheckFn = Arc<dyn Fn() -> Option<String> + Send + Sync>;

fn canonical_json_str(value: &Value) -> String {
    match value {
        Value::Array(arr) => {
            let items: Vec<String> = arr.iter().map(canonical_json_str).collect();
            format!("[{}]", items.join(","))
        }
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            let items: Vec<String> = keys
                .into_iter()
                .map(|k| {
                    format!(
                        "{}:{}",
                        serde_json::to_string(k).unwrap_or_default(),
                        canonical_json_str(&map[k])
                    )
                })
                .collect();
            format!("{{{}}}", items.join(","))
        }
        other => serde_json::to_string(other).unwrap_or_else(|_| "null".to_string()),
    }
}

fn canonical_sha256(value: &Value) -> String {
    sha256_hex(canonical_json_str(value).as_bytes())
}

fn is_valid_bridge_id(value: &str) -> bool {
    !value.is_empty()
        && value.len() <= 512
        && value
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
}

fn pct(value: &str) -> String {
    utf8_percent_encode(value, URI_COMPONENT_ENCODE_SET).to_string()
}

pub struct LiveLocalBridgeConfig<'a> {
    pub kind: &'a str,
    pub manifest: &'a Value,
    pub root: &'a Path,
    pub state_dir: &'a Path,
    pub source_sha256: Option<&'a str>,
    pub allow_writes: bool,
    pub terminal: bool,
    pub wait_ms: u64,
    pub env: &'a BTreeMap<String, String>,
}

pub struct LocalCommandBridge {
    kind: String,
    manifest: Value,
    manifest_json: String,
    root: PathBuf,
    journal_dir: PathBuf,
    origin: String,
    owner: String,
    source_sha256: Option<String>,
    allow_writes: bool,
    terminal: bool,
    wait_ms: u64,
    env: BTreeMap<String, String>,
    client_id: String,
    binding_ids: Vec<String>,
    executables: Vec<String>,
    registration_id: String,
    epoch: u64,
    resource_setup: Value,
    records: Mutex<HashMap<String, Value>>,
    closed: Arc<AtomicBool>,
    cancelled: Arc<AtomicBool>,
    heartbeat_failed: Arc<AtomicBool>,
    heartbeat_interval_ms: u64,
    initial_token_hash: String,
    last_owner_check_ms: Mutex<u64>,
    owner_checker: Option<OwnerCheckFn>,
    secrets: Vec<String>,
}

impl LocalCommandBridge {
    pub fn check_capacity_support(
        cap: Option<&CapacityInfo>,
        kind: &str,
    ) -> Result<u64, (i32, String)> {
        let req_kind = format!("owner-local-{kind}-v1");
        if !capacity_has_feature(cap, &req_kind)
            || !capacity_has_feature(cap, "private-live-reports-v1")
        {
            return Err((
                5,
                "This interpreter lacks owner-local execution or private live-report support. Nothing was dispatched."
                    .to_string(),
            ));
        }
        let wait_ms = if capacity_has_feature(cap, "owner-local-longpoll-v1") {
            3_000
        } else {
            0
        };
        Ok(wait_ms)
    }

    pub fn register(
        client: &RuntimeClient,
        cfg: &LiveLocalBridgeConfig<'_>,
    ) -> Result<Self, LiveLocalError> {
        if !matches!(cfg.kind, "check" | "try") || cfg.wait_ms > 20_000 {
            return Err(LiveLocalError::code_only("live-local-bridge-refused"));
        }
        let manifest = validate_local_manifest(cfg.manifest)?;
        let token = client.bearer_token();
        if !token.is_empty() {
            remember_secret(token);
        }
        // Reject manifests whose literals contain secrets.
        if let Some(cmds) = manifest.get("commands").and_then(Value::as_array) {
            for c in cmds {
                if let Some(s) = c
                    .get("stdin")
                    .and_then(|v| v.get("literal"))
                    .and_then(Value::as_str)
                {
                    if redact_secrets(s, &[token.to_string()]) != s {
                        return Err(LiveLocalError::code_only("live-local-sensitive-manifest"));
                    }
                }
                if let Some(argv) = c.get("argv").and_then(Value::as_array) {
                    for a in argv {
                        if let Some(lit) = a.get("literal").and_then(Value::as_str) {
                            if redact_secrets(lit, &[token.to_string()]) != lit {
                                return Err(LiveLocalError::code_only(
                                    "live-local-sensitive-manifest",
                                ));
                            }
                        }
                    }
                }
            }
        }

        let client_id = Uuid::new_v4().to_string();
        let mut binding_set = BTreeSet::new();
        let mut exec_set = BTreeSet::new();
        for c in manifest["commands"].as_array().into_iter().flatten() {
            if let Some(b) = c.get("binding_id").and_then(Value::as_str) {
                binding_set.insert(b.to_string());
            }
            if let Some(e) = c.get("executable").and_then(Value::as_str) {
                exec_set.insert(e.to_string());
            }
        }
        let binding_ids: Vec<String> = binding_set.into_iter().collect();
        let executables: Vec<String> = exec_set.into_iter().collect();

        let reg_payload = serde_json::json!({
            "schema_version": PROTOCOL,
            "capability": CAPABILITY,
            "client_id": client_id,
            "binding_ids": binding_ids,
            "executables": executables,
        });
        let reply = client
            .post_json("/v1/local-commands/registrations", None, &reg_payload)
            .map_err(|_| LiveLocalError::code_only("live-local-transport-failed"))?;
        if reply.status() != 200 {
            return Err(LiveLocalError::code_only("live-local-transport-failed"));
        }
        let reg_doc = reply
            .json()
            .ok_or_else(|| LiveLocalError::code_only("live-local-registration-invalid"))?;
        let (registration_id, epoch) = validate_registration_reply(reg_doc, &client_id, None)?;

        let local_bindings: Vec<Value> = manifest["commands"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|c| {
                let mut fields = c.as_object()?.clone();
                fields.remove("parameters");
                let binding_id = fields.remove("binding_id")?;
                let resource = fields.get("resource")?.clone();
                let operation = fields.get("operation")?.clone();
                let access = fields
                    .get("access")
                    .cloned()
                    .unwrap_or_else(|| Value::String("read".to_string()));
                fields.insert(
                    "schema_version".to_string(),
                    Value::String("prompt-runtime.local-command-binding.v1".to_string()),
                );
                fields.insert("access".to_string(), access);
                Some(serde_json::json!({
                    "binding_id": binding_id,
                    "resource": resource,
                    "operation": operation,
                    "configuration": Value::Object(fields),
                }))
            })
            .collect();

        let resource_setup = serde_json::json!({
            "schema_version": "prompt-runtime.hosted-resource-setup.v1",
            "selection": manifest["selection"],
            "local_bindings": local_bindings,
            "registration_id": registration_id,
        });

        let manifest_json = serde_json::to_string(&manifest).unwrap_or_else(|_| "{}".to_string());
        let journal_dir = cfg.state_dir.join("live-local-journal");
        let _ = fs::create_dir_all(&journal_dir);

        Ok(Self {
            kind: cfg.kind.to_string(),
            manifest,
            manifest_json,
            root: cfg.root.to_path_buf(),
            journal_dir,
            origin: client.origin().to_string(),
            owner: client.login().to_string(),
            source_sha256: cfg.source_sha256.map(String::from),
            allow_writes: cfg.allow_writes,
            terminal: cfg.terminal,
            wait_ms: cfg.wait_ms,
            env: cfg.env.clone(),
            client_id,
            binding_ids,
            executables,
            registration_id,
            epoch,
            resource_setup,
            records: Mutex::new(HashMap::new()),
            closed: Arc::new(AtomicBool::new(false)),
            cancelled: Arc::new(AtomicBool::new(false)),
            heartbeat_failed: Arc::new(AtomicBool::new(false)),
            heartbeat_interval_ms: DEFAULT_HEARTBEAT_INTERVAL_MS,
            initial_token_hash: sha256_hex(token.as_bytes()),
            last_owner_check_ms: Mutex::new(now_epoch_ms()),
            owner_checker: None,
            secrets: vec![token.to_string()],
        })
    }

    pub fn with_owner_checker<F>(mut self, checker: F) -> Self
    where
        F: Fn() -> Option<String> + Send + Sync + 'static,
    {
        self.owner_checker = Some(Arc::new(checker));
        self
    }

    pub fn with_heartbeat_interval_ms(mut self, interval_ms: u64) -> Self {
        self.heartbeat_interval_ms = interval_ms.max(25);
        self
    }

    pub fn cancel_flag(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.cancelled)
    }

    fn is_interrupted(&self) -> bool {
        self.closed.load(Ordering::SeqCst)
            || self.cancelled.load(Ordering::SeqCst)
            || self.heartbeat_failed.load(Ordering::SeqCst)
            || BRIDGE_SIGINT_FLAG.load(Ordering::SeqCst)
    }

    /// Per-request owner check (`live-local-bridge.mjs::ownerCheck`).
    /// Fails closed with `live-local-owner-changed` if the active GitHub login switched.
    pub fn check_owner(&self, client: &RuntimeClient) -> Result<(), LiveLocalError> {
        if self.owner != "unknown" && client.login() != "unknown" && client.login() != self.owner {
            return Err(LiveLocalError::code_only("live-local-owner-changed"));
        }
        if let Some(ref checker) = self.owner_checker {
            if let Some(current) = checker() {
                if current != self.owner {
                    return Err(LiveLocalError::code_only("live-local-owner-changed"));
                }
            }
            return Ok(());
        }
        if self.owner == "unknown" {
            return Ok(());
        }
        // Re-check active gh token at most once every 5s to detect `gh auth switch` without spamming gh.
        let now = now_epoch_ms();
        let should_probe = self
            .last_owner_check_ms
            .lock()
            .ok()
            .is_some_and(|mut last| {
                if now.saturating_sub(*last) >= OWNER_RECHECK_MIN_INTERVAL_MS {
                    *last = now;
                    true
                } else {
                    false
                }
            });
        if should_probe {
            if let Some(tok) = read_gh_token(&self.env) {
                if sha256_hex(tok.as_bytes()) != self.initial_token_hash {
                    match authenticate(&self.env) {
                        Ok(id) if id.login() == self.owner => {}
                        _ => return Err(LiveLocalError::code_only("live-local-owner-changed")),
                    }
                }
            }
        }
        Ok(())
    }

    fn clone_heartbeat_client(&self, client: &RuntimeClient) -> Option<RuntimeClient> {
        RuntimeClient::new(
            self.origin.clone(),
            RuntimeIdentity::new(self.owner.clone(), None, client.bearer_token().to_string()),
            Duration::from_secs(10),
        )
        .ok()
    }

    pub fn attach_resource_setup(&self, req_obj: &mut serde_json::Map<String, Value>) {
        req_obj.insert("resource_setup".to_string(), self.resource_setup.clone());
    }

    pub fn registration_id(&self) -> &str {
        &self.registration_id
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    fn base_path(&self, job_id: &str) -> String {
        format!("/v1/{}/{}/local-commands", self.kind, pct(job_id))
    }

    pub fn heartbeat(&self, client: &RuntimeClient) -> Result<(), LiveLocalError> {
        self.check_owner(client)?;
        let reg_payload = serde_json::json!({
            "schema_version": PROTOCOL,
            "capability": CAPABILITY,
            "client_id": self.client_id,
            "binding_ids": self.binding_ids,
            "executables": self.executables,
        });
        let reply = client
            .post_json("/v1/local-commands/registrations", None, &reg_payload)
            .map_err(|_| LiveLocalError::code_only("live-local-transport-failed"))?;
        if reply.status() != 200 {
            return Err(LiveLocalError::code_only("live-local-transport-failed"));
        }
        let doc = reply
            .json()
            .ok_or_else(|| LiveLocalError::code_only("live-local-registration-invalid"))?;
        validate_registration_reply(
            doc,
            &self.client_id,
            Some((&self.registration_id, self.epoch)),
        )?;
        Ok(())
    }

    pub fn connect(&self, client: &RuntimeClient, job_id: &str) -> Result<(), LiveLocalError> {
        if self.closed.load(Ordering::SeqCst) || !is_valid_bridge_id(job_id) {
            return Err(LiveLocalError::code_only("live-local-bridge-refused"));
        }
        self.check_owner(client)?;
        let path = format!("{}/connect", self.base_path(job_id));
        let payload = serde_json::json!({
            "schema_version": PROTOCOL,
            "capability": CAPABILITY,
            "client_id": self.client_id,
            "binding_ids": self.binding_ids,
        });
        let reply = client
            .post_json(&path, None, &payload)
            .map_err(|_| LiveLocalError::code_only("live-local-transport-failed"))?;
        if reply.status() != 200 {
            return Err(LiveLocalError::code_only("live-local-transport-failed"));
        }
        let Some(obj) = reply.json().and_then(Value::as_object) else {
            return Err(LiveLocalError::code_only("live-local-registration-invalid"));
        };
        if obj.len() != 4
            || obj.get("schema_version").and_then(Value::as_str) != Some(PROTOCOL)
            || obj.get("capability").and_then(Value::as_str) != Some(CAPABILITY)
            || obj.get("client_id").and_then(Value::as_str) != Some(self.client_id.as_str())
            || obj.get("epoch").and_then(Value::as_u64) != Some(self.epoch)
        {
            return Err(LiveLocalError::code_only("live-local-registration-invalid"));
        }
        Ok(())
    }

    pub fn post_event(
        &self,
        client: &RuntimeClient,
        job_id: &str,
        rid: &str,
        action: &str,
        result: Option<&Value>,
    ) -> Result<Value, LiveLocalError> {
        self.check_owner(client)?;
        let path = format!("{}/{}/events", self.base_path(job_id), pct(rid));
        let mut body = Map::new();
        body.insert("session_id".to_string(), Value::String(job_id.to_string()));
        body.insert(
            "client_id".to_string(),
            Value::String(self.client_id.clone()),
        );
        body.insert("epoch".to_string(), Value::Number(self.epoch.into()));
        body.insert("request_id".to_string(), Value::String(rid.to_string()));
        body.insert("action".to_string(), Value::String(action.to_string()));
        if let Some(res) = result {
            body.insert("result".to_string(), res.clone());
        }
        let reply = client
            .post_json(&path, None, &Value::Object(body))
            .map_err(|_| LiveLocalError::code_only("live-local-transport-failed"))?;
        if reply.status() != 200 {
            return Err(LiveLocalError::code_only("live-local-transport-failed"));
        }
        let doc = reply
            .json()
            .cloned()
            .ok_or_else(|| LiveLocalError::code_only("live-local-response-invalid"))?;
        let Some(obj) = doc.as_object() else {
            return Err(LiveLocalError::code_only("live-local-response-invalid"));
        };
        let valid_state = obj.get("state").and_then(Value::as_str).is_some_and(|s| {
            matches!(
                s,
                "queued"
                    | "claimed"
                    | "dispatched"
                    | "cancel_requested"
                    | "completed"
                    | "failed"
                    | "cancelled"
                    | "unknown"
            )
        });
        if obj.len() != 6
            || obj.get("request_id").and_then(Value::as_str) != Some(rid)
            || !valid_state
            || !obj.get("dispatch_permitted").is_some_and(Value::is_boolean)
            || !obj.contains_key("request")
            || !obj.contains_key("outcome")
            || !obj.contains_key("result")
        {
            return Err(LiveLocalError::code_only("live-local-response-invalid"));
        }
        Ok(doc)
    }

    fn read_journal(&self, key: &str) -> Option<Value> {
        if let Ok(guard) = self.records.lock() {
            if let Some(v) = guard.get(key) {
                return Some(v.clone());
            }
        }
        let path = self.journal_dir.join(format!("{key}.json"));
        let raw = fs::read_to_string(path).ok()?;
        serde_json::from_str(&raw).ok()
    }

    fn write_journal(&self, key: &str, value: &Value) -> Result<(), LiveLocalError> {
        let path = self.journal_dir.join(format!("{key}.json"));
        let raw = serde_json::to_string_pretty(value)
            .map_err(|_| LiveLocalError::code_only("live-local-bridge-refused"))?;
        write_atomic(&path, raw.as_bytes())
            .map_err(|_| LiveLocalError::code_only("live-local-bridge-refused"))?;
        if let Ok(mut guard) = self.records.lock() {
            guard.insert(key.to_string(), value.clone());
        }
        Ok(())
    }

    pub fn poll_and_serve_once<F>(
        &self,
        client: &RuntimeClient,
        job_id: &str,
        mut confirm_fn: F,
    ) -> Result<usize, LiveLocalError>
    where
        F: FnMut(&str, &str, &[String]) -> bool,
    {
        self.check_owner(client)?;
        let wait_q = if self.wait_ms > 0 {
            format!("&wait_ms={}", self.wait_ms)
        } else {
            String::new()
        };
        let path = format!(
            "{}/pending?client_id={}&epoch={}{wait_q}",
            self.base_path(job_id),
            pct(&self.client_id),
            self.epoch
        );
        let reply = client
            .get_json(&path, None)
            .map_err(|_| LiveLocalError::code_only("live-local-transport-failed"))?;
        if reply.status() != 200 {
            return Err(LiveLocalError::code_only("live-local-transport-failed"));
        }
        let Some(obj) = reply.json().and_then(Value::as_object) else {
            return Err(LiveLocalError::code_only("live-local-response-invalid"));
        };
        if obj.len() != 1 {
            return Err(LiveLocalError::code_only("live-local-response-invalid"));
        }
        let Some(ids) = obj.get("request_ids").and_then(Value::as_array) else {
            return Err(LiveLocalError::code_only("live-local-response-invalid"));
        };
        if ids.len() > 16 {
            return Err(LiveLocalError::code_only("live-local-response-invalid"));
        }
        let mut rids = Vec::with_capacity(ids.len());
        let mut seen = BTreeSet::new();
        for item in ids {
            let Some(rid) = item.as_str() else {
                return Err(LiveLocalError::code_only("live-local-response-invalid"));
            };
            if !is_valid_bridge_id(rid) || !seen.insert(rid.to_string()) {
                return Err(LiveLocalError::code_only("live-local-response-invalid"));
            }
            rids.push(rid.to_string());
        }
        for rid in &rids {
            self.serve_one(client, job_id, rid, &mut confirm_fn)?;
        }
        Ok(rids.len())
    }

    pub fn serve_one<F>(
        &self,
        client: &RuntimeClient,
        job_id: &str,
        rid: &str,
        confirm_fn: &mut F,
    ) -> Result<(), LiveLocalError>
    where
        F: FnMut(&str, &str, &[String]) -> bool,
    {
        let scope_val =
            serde_json::json!([self.owner, self.origin, self.source_sha256, job_id, rid]);
        let key = canonical_sha256(&scope_val);
        let assoc_val = serde_json::json!([
            self.owner,
            self.origin,
            self.source_sha256,
            canonical_sha256(&self.resource_setup),
            self.client_id,
            self.epoch,
            job_id,
            rid
        ]);
        let association = canonical_sha256(&assoc_val);

        if let Some(old) = self.read_journal(&key) {
            if old.get("scope").and_then(Value::as_str) != Some(key.as_str())
                || old.get("association").and_then(Value::as_str) != Some(association.as_str())
                || old.get("request_id").and_then(Value::as_str) != Some(rid)
            {
                return Err(LiveLocalError::code_only("live-local-journal-conflict"));
            }
            if let Some(res) = old.get("result").filter(|v| !v.is_null()) {
                let _ = self.post_event(client, job_id, rid, "reply", Some(res))?;
            }
            return Ok(());
        }

        let polled = self.post_event(client, job_id, rid, "poll", None)?;
        let st = polled["state"].as_str().unwrap_or("");
        if !matches!(st, "queued" | "claimed")
            || polled["dispatch_permitted"].as_bool() != Some(false)
            || polled["request"].is_null()
            || polled["request"].get("request_id").and_then(Value::as_str) != Some(rid)
        {
            return Err(LiveLocalError::code_only("live-local-response-invalid"));
        }
        let wire = polled["request"].clone();
        let identity = serde_json::json!({
            "scope": key,
            "association": association,
            "request_hash": canonical_sha256(&wire),
            "request_id": rid,
            "attempt_id": wire["attempt_id"],
            "call_id": wire["call_id"],
            "state": "permission-unknown",
        });

        let deliver = |result: &Value| -> Result<bool, LiveLocalError> {
            let mut rec = identity.clone();
            if let Some(obj) = rec.as_object_mut() {
                obj.insert("state".to_string(), Value::String("result".to_string()));
                obj.insert("result".to_string(), result.clone());
            }
            self.write_journal(&key, &rec)?;
            let ans = self.post_event(client, job_id, rid, "reply", Some(result))?;
            let ast = ans["state"].as_str().unwrap_or("");
            if !matches!(ast, "completed" | "failed" | "unknown")
                || canonical_sha256(&ans["result"]) != canonical_sha256(result)
            {
                return Err(LiveLocalError::code_only("live-local-response-invalid"));
            }
            Ok(true)
        };

        let mut permitted = false;
        let exec_res = (|| -> Result<Option<Value>, LiveLocalError> {
            validate_local_request(&self.manifest, &wire)?;
            // Persist uncertainty before asking for one-use permit.
            self.write_journal(&key, &identity)?;
            let wire_json = serde_json::to_string(&wire)
                .map_err(|_| LiveLocalError::code_only("live-local-policy-refused"))?;
            let mut adapter = BridgeExecutionPorts {
                bridge: self,
                client,
                job_id,
                rid,
                key: &key,
                identity: &identity,
                permitted: &mut permitted,
                confirm_fn,
            };
            let executed = execute_local_command(
                "live-local",
                &self.manifest_json,
                &wire_json,
                self.allow_writes,
                self.terminal,
                &mut adapter,
            )?;
            Ok(executed.receipt)
        })();

        match exec_res {
            Ok(Some(receipt)) => {
                let req_id_str = receipt["request_id"].as_str().unwrap_or(rid);
                let call_id_str = receipt["call_id"].as_str().unwrap_or("");
                let status_str = receipt["status"].as_str().unwrap_or("completed");
                write_stderr_safe(&format!(
                    "Local command receipt: {} / {} ({}).\n",
                    redact_secrets(req_id_str, &self.secrets),
                    redact_secrets(call_id_str, &self.secrets),
                    status_str
                ));
                Ok(())
            }
            Ok(None) => Ok(()),
            Err(err) => {
                if self
                    .read_journal(&key)
                    .and_then(|v| v.get("result").cloned())
                    .is_some()
                {
                    return Err(err);
                }
                let status = if err.code() == "live-local-redaction-failed" {
                    "sensitive-output"
                } else if permitted {
                    "unknown"
                } else {
                    "unavailable"
                };
                let reason = match status {
                    "sensitive-output" => "output-suppressed",
                    "unknown" => "outcome-lost",
                    _ => "policy-refused",
                };
                if !permitted
                    && self.read_journal(&key).is_some()
                    && !matches!(
                        err.code(),
                        "live-local-write-denied" | "live-local-policy-refused"
                    )
                {
                    return Err(err);
                }
                let fallback = serde_json::json!({
                    "request_id": rid,
                    "attempt_id": wire["attempt_id"],
                    "call_id": wire["call_id"],
                    "status": status,
                    "outcome": Value::Null,
                    "reason": reason,
                });
                let _ = deliver(&fallback)?;
                Ok(())
            }
        }
    }

    pub(crate) fn can_retry_before_commands(&self) -> bool {
        self.records.lock().is_ok_and(|records| records.is_empty())
    }

    pub fn close(&self, client: &RuntimeClient, active_try_job: Option<&str>) {
        if self.closed.swap(true, Ordering::SeqCst) {
            return;
        }
        if self.kind == "try" {
            if let Some(job) = active_try_job {
                let _ = client.delete_path(
                    &format!("/v1/try/{}", pct(job)),
                    &Uuid::new_v4().to_string(),
                );
            }
        }
        let _ = client.post_json(
            &format!(
                "/v1/local-commands/registrations/{}/revoke",
                pct(&self.registration_id)
            ),
            None,
            &serde_json::json!({}),
        );
    }

    pub fn service_until_job_ends<F>(
        &self,
        client: &RuntimeClient,
        job_id: &str,
        mut confirm_fn: F,
    ) -> Result<Value, LiveLocalError>
    where
        F: FnMut(&str, &str, &[String]) -> bool,
    {
        let _sigint_guard = SigintGuard::install();
        self.connect(client, job_id)?;
        loop {
            if self.is_interrupted() {
                self.close(client, Some(job_id));
                let code = if self.heartbeat_failed.load(Ordering::SeqCst) {
                    "live-local-transport-failed"
                } else {
                    "live-local-interrupted"
                };
                return Err(LiveLocalError::code_only(code));
            }
            self.heartbeat(client)?;
            let run_reply = client
                .get_json(&format!("/v1/runs/{}", pct(job_id)), None)
                .map_err(|_| LiveLocalError::code_only("live-local-job-unverified"))?;
            if run_reply.status() != 200 {
                return Err(LiveLocalError::code_only("live-local-job-unverified"));
            }
            let ans = run_reply
                .json()
                .cloned()
                .ok_or_else(|| LiveLocalError::code_only("live-local-job-unverified"))?;
            let id_ok = ans.get("id").and_then(Value::as_str) == Some(job_id)
                || ans.get("requestId").and_then(Value::as_str) == Some(job_id);
            let cmd_ok = ans
                .get("command")
                .and_then(Value::as_str)
                .is_none_or(|c| c == self.kind);
            if !id_ok || !cmd_ok {
                return Err(LiveLocalError::code_only("live-local-job-unverified"));
            }
            let st = ans.get("state").and_then(Value::as_str).unwrap_or("");
            if self.kind == "check" && !matches!(st, "queued" | "running") {
                return Ok(ans);
            }
            if self.kind == "try"
                && (matches!(st, "failed" | "refused" | "unknown" | "not_run")
                    || matches!(
                        ans.get("result")
                            .and_then(|r| r.get("session"))
                            .and_then(|s| s.get("state"))
                            .and_then(Value::as_str),
                        Some("stopped" | "stopping" | "unknown")
                    ))
            {
                return Ok(ans);
            }
            self.connect(client, job_id)?;
            let served = self.poll_and_serve_once(client, job_id, &mut confirm_fn)?;
            if served == 0 {
                let sleep_ms = if self.wait_ms > 0 { 50 } else { 200 };
                let step = 25u64;
                let mut waited = 0u64;
                while waited < sleep_ms {
                    if self.is_interrupted() {
                        break;
                    }
                    std::thread::sleep(Duration::from_millis(step.min(sleep_ms - waited)));
                    waited += step;
                }
            }
        }
    }
}

struct BridgeExecutionPorts<'a, F> {
    bridge: &'a LocalCommandBridge,
    client: &'a RuntimeClient,
    job_id: &'a str,
    rid: &'a str,
    key: &'a str,
    identity: &'a Value,
    permitted: &'a mut bool,
    confirm_fn: &'a mut F,
}

impl<'a, F> LiveLocalPorts for BridgeExecutionPorts<'a, F>
where
    F: FnMut(&str, &str, &[String]) -> bool,
{
    fn execute_request(&mut self, request: &Value) -> Result<LocalCommandOutcome, LiveLocalError> {
        self.bridge.check_owner(self.client)?;
        let exec_name = request["argv"]
            .as_array()
            .and_then(|a| a.first())
            .and_then(Value::as_str)
            .ok_or_else(|| LiveLocalError::code_only("live-local-policy-refused"))?;
        let resolved = resolve_executable_on_path(exec_name, &self.bridge.env)
            .ok_or_else(|| LiveLocalError::code_only("live-local-executable-unavailable"))?;
        let started =
            self.bridge
                .post_event(self.client, self.job_id, self.rid, "started", None)?;
        if started["state"].as_str() != Some("dispatched")
            || started["dispatch_permitted"].as_bool() != Some(true)
            || !started["request"].is_null()
            || !started["outcome"].is_null()
            || !started["result"].is_null()
        {
            return Err(LiveLocalError::code_only("live-local-permit-unavailable"));
        }
        *self.permitted = true;
        let mut launched = self.identity.clone();
        if let Some(obj) = launched.as_object_mut() {
            obj.insert("state".to_string(), Value::String("launched".to_string()));
        }
        self.bridge.write_journal(self.key, &launched)?;

        // Keep the bridge registration alive with a background 10s heartbeat while long-running
        // local commands execute (up to 120s).
        let stop_hb = Arc::new(AtomicBool::new(false));
        let hb_handle = self
            .bridge
            .clone_heartbeat_client(self.client)
            .map(|hb_client| {
                let stop_flag = Arc::clone(&stop_hb);
                let closed_flag = Arc::clone(&self.bridge.closed);
                let failed_flag = Arc::clone(&self.bridge.heartbeat_failed);
                let interval_ms = self.bridge.heartbeat_interval_ms;
                let client_id = self.bridge.client_id.clone();
                let binding_ids = self.bridge.binding_ids.clone();
                let executables = self.bridge.executables.clone();
                let registration_id = self.bridge.registration_id.clone();
                let epoch = self.bridge.epoch;
                std::thread::spawn(move || {
                    let mut elapsed = 0u64;
                    let tick = 25u64;
                    while !stop_flag.load(Ordering::SeqCst)
                        && !closed_flag.load(Ordering::SeqCst)
                        && !BRIDGE_SIGINT_FLAG.load(Ordering::SeqCst)
                    {
                        std::thread::sleep(Duration::from_millis(tick));
                        elapsed += tick;
                        if elapsed < interval_ms {
                            continue;
                        }
                        elapsed = 0;
                        if stop_flag.load(Ordering::SeqCst) || closed_flag.load(Ordering::SeqCst) {
                            break;
                        }
                        let reg_payload = serde_json::json!({
                            "schema_version": PROTOCOL,
                            "capability": CAPABILITY,
                            "client_id": client_id,
                            "binding_ids": binding_ids,
                            "executables": executables,
                        });
                        let ok = hb_client
                            .post_json("/v1/local-commands/registrations", None, &reg_payload)
                            .ok()
                            .filter(|r| r.status() == 200)
                            .and_then(|r| {
                                r.json().and_then(|d| {
                                    validate_registration_reply(
                                        d,
                                        &client_id,
                                        Some((&registration_id, epoch)),
                                    )
                                    .ok()
                                })
                            })
                            .is_some();
                        if !ok {
                            failed_flag.store(true, Ordering::SeqCst);
                            break;
                        }
                    }
                })
            });

        let exec_out = spawn_local_command(
            &resolved,
            request,
            &self.bridge.root,
            &self.bridge.env,
            &self.bridge.secrets,
        );
        stop_hb.store(true, Ordering::SeqCst);
        if let Some(h) = hb_handle {
            let _ = h.join();
        }
        exec_out
    }

    fn confirm_write(&mut self, binding_id: &str, executable: &str, argv: &[String]) -> bool {
        (self.confirm_fn)(binding_id, executable, argv)
    }

    fn redact(&mut self, text: &str) -> Result<String, LiveLocalError> {
        Ok(redact_secrets(text, &self.bridge.secrets))
    }

    fn deliver_reply(&mut self, result: &Value) -> Result<bool, LiveLocalError> {
        let mut rec = self.identity.clone();
        if let Some(obj) = rec.as_object_mut() {
            obj.insert("state".to_string(), Value::String("result".to_string()));
            obj.insert("result".to_string(), result.clone());
        }
        self.bridge.write_journal(self.key, &rec)?;
        let ans =
            self.bridge
                .post_event(self.client, self.job_id, self.rid, "reply", Some(result))?;
        let ast = ans["state"].as_str().unwrap_or("");
        if !matches!(ast, "completed" | "failed" | "unknown")
            || canonical_sha256(&ans["result"]) != canonical_sha256(result)
        {
            return Err(LiveLocalError::code_only("live-local-response-invalid"));
        }
        Ok(true)
    }
}

fn validate_registration_reply(
    doc: &Value,
    client_id: &str,
    previous: Option<(&str, u64)>,
) -> Result<(String, u64), LiveLocalError> {
    let err = || LiveLocalError::code_only("live-local-registration-invalid");
    let Some(obj) = doc.as_object() else {
        return Err(err());
    };
    if obj.len() != 5
        || obj.get("schema_version").and_then(Value::as_str) != Some(PROTOCOL)
        || obj.get("capability").and_then(Value::as_str) != Some(CAPABILITY)
        || obj.get("client_id").and_then(Value::as_str) != Some(client_id)
    {
        return Err(err());
    }
    let reg_id = obj
        .get("registration_id")
        .and_then(Value::as_str)
        .filter(|s| is_valid_bridge_id(s))
        .ok_or_else(err)?;
    let epoch = obj
        .get("epoch")
        .and_then(Value::as_u64)
        .filter(|&e| e >= 1)
        .ok_or_else(err)?;
    if let Some((prev_id, prev_epoch)) = previous {
        if reg_id != prev_id || epoch != prev_epoch {
            return Err(err());
        }
    }
    Ok((reg_id.to_string(), epoch))
}
