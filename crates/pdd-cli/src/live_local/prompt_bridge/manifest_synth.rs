// Prompt: prompts/cli/live-local.prompt.md

//! Synthesize and narrow `pdd.local-commands.v1` manifests and validate bridged argv policy.

use super::{
    discover_prompt_external_ports, is_runtime_client_forbidden_executable, DiscoveredPromptPort,
};
use crate::live_local::manifest::ValidatedCommandManifest;
use pdd_core::live_local::{is_valid_tool_binary, LiveLocalDeclarations, NeedSpec, SpawnTarget};
use serde_json::{json, Map, Value};
use std::collections::BTreeSet;
use std::path::Path;

/// Auto-synthesize a `pdd.local-commands.v1` JSON manifest (or strictly narrow an explicit
/// prompt-runtime `--command-manifest`) from eligible `pdd.json` `needs` and `.prompt.md` ports.
///
/// Returns `None` when no prompt external port matches an eligible live-local need and no
/// explicit prompt-runtime manifest was provided.
pub fn synthesize_prompt_runtime_manifest(
    repo_root: &Path,
    operands: &[String],
    decl: &LiveLocalDeclarations,
    eligible_need_ids: &BTreeSet<String>,
    explicit_manifest: Option<&ValidatedCommandManifest>,
    narrow_to_decl: bool,
) -> Option<String> {
    // Case 1: Explicit prompt-runtime manifest (`pdd.local-commands.v1` / `pdd.live-local-manifest.v1`).
    if let Some(m) = explicit_manifest {
        if let Some(raw) = m.prompt_runtime_raw_json() {
            if !narrow_to_decl {
                // Manifest-only Prompt Space repo (no `pdd.json` needs): preserve custom resource
                // names (e.g. `workspace.status -> git`, `github.whoami -> gh`) while still
                // enforcing binary validation and the built-in executable denylist.
                return filter_prompt_runtime_manifest_safe_executables(raw);
            }
            // Narrow the explicit manifest strictly to eligible `pdd.json` needs!
            return narrow_prompt_runtime_manifest_to_needs(raw, decl, eligible_need_ids);
        }
    }

    // Case 2: Pure zero-manifest auto-synthesis from `pdd.json` `needs` + `.prompt.md` external ports.
    let discovered = discover_prompt_external_ports(repo_root, operands);
    if discovered.is_empty() || eligible_need_ids.is_empty() {
        return None;
    }

    let mut commands = Map::new();
    for port in &discovered {
        let Some((need_id, spec)) =
            find_matching_eligible_need(&port.resource, decl, eligible_need_ids)
        else {
            continue;
        };
        if let Some(m) = explicit_manifest {
            if !m.allows_need(need_id) {
                continue;
            }
        }
        let Some(cmd_value) = synthesize_command_for_port(need_id, spec, port) else {
            continue;
        };
        let qualified = format!("{}.{}", port.resource, port.operation);
        commands.insert(qualified, cmd_value);
    }

    if commands.is_empty() {
        return None;
    }

    let doc = json!({
        "schema_version": "pdd.local-commands.v1",
        "commands": Value::Object(commands),
    });
    serde_json::to_string_pretty(&doc).ok()
}

fn filter_prompt_runtime_manifest_safe_executables(raw: &str) -> Option<String> {
    let mut parsed: Value = serde_json::from_str(raw).ok()?;
    let schema = parsed
        .get("schema_version")
        .and_then(Value::as_str)
        .unwrap_or("pdd.local-commands.v1")
        .to_string();
    let is_safe_exe =
        |exe: &str| is_valid_tool_binary(exe) && !is_runtime_client_forbidden_executable(exe);

    if schema == "pdd.live-local-manifest.v1" {
        let cmds = parsed.get_mut("commands")?.as_array_mut()?;
        cmds.retain(|c| {
            let exe = c.get("executable").and_then(Value::as_str).unwrap_or("");
            is_safe_exe(exe)
        });
        if cmds.is_empty() {
            return None;
        }
        return serde_json::to_string_pretty(&parsed).ok();
    }

    let cmds = parsed.get_mut("commands")?.as_object_mut()?;
    cmds.retain(|_, spec| {
        let exe = spec
            .as_array()
            .and_then(|a| a.first())
            .or_else(|| {
                spec.as_object()
                    .and_then(|o| o.get("cmd").or_else(|| o.get("argv")))
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
            })
            .and_then(Value::as_str)
            .unwrap_or("");
        is_safe_exe(exe)
    });
    if cmds.is_empty() {
        return None;
    }
    serde_json::to_string_pretty(&parsed).ok()
}

pub(super) fn narrow_prompt_runtime_manifest_to_needs(
    raw: &str,
    decl: &LiveLocalDeclarations,
    eligible_need_ids: &BTreeSet<String>,
) -> Option<String> {
    let mut parsed: Value = serde_json::from_str(raw).ok()?;
    let schema = parsed
        .get("schema_version")
        .and_then(Value::as_str)
        .unwrap_or("pdd.local-commands.v1")
        .to_string();

    let allowed_pair = |res: &str, exe: &str| -> bool {
        if !is_valid_tool_binary(exe) || is_runtime_client_forbidden_executable(exe) {
            return false;
        }
        eligible_need_ids.iter().any(|nid| {
            let Some(spec) = decl.needs().get(nid) else {
                return false;
            };
            need_matches_resource_and_executable(nid, spec, res, exe)
        })
    };

    if schema == "pdd.live-local-manifest.v1" {
        let cmds = parsed.get_mut("commands")?.as_array_mut()?;
        cmds.retain(|c| {
            let res = c.get("resource").and_then(Value::as_str).unwrap_or("");
            let exe = c.get("executable").and_then(Value::as_str).unwrap_or("");
            allowed_pair(res, exe)
        });
        if cmds.is_empty() {
            return None;
        }
        let active_resources: BTreeSet<String> = cmds
            .iter()
            .filter_map(|c| c.get("resource").and_then(Value::as_str).map(String::from))
            .collect();
        if let Some(sel_res) = parsed
            .get_mut("selection")
            .and_then(|s| s.get_mut("resources"))
            .and_then(Value::as_array_mut)
        {
            sel_res.retain(|r| {
                let mode = r.get("mode").and_then(Value::as_str).unwrap_or("");
                let res = r.get("resource").and_then(Value::as_str).unwrap_or("");
                mode != "real" || active_resources.contains(res)
            });
        }
        return serde_json::to_string_pretty(&parsed).ok();
    }

    let cmds = parsed.get_mut("commands")?.as_object_mut()?;
    cmds.retain(|qualified, spec| {
        let res = qualified.split('.').next().unwrap_or("");
        let exe = spec
            .as_array()
            .and_then(|a| a.first())
            .or_else(|| {
                spec.as_object()
                    .and_then(|o| o.get("cmd").or_else(|| o.get("argv")))
                    .and_then(Value::as_array)
                    .and_then(|a| a.first())
            })
            .and_then(Value::as_str)
            .unwrap_or("");
        allowed_pair(res, exe)
    });
    if cmds.is_empty() {
        return None;
    }
    serde_json::to_string_pretty(&parsed).ok()
}

fn need_matches_resource_and_executable(
    need_id: &str,
    spec: &NeedSpec,
    resource: &str,
    executable: &str,
) -> bool {
    match spec {
        NeedSpec::Tool { binary } => {
            let res_ok = resource == need_id || resource == binary;
            let exe_ok = executable == binary;
            res_ok && exe_ok
        }
        NeedSpec::Spawn(SpawnTarget::Image { alias }) => {
            let res_ok = resource == need_id || resource == alias;
            let exe_ok = match alias.as_str() {
                "postgres" => executable == "psql",
                "redis" => executable == "redis-cli",
                "mailpit" | "localstack" => executable == "curl",
                _ => false,
            };
            res_ok && exe_ok
        }
        NeedSpec::Spawn(SpawnTarget::Program { .. }) | NeedSpec::TestApi { .. } => {
            resource == need_id && executable == "curl"
        }
        NeedSpec::Real { .. } | NeedSpec::Unknown { .. } => false,
    }
}

fn find_matching_eligible_need<'a>(
    resource: &str,
    decl: &'a LiveLocalDeclarations,
    eligible_need_ids: &BTreeSet<String>,
) -> Option<(&'a str, &'a NeedSpec)> {
    if eligible_need_ids.contains(resource) {
        if let Some((k, v)) = decl.needs().get_key_value(resource) {
            return Some((k.as_str(), v));
        }
    }
    let mut matches: Vec<(&'a str, &'a NeedSpec)> = Vec::new();
    for (nid, spec) in decl.needs() {
        if !eligible_need_ids.contains(nid) {
            continue;
        }
        match spec {
            NeedSpec::Tool { binary } if binary == resource => matches.push((nid.as_str(), spec)),
            NeedSpec::Spawn(SpawnTarget::Image { alias }) if alias == resource => {
                matches.push((nid.as_str(), spec));
            }
            _ => {}
        }
    }
    if matches.len() == 1 {
        Some(matches[0])
    } else {
        None
    }
}

pub(super) fn synthesize_command_for_port(
    need_id: &str,
    spec: &NeedSpec,
    port: &DiscoveredPromptPort,
) -> Option<Value> {
    let op = port.operation.as_str();
    match spec {
        NeedSpec::Tool { binary } => {
            if !is_valid_tool_binary(binary) || is_runtime_client_forbidden_executable(binary) {
                return None;
            }
            let cmd = match binary.as_str() {
                "git" => match op {
                    "status" => vec!["git".into(), "status".into(), "--short".into()],
                    "branch" | "current_branch" => vec![
                        "git".into(),
                        "rev-parse".into(),
                        "--abbrev-ref".into(),
                        "HEAD".into(),
                    ],
                    "head" | "rev_parse" => {
                        if port.params.iter().any(|p| p == "ref") {
                            vec!["git".into(), "rev-parse".into(), "{ref}".into()]
                        } else {
                            vec!["git".into(), "rev-parse".into(), "HEAD".into()]
                        }
                    }
                    "log" | "recent_commits" => {
                        vec![
                            "git".into(),
                            "log".into(),
                            "-n".into(),
                            "10".into(),
                            "--oneline".into(),
                        ]
                    }
                    "diff" => vec!["git".into(), "diff".into()],
                    "ls_files" | "files" => vec!["git".into(), "ls-files".into()],
                    "show" => vec!["git".into(), "show".into(), "{ref}".into()],
                    "describe" => vec!["git".into(), "describe".into(), "--always".into()],
                    "version" => vec!["git".into(), "--version".into()],
                    // Block config/network/hook-mutating git subcommands from auto-synthesis.
                    "config" | "clone" | "fetch" | "pull" | "push" | "remote" | "submodule"
                    | "alias" | "credential" | "filter_branch" | "filter-branch" => return None,
                    _ => {
                        let mut v = vec!["git".to_string(), op.replace('_', "-")];
                        for p in &port.params {
                            v.push(format!("{{{p}}}"));
                        }
                        return Some(json!({"cmd": v, "access": "write"}));
                    }
                },
                "psql" => match op {
                    "ping" | "health" | "ready" => {
                        vec!["psql".into(), "-tAc".into(), "SELECT 1".into()]
                    }
                    "version" => vec!["psql".into(), "--version".into()],
                    "query" | "select" | "read" | "get" => {
                        let mut params = Map::new();
                        params.insert("sql".into(), json!({"type": "string", "maxLength": 4096}));
                        return Some(json!({
                            "cmd": ["psql", "-tAc", "{sql}"],
                            "params": params
                        }));
                    }
                    _ => {
                        let mut params = Map::new();
                        params.insert("sql".into(), json!({"type": "string", "maxLength": 4096}));
                        return Some(json!({
                            "cmd": ["psql", "-tAc", "{sql}"],
                            "params": params,
                            "access": "write"
                        }));
                    }
                },
                "redis-cli" => match op {
                    "ping" | "health" | "ready" => vec!["redis-cli".into(), "PING".into()],
                    "get" => vec!["redis-cli".into(), "GET".into(), "{key}".into()],
                    "exists" => vec!["redis-cli".into(), "EXISTS".into(), "{key}".into()],
                    "keys" => vec!["redis-cli".into(), "KEYS".into(), "{pattern}".into()],
                    "ttl" => vec!["redis-cli".into(), "TTL".into(), "{key}".into()],
                    "llen" => vec!["redis-cli".into(), "LLEN".into(), "{key}".into()],
                    "scard" => vec!["redis-cli".into(), "SCARD".into(), "{key}".into()],
                    "hget" => vec![
                        "redis-cli".into(),
                        "HGET".into(),
                        "{key}".into(),
                        "{field}".into(),
                    ],
                    "hgetall" => vec!["redis-cli".into(), "HGETALL".into(), "{key}".into()],
                    "version" => vec!["redis-cli".into(), "--version".into()],
                    "set" => {
                        return Some(
                            json!({"cmd": ["redis-cli", "SET", "{key}", "{value}"], "access": "write"}),
                        );
                    }
                    "del" | "delete" => {
                        return Some(
                            json!({"cmd": ["redis-cli", "DEL", "{key}"], "access": "write"}),
                        );
                    }
                    "incr" => {
                        return Some(
                            json!({"cmd": ["redis-cli", "INCR", "{key}"], "access": "write"}),
                        );
                    }
                    "decr" => {
                        return Some(
                            json!({"cmd": ["redis-cli", "DECR", "{key}"], "access": "write"}),
                        );
                    }
                    "hset" => {
                        return Some(
                            json!({"cmd": ["redis-cli", "HSET", "{key}", "{field}", "{value}"], "access": "write"}),
                        );
                    }
                    "lpush" | "rpush" | "sadd" => {
                        return Some(
                            json!({"cmd": ["redis-cli", op.to_ascii_uppercase(), "{key}", "{value}"], "access": "write"}),
                        );
                    }
                    "expire" => {
                        return Some(
                            json!({"cmd": ["redis-cli", "EXPIRE", "{key}", "{seconds}"], "access": "write"}),
                        );
                    }
                    _ => return None,
                },
                "sqlite3" => match op {
                    "version" => vec!["sqlite3".into(), "--version".into()],
                    "query" | "select" | "read" | "get" => {
                        let mut params = Map::new();
                        params.insert("db".into(), json!({"type": "string", "maxLength": 512}));
                        params.insert("sql".into(), json!({"type": "string", "maxLength": 4096}));
                        return Some(json!({
                            "cmd": ["sqlite3", "-safe", "-readonly", "{db}", "{sql}"],
                            "params": params
                        }));
                    }
                    _ => {
                        let mut params = Map::new();
                        params.insert("db".into(), json!({"type": "string", "maxLength": 512}));
                        params.insert("sql".into(), json!({"type": "string", "maxLength": 4096}));
                        return Some(json!({
                            "cmd": ["sqlite3", "-safe", "{db}", "{sql}"],
                            "params": params,
                            "access": "write"
                        }));
                    }
                },
                "curl" => match op {
                    "version" => vec!["curl".into(), "--version".into()],
                    "head" => {
                        let mut params = Map::new();
                        params.insert(
                            "url".into(),
                            json!({"type": "string", "pattern": "^https?://", "maxLength": 2048}),
                        );
                        return Some(json!({
                            "cmd": ["curl", "-fsSI", "{url}"],
                            "params": params
                        }));
                    }
                    _ => {
                        let mut params = Map::new();
                        params.insert(
                            "url".into(),
                            json!({"type": "string", "pattern": "^https?://", "maxLength": 2048}),
                        );
                        return Some(json!({
                            "cmd": ["curl", "-fsS", "{url}"],
                            "params": params
                        }));
                    }
                },
                "gh" => match op {
                    "version" => vec!["gh".into(), "--version".into()],
                    "whoami" => vec![
                        "gh".into(),
                        "api".into(),
                        "user".into(),
                        "--jq".into(),
                        ".login".into(),
                    ],
                    _ => {
                        let mut v = vec!["gh".to_string(), op.replace('_', "-")];
                        for p in &port.params {
                            v.push(format!("{{{p}}}"));
                        }
                        let is_read = matches!(
                            op,
                            "status"
                                | "list"
                                | "ls"
                                | "get"
                                | "show"
                                | "view"
                                | "read"
                                | "info"
                                | "check"
                                | "diff"
                                | "log"
                                | "inspect"
                        );
                        if !is_read {
                            return Some(json!({"cmd": v, "access": "write"}));
                        }
                        v
                    }
                },
                other => match op {
                    "version" => vec![other.into(), "--version".into()],
                    "help" => vec![other.into(), "--help".into()],
                    _ => {
                        let mut v = vec![other.to_string(), op.replace('_', "-")];
                        for p in &port.params {
                            v.push(format!("{{{p}}}"));
                        }
                        let is_read = matches!(
                            op,
                            "status"
                                | "list"
                                | "ls"
                                | "get"
                                | "show"
                                | "read"
                                | "info"
                                | "health"
                                | "ping"
                                | "check"
                                | "diff"
                                | "log"
                                | "inspect"
                                | "whoami"
                        );
                        if !is_read {
                            return Some(json!({"cmd": v, "access": "write"}));
                        }
                        v
                    }
                },
            };
            Some(json!(cmd))
        }
        NeedSpec::Spawn(SpawnTarget::Image { alias }) => match alias.as_str() {
            "postgres" => match op {
                "ping" | "health" | "ready" => Some(json!(["psql", "-tAc", "SELECT 1"])),
                "tables" => Some(json!([
                    "psql",
                    "-tAc",
                    "SELECT tablename FROM pg_tables WHERE schemaname='public'"
                ])),
                "query" | "select" | "read" | "get" => {
                    let mut params = Map::new();
                    params.insert("sql".into(), json!({"type": "string", "maxLength": 4096}));
                    Some(json!({
                        "cmd": ["psql", "-tAc", "{sql}"],
                        "params": params
                    }))
                }
                _ => {
                    let mut params = Map::new();
                    params.insert("sql".into(), json!({"type": "string", "maxLength": 4096}));
                    Some(json!({
                        "cmd": ["psql", "-tAc", "{sql}"],
                        "params": params,
                        "access": "write"
                    }))
                }
            },
            "redis" => match op {
                "ping" | "health" | "ready" => Some(json!(["redis-cli", "PING"])),
                "get" => Some(json!(["redis-cli", "GET", "{key}"])),
                "exists" => Some(json!(["redis-cli", "EXISTS", "{key}"])),
                "keys" => Some(json!(["redis-cli", "KEYS", "{pattern}"])),
                "ttl" => Some(json!(["redis-cli", "TTL", "{key}"])),
                "llen" => Some(json!(["redis-cli", "LLEN", "{key}"])),
                "scard" => Some(json!(["redis-cli", "SCARD", "{key}"])),
                "hget" => Some(json!(["redis-cli", "HGET", "{key}", "{field}"])),
                "hgetall" => Some(json!(["redis-cli", "HGETALL", "{key}"])),
                "set" => Some(
                    json!({"cmd": ["redis-cli", "SET", "{key}", "{value}"], "access": "write"}),
                ),
                "del" | "delete" => {
                    Some(json!({"cmd": ["redis-cli", "DEL", "{key}"], "access": "write"}))
                }
                "incr" => Some(json!({"cmd": ["redis-cli", "INCR", "{key}"], "access": "write"})),
                "decr" => Some(json!({"cmd": ["redis-cli", "DECR", "{key}"], "access": "write"})),
                "hset" => Some(
                    json!({"cmd": ["redis-cli", "HSET", "{key}", "{field}", "{value}"], "access": "write"}),
                ),
                "lpush" | "rpush" | "sadd" => Some(
                    json!({"cmd": ["redis-cli", op.to_ascii_uppercase(), "{key}", "{value}"], "access": "write"}),
                ),
                "expire" => Some(
                    json!({"cmd": ["redis-cli", "EXPIRE", "{key}", "{seconds}"], "access": "write"}),
                ),
                _ => None,
            },
            "mailpit" => match op {
                "messages" | "list" => Some(json!([
                    "curl",
                    "-fsS",
                    format!("http://{need_id}.pdd.local/api/v1/messages")
                ])),
                _ => Some(json!([
                    "curl",
                    "-fsS",
                    format!("http://{need_id}.pdd.local/api/v1/info")
                ])),
            },
            "localstack" => match op {
                "health" | "ping" | "ready" => Some(json!([
                    "curl",
                    "-fsS",
                    format!("http://{need_id}.pdd.local/_localstack/health")
                ])),
                _ => {
                    let mut params = Map::new();
                    params.insert(
                        "url".into(),
                        json!({"type": "string", "maxLength": 2048, "pattern": "^https?://"}),
                    );
                    Some(json!({
                        "cmd": ["curl", "-fsS", "{url}"],
                        "params": params,
                        "access": "write"
                    }))
                }
            },
            _ => None,
        },
        NeedSpec::Spawn(SpawnTarget::Program { ports, .. }) => {
            let first_port = ports.values().next().copied()?;
            if port.params.iter().any(|p| p == "path" || p == "url") {
                let mut params = Map::new();
                params.insert(
                    "url".into(),
                    json!({"type": "string", "maxLength": 2048, "pattern": "^https?://"}),
                );
                Some(json!({
                    "cmd": ["curl", "-fsS", "{url}"],
                    "params": params
                }))
            } else {
                Some(json!([
                    "curl",
                    "-fsS",
                    format!("http://127.0.0.1:{first_port}/health")
                ]))
            }
        }
        NeedSpec::TestApi { hosts, .. } => {
            // Bare `{url}` token satisfies `@promptdriven/runtime-client`'s strict `{param}` validator;
            // our Rust bridge enforces exact declared host prefixes AND routes all `http://`/`https://`
            // calls over `PDD_HTTP_PROXY_SOCKET` for outside-sandbox TLS + key-swap + secret masking.
            let first_host = hosts.first()?;
            if port.params.iter().any(|p| p == "path" || p == "url") {
                let mut params = Map::new();
                params.insert(
                    "url".into(),
                    json!({"type": "string", "maxLength": 2048, "pattern": "^https?://"}),
                );
                Some(json!({
                    "cmd": ["curl", "-fsS", "{url}"],
                    "params": params
                }))
            } else {
                Some(json!(["curl", "-fsS", format!("http://{first_host}/")]))
            }
        }
        NeedSpec::Real { .. } | NeedSpec::Unknown { .. } => None,
    }
}

#[cfg(any(unix, test))]
#[derive(Debug, Clone)]
enum AllowedArgPart {
    Literal(String),
    Argument { http_url_only: bool },
    Template { prefix: String, suffix: String },
}

#[cfg(any(unix, test))]
#[derive(Debug, Clone)]
pub(super) struct AllowedBridgeCommand {
    pub(super) need_id: String,
    pub(super) qualified_port: String,
    executable: String,
    pub(super) is_write: bool,
    allowed_url_prefixes: Vec<String>,
    argv_parts: Vec<AllowedArgPart>,
}

#[cfg(any(unix, test))]
fn url_matches_allowed_prefixes(actual: &str, prefixes: &[String]) -> bool {
    if prefixes.is_empty() {
        return true;
    }
    prefixes.iter().any(|pfx| {
        if let Some(base) = pfx.strip_suffix('/') {
            actual == base || actual.starts_with(pfx)
        } else {
            actual.starts_with(pfx)
        }
    })
}

#[cfg(any(unix, test))]
fn allowed_url_prefixes_for_need(need_id: &str, decl: &LiveLocalDeclarations) -> Vec<String> {
    let Some(spec) = decl.needs().get(need_id) else {
        return Vec::new();
    };
    match spec {
        NeedSpec::TestApi { hosts, .. } => {
            let mut out = Vec::new();
            for h in hosts {
                out.push(format!("http://{h}/"));
                out.push(format!("https://{h}/"));
            }
            out
        }
        NeedSpec::Spawn(SpawnTarget::Image { alias })
            if alias == "localstack" || alias == "mailpit" =>
        {
            vec![format!("http://{need_id}.pdd.local/")]
        }
        NeedSpec::Spawn(SpawnTarget::Program { ports, .. }) => {
            let mut out = Vec::new();
            for &p in ports.values() {
                out.push(format!("http://127.0.0.1:{p}/"));
                out.push(format!("http://localhost:{p}/"));
            }
            out
        }
        _ => Vec::new(),
    }
}

#[cfg(any(unix, test))]
impl AllowedBridgeCommand {
    pub(super) fn matches(&self, argv: &[String]) -> bool {
        if argv.len() != 1 + self.argv_parts.len() {
            return false;
        }
        if argv[0] != self.executable {
            return false;
        }
        for (part, actual) in self.argv_parts.iter().zip(argv.iter().skip(1)) {
            match part {
                AllowedArgPart::Literal(lit) => {
                    if actual != lit {
                        return false;
                    }
                }
                AllowedArgPart::Argument { http_url_only } => {
                    if !is_safe_bridge_arg_value(actual, *http_url_only) {
                        return false;
                    }
                    if *http_url_only
                        && !url_matches_allowed_prefixes(actual, &self.allowed_url_prefixes)
                    {
                        return false;
                    }
                }
                AllowedArgPart::Template { prefix, suffix } => {
                    let Some(rest) = actual.strip_prefix(prefix) else {
                        return false;
                    };
                    let Some(inner) = rest.strip_suffix(suffix) else {
                        return false;
                    };
                    if !is_safe_bridge_arg_value(inner, false) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

#[cfg(any(unix, test))]
fn is_safe_bridge_arg_value(value: &str, http_url_only: bool) -> bool {
    if value.is_empty() || value.len() > 4096 {
        return false;
    }
    if value.starts_with('-') || value.contains('\\') || value.chars().any(|c| c.is_control()) {
        return false;
    }
    if value.split('/').any(|seg| seg == "..") {
        return false;
    }
    if http_url_only {
        return value.starts_with("http://") || value.starts_with("https://");
    }
    if value.starts_with('/') {
        return false;
    }
    true
}

#[cfg(any(unix, test))]
pub(super) fn parse_allowed_bridge_commands(
    manifest_json: &str,
    decl: &LiveLocalDeclarations,
    needed_ids: &[String],
) -> Vec<AllowedBridgeCommand> {
    let Ok(parsed) = serde_json::from_str::<Value>(manifest_json) else {
        return Vec::new();
    };
    let resolve_need_id = |resource: &str, exe: &str| -> String {
        if needed_ids.iter().any(|n| n == resource) {
            if let Some(spec) = decl.needs().get(resource) {
                if need_matches_resource_and_executable(resource, spec, resource, exe) {
                    return resource.to_string();
                }
            }
        }
        let mut matched: Vec<&String> = Vec::new();
        for nid in needed_ids {
            if let Some(spec) = decl.needs().get(nid) {
                if need_matches_resource_and_executable(nid, spec, resource, exe) {
                    matched.push(nid);
                }
            }
        }
        if matched.len() == 1 {
            return matched[0].clone();
        }
        // Fallback for manifest-only Prompt Space runs where synthesized tool need IDs equal the executable.
        for nid in needed_ids {
            if let Some(NeedSpec::Tool { binary }) = decl.needs().get(nid) {
                if binary == exe {
                    return nid.clone();
                }
            }
        }
        resource.to_string()
    };

    let mut out = Vec::new();
    let schema = parsed
        .get("schema_version")
        .and_then(Value::as_str)
        .unwrap_or("pdd.local-commands.v1");

    if schema == "pdd.live-local-manifest.v1" {
        if let Some(cmds) = parsed.get("commands").and_then(Value::as_array) {
            for c in cmds {
                let Some(exe) = c.get("executable").and_then(Value::as_str) else {
                    continue;
                };
                let resource = c.get("resource").and_then(Value::as_str).unwrap_or(exe);
                let params = c.get("parameters").and_then(Value::as_array);
                let mut parts = Vec::new();
                if let Some(argv) = c.get("argv").and_then(Value::as_array) {
                    for item in argv {
                        if let Some(lit) = item.get("literal").and_then(Value::as_str) {
                            parts.push(AllowedArgPart::Literal(lit.to_string()));
                        } else if let Some(arg_name) = item.get("argument").and_then(Value::as_str)
                        {
                            let http_url_only = params
                                .and_then(|arr| {
                                    arr.iter().find(|p| {
                                        p.get("name").and_then(Value::as_str) == Some(arg_name)
                                    })
                                })
                                .and_then(|p| p.get("pattern").and_then(Value::as_str))
                                .is_some_and(|pat| pat.starts_with("^https?://"));
                            parts.push(AllowedArgPart::Argument { http_url_only });
                        }
                    }
                }
                let op = c.get("operation").and_then(Value::as_str).unwrap_or("");
                let qualified_port = if op.is_empty() {
                    resource.to_string()
                } else {
                    format!("{resource}.{op}")
                };
                let is_write = c.get("access").and_then(Value::as_str) == Some("write");
                let resolved_nid = resolve_need_id(resource, exe);
                let allowed_url_prefixes = allowed_url_prefixes_for_need(&resolved_nid, decl);
                out.push(AllowedBridgeCommand {
                    need_id: resolved_nid,
                    qualified_port,
                    executable: exe.to_string(),
                    is_write,
                    allowed_url_prefixes,
                    argv_parts: parts,
                });
            }
        }
        return out;
    }

    if let Some(cmds) = parsed.get("commands").and_then(Value::as_object) {
        for (qualified, spec) in cmds {
            let resource = qualified.split('.').next().unwrap_or("");
            let (argv_arr, params_obj) = if let Some(arr) = spec.as_array() {
                (Some(arr), None)
            } else if let Some(obj) = spec.as_object() {
                (
                    obj.get("cmd")
                        .or_else(|| obj.get("argv"))
                        .and_then(Value::as_array),
                    obj.get("params")
                        .or_else(|| obj.get("parameters"))
                        .and_then(Value::as_object),
                )
            } else {
                (None, None)
            };
            let Some(argv_arr) = argv_arr else {
                continue;
            };
            let Some(exe) = argv_arr.first().and_then(Value::as_str) else {
                continue;
            };
            let mut parts = Vec::new();
            for token in argv_arr.iter().skip(1) {
                let Some(s) = token.as_str() else {
                    continue;
                };
                if let Some(inner) = s.strip_prefix('{').and_then(|t| t.strip_suffix('}')) {
                    let http_url_only = params_obj
                        .and_then(|m| m.get(inner))
                        .and_then(|p| p.get("pattern").and_then(Value::as_str))
                        .is_some_and(|pat| pat.starts_with("^https?://"))
                        || (exe == "curl" && inner == "url");
                    parts.push(AllowedArgPart::Argument { http_url_only });
                } else if let (Some(open), Some(close)) = (s.find('{'), s.rfind('}')) {
                    if open < close {
                        parts.push(AllowedArgPart::Template {
                            prefix: s[..open].to_string(),
                            suffix: s[close + 1..].to_string(),
                        });
                    } else {
                        parts.push(AllowedArgPart::Literal(s.to_string()));
                    }
                } else {
                    parts.push(AllowedArgPart::Literal(s.to_string()));
                }
            }
            let is_write = spec
                .as_object()
                .and_then(|o| o.get("access"))
                .and_then(Value::as_str)
                == Some("write");
            let resolved_nid = resolve_need_id(resource, exe);
            let allowed_url_prefixes = allowed_url_prefixes_for_need(&resolved_nid, decl);
            out.push(AllowedBridgeCommand {
                need_id: resolved_nid,
                qualified_port: qualified.clone(),
                executable: exe.to_string(),
                is_write,
                allowed_url_prefixes,
                argv_parts: parts,
            });
        }
    }
    out
}
