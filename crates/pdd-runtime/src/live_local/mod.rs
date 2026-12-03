//! Owner-local command manifest validation, compilation, policy enforcement, and execution.
//! Exact pure-Rust port of `@promptdriven/runtime-client@1.1.4/src/runtime/live-local.mjs` (`#3687`).

pub mod bridge;

use pdd_infra::redact::redact_secrets;
use pdd_infra::subprocess::run_direct_command;
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const MAX_JSON_BYTES: usize = 2_097_152;
const MAX_STDOUT_STDERR_OUTCOME_BYTES: usize = 1_048_576;

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LiveLocalOptions {
    pub enabled: bool,
    pub command_manifest: Option<String>,
    pub allow_live_writes: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LiveLocalError {
    code: String,
    message: String,
}

impl LiveLocalError {
    pub fn code_only(code: impl Into<String>) -> Self {
        let code = code.into();
        let message = code.clone();
        Self { code, message }
    }

    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
        }
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LocalCommandOutcome {
    pub stdout: String,
    pub stderr: String,
    pub exit_code: Option<i64>,
    pub timed_out: bool,
    pub stdout_truncated: bool,
    pub stderr_truncated: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LocalCommandExecutionResult {
    pub status: String,
    pub private_report: bool,
    pub receipt: Option<Value>,
    pub outcome: Option<LocalCommandOutcome>,
}

pub trait LiveLocalPorts {
    fn execute_request(&mut self, request: &Value) -> Result<LocalCommandOutcome, LiveLocalError>;
    fn confirm_write(&mut self, binding_id: &str, executable: &str, argv: &[String]) -> bool;
    fn redact(&mut self, text: &str) -> Result<String, LiveLocalError>;
    fn deliver_reply(&mut self, result: &Value) -> Result<bool, LiveLocalError>;
}

fn forbidden_exec_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:sh|bash|dash|zsh|fish|cmd|powershell|pwsh|node|nodejs|python[0-9.]*|perl|ruby|php|lua|deno|bun|eval|exec|env|printenv|sudo|doas|xargs)(?:\.exe)?$").expect("re")
    })
}

fn safe_exec_name_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9][A-Za-z0-9_.+-]{0,127}$").expect("re"))
}

fn env_name_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Z][A-Z0-9_]{0,127}$").expect("re"))
}

fn placeholder_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^\{([A-Za-z_][A-Za-z0-9_-]{0,127})\}$").expect("re"))
}

fn int_str_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^-?(?:0|[1-9][0-9]*)$").expect("re"))
}

fn is_valid_text(v: &Value, max: usize) -> bool {
    v.as_str()
        .is_some_and(|s| !s.is_empty() && s.chars().count() <= max && !s.contains('\0'))
}

fn is_safe_string(v: &Value) -> bool {
    v.as_str().is_some_and(|s| !s.contains('\0'))
}

fn is_int_in_range(v: &Value, min: i64, max: i64) -> bool {
    v.as_i64().is_some_and(|n| n >= min && n <= max)
}

fn is_cwd_safe(v: &Value) -> bool {
    let Some(s) = v.as_str() else {
        return false;
    };
    if !is_valid_text(v, 4096) || s.starts_with('/') || s.contains('\\') {
        return false;
    }
    s.split('/').all(|seg| !seg.is_empty() && seg != "..")
}

fn has_exact_shape(v: &Value, required: &[&str], optional: &[&str]) -> bool {
    let Some(obj) = v.as_object() else {
        return false;
    };
    required.iter().all(|k| obj.contains_key(*k))
        && obj
            .keys()
            .all(|k| required.contains(&k.as_str()) || optional.contains(&k.as_str()))
}

const COMMAND_KEYS: &[&str] = &[
    "binding_id",
    "resource",
    "operation",
    "executable",
    "argv",
    "parameters",
    "stdin",
    "cwd",
    "environment",
    "timeout_ms",
    "stdout_limit_bytes",
    "stderr_limit_bytes",
];

const REQUEST_KEYS: &[&str] = &[
    "schema_version",
    "request_id",
    "run_id",
    "action_id",
    "attempt_id",
    "call_id",
    "graph_id",
    "edge_id",
    "resource",
    "operation",
    "binding_id",
    "access",
    "argv",
    "stdin",
    "cwd",
    "environment",
    "timeout_ms",
    "stdout_limit_bytes",
    "stderr_limit_bytes",
];

/// Strict JSON parser that rejects duplicate object keys (matching `parseLocalJson` in `live-local.mjs`).
pub fn parse_local_json(raw: &str, err_code: &str) -> Result<Value, LiveLocalError> {
    if raw.len() > MAX_JSON_BYTES {
        return Err(LiveLocalError::code_only(err_code));
    }
    check_no_duplicate_keys(raw).map_err(|_| LiveLocalError::code_only(err_code))?;
    serde_json::from_str::<Value>(raw).map_err(|_| LiveLocalError::code_only(err_code))
}

struct JsonScanner<'a> {
    bytes: &'a [u8],
    src: &'a str,
    pos: usize,
}

impl<'a> JsonScanner<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            src,
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn parse_string(&mut self) -> Result<String, ()> {
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err(());
        }
        let start = self.pos;
        self.pos += 1;
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b'\\' => {
                    self.pos += 2;
                }
                b'"' => {
                    self.pos += 1;
                    return serde_json::from_str::<String>(&self.src[start..self.pos])
                        .map_err(|_| ());
                }
                _ => self.pos += 1,
            }
        }
        Err(())
    }

    fn scan_value(&mut self) -> Result<(), ()> {
        self.skip_ws();
        match self.bytes.get(self.pos).copied() {
            Some(b'{') => {
                self.pos += 1;
                self.skip_ws();
                let mut seen: HashSet<String> = HashSet::new();
                if self.bytes.get(self.pos) == Some(&b'}') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    self.skip_ws();
                    let key = self.parse_string()?;
                    if !seen.insert(key) {
                        return Err(());
                    }
                    self.skip_ws();
                    if self.bytes.get(self.pos) != Some(&b':') {
                        return Err(());
                    }
                    self.pos += 1;
                    self.scan_value()?;
                    self.skip_ws();
                    match self.bytes.get(self.pos).copied() {
                        Some(b',') => self.pos += 1,
                        Some(b'}') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => return Err(()),
                    }
                }
            }
            Some(b'[') => {
                self.pos += 1;
                self.skip_ws();
                if self.bytes.get(self.pos) == Some(&b']') {
                    self.pos += 1;
                    return Ok(());
                }
                loop {
                    self.scan_value()?;
                    self.skip_ws();
                    match self.bytes.get(self.pos).copied() {
                        Some(b',') => self.pos += 1,
                        Some(b']') => {
                            self.pos += 1;
                            return Ok(());
                        }
                        _ => return Err(()),
                    }
                }
            }
            Some(b'"') => {
                self.parse_string()?;
                Ok(())
            }
            Some(_) => {
                let rest = &self.src[self.pos..];
                static PRIM_RE: OnceLock<Regex> = OnceLock::new();
                let re = PRIM_RE.get_or_init(|| {
                    Regex::new(
                        r"^(?:true|false|null|-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)",
                    )
                    .expect("re")
                });
                let m = re.find(rest).ok_or(())?;
                self.pos += m.end();
                Ok(())
            }
            None => Err(()),
        }
    }
}

fn check_no_duplicate_keys(raw: &str) -> Result<(), ()> {
    let mut scanner = JsonScanner::new(raw);
    scanner.scan_value()?;
    scanner.skip_ws();
    if scanner.pos != raw.len() {
        return Err(());
    }
    Ok(())
}

fn valid_limits(obj: &Map<String, Value>) -> bool {
    obj.get("timeout_ms")
        .is_some_and(|v| is_int_in_range(v, 1, 120_000))
        && obj
            .get("stdout_limit_bytes")
            .is_some_and(|v| is_int_in_range(v, 0, 65_536))
        && obj
            .get("stderr_limit_bytes")
            .is_some_and(|v| is_int_in_range(v, 0, 65_536))
}

fn valid_parameter(p: &Value) -> bool {
    if !has_exact_shape(
        p,
        &["name", "type"],
        &["enum", "pattern", "maxLength", "minimum", "maximum"],
    ) {
        return false;
    }
    let obj = p.as_object().expect("obj");
    if !is_valid_text(&obj["name"], 512) {
        return false;
    }
    let Some(ty) = obj["type"].as_str() else {
        return false;
    };
    if !matches!(ty, "string" | "integer" | "boolean") {
        return false;
    }
    if let Some(en) = obj.get("enum") {
        let Some(arr) = en.as_array() else {
            return false;
        };
        if arr.is_empty() {
            return false;
        }
        let mut seen = HashSet::new();
        for item in arr {
            let ok = match ty {
                "integer" => item.as_i64().is_some(),
                "boolean" => item.is_boolean(),
                "string" => is_safe_string(item),
                _ => false,
            };
            if !ok || !seen.insert(item.to_string()) {
                return false;
            }
        }
    }
    if ty == "string" {
        if obj.contains_key("minimum") || obj.contains_key("maximum") {
            return false;
        }
        if !obj.contains_key("enum")
            && !obj.contains_key("pattern")
            && !obj.contains_key("maxLength")
        {
            return false;
        }
        if let Some(ml) = obj.get("maxLength") {
            if !is_int_in_range(ml, 0, 8192) {
                return false;
            }
        }
        if let Some(pat) = obj.get("pattern") {
            let Some(ps) = pat.as_str() else {
                return false;
            };
            if ps.chars().count() > 512 || Regex::new(ps).is_err() {
                return false;
            }
        }
    } else if obj.contains_key("pattern") || obj.contains_key("maxLength") {
        return false;
    }
    if ty != "integer" && (obj.contains_key("minimum") || obj.contains_key("maximum")) {
        return false;
    }
    let min_v = match obj.get("minimum") {
        Some(v) => match v.as_i64() {
            Some(n) => Some(n),
            None => return false,
        },
        None => None,
    };
    let max_v = match obj.get("maximum") {
        Some(v) => match v.as_i64() {
            Some(n) => Some(n),
            None => return false,
        },
        None => None,
    };
    if let (Some(mn), Some(mx)) = (min_v, max_v) {
        if mn > mx {
            return false;
        }
    }
    true
}

fn is_credential_dump(exec: &str, argv: &[Value]) -> bool {
    let args = argv
        .iter()
        .map(|v| {
            v.get("literal")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_ascii_lowercase()
        })
        .collect::<Vec<_>>()
        .join(" ");

    static CAT_EXEC: OnceLock<Regex> = OnceLock::new();
    static CAT_ARGS: OnceLock<Regex> = OnceLock::new();
    static GH_EXEC: OnceLock<Regex> = OnceLock::new();
    static GH_ARGS: OnceLock<Regex> = OnceLock::new();
    static GIT_EXEC: OnceLock<Regex> = OnceLock::new();
    static GIT_ARGS: OnceLock<Regex> = OnceLock::new();
    static AWS_EXEC: OnceLock<Regex> = OnceLock::new();
    static AWS_ARGS: OnceLock<Regex> = OnceLock::new();
    static GCLOUD_EXEC: OnceLock<Regex> = OnceLock::new();
    static GCLOUD_ARGS: OnceLock<Regex> = OnceLock::new();
    static KUBECTL_EXEC: OnceLock<Regex> = OnceLock::new();
    static KUBECTL_ARGS: OnceLock<Regex> = OnceLock::new();
    static GENERIC_ARGS: OnceLock<Regex> = OnceLock::new();

    let cat_e = CAT_EXEC.get_or_init(|| {
        Regex::new(r"(?i)^(?:cat|head|tail|less|more|strings|base64|xxd|od)(?:\.exe)?$")
            .expect("re")
    });
    let cat_a = CAT_ARGS.get_or_init(|| {
        Regex::new(r"(?i)(?:credentials?|tokens?|secrets?|\.ssh|\.aws|hosts\.yml|\.env|config/gh)")
            .expect("re")
    });
    let gh_e = GH_EXEC.get_or_init(|| Regex::new(r"(?i)^gh(?:\.exe)?$").expect("re"));
    let gh_a = GH_ARGS.get_or_init(|| {
        Regex::new(r"^(?:auth (?:token|status.*--show-token)|api.*(?:authorizations|applications/.*token))").expect("re")
    });
    let git_e = GIT_EXEC.get_or_init(|| Regex::new(r"(?i)^git(?:\.exe)?$").expect("re"));
    let git_a = GIT_ARGS.get_or_init(|| {
        Regex::new(r"(?:^|\s)credential(?:-[a-z-]+)?\s+(?:fill|get)(?:\s|$)|(?:^|\s)config\s+.*(?:credential|token|password|secret|extraheader)").expect("re")
    });
    let aws_e = AWS_EXEC.get_or_init(|| Regex::new(r"(?i)^aws(?:\.exe)?$").expect("re"));
    let aws_a = AWS_ARGS.get_or_init(|| {
        Regex::new(r"(?:^|\s)configure\s+(?:export-credentials|get)(?:\s|$)").expect("re")
    });
    let gc_e = GCLOUD_EXEC.get_or_init(|| Regex::new(r"(?i)^gcloud(?:\.exe)?$").expect("re"));
    let gc_a = GCLOUD_ARGS.get_or_init(|| {
        Regex::new(r"(?:^|\s)auth\s+(?:application-default\s+)?print-(?:access-token|identity-token)(?:\s|$)").expect("re")
    });
    let kb_e = KUBECTL_EXEC.get_or_init(|| Regex::new(r"(?i)^kubectl(?:\.exe)?$").expect("re"));
    let kb_a =
        KUBECTL_ARGS.get_or_init(|| Regex::new(r"(?:^|\s)config\s+view(?:\s|$)").expect("re"));
    let gen_a = GENERIC_ARGS.get_or_init(|| {
        Regex::new(r"(?:^|\s)(?:--show-token|--show-secrets|--print-credentials)(?:\s|$)")
            .expect("re")
    });

    (cat_e.is_match(exec) && cat_a.is_match(&args))
        || (gh_e.is_match(exec) && gh_a.is_match(&args))
        || (git_e.is_match(exec) && git_a.is_match(&args))
        || (aws_e.is_match(exec) && aws_a.is_match(&args))
        || (gc_e.is_match(exec) && gc_a.is_match(&args))
        || (kb_e.is_match(exec) && kb_a.is_match(&args) && args.contains("--raw"))
        || gen_a.is_match(&args)
}

/// Validate a canonical `pdd.live-local-manifest.v1` JSON object.
pub fn validate_local_manifest(m: &Value) -> Result<Value, LiveLocalError> {
    let err = || LiveLocalError::code_only("live-local-manifest-invalid");
    if !has_exact_shape(m, &["schema_version", "selection", "commands"], &[]) {
        return Err(err());
    }
    if m.get("schema_version").and_then(Value::as_str) != Some("pdd.live-local-manifest.v1") {
        return Err(err());
    }
    let sel = &m["selection"];
    if !has_exact_shape(sel, &["schema_version", "resources"], &[])
        || sel.get("schema_version").and_then(Value::as_str)
            != Some("prompt-runtime.resource-selection.v2")
    {
        return Err(err());
    }
    let Some(resources) = sel.get("resources").and_then(Value::as_array) else {
        return Err(err());
    };
    let Some(commands) = m.get("commands").and_then(Value::as_array) else {
        return Err(err());
    };
    if resources.len() > 128 || commands.is_empty() || commands.len() > 512 {
        return Err(err());
    }

    let mut names = HashSet::new();
    for r in resources {
        if !has_exact_shape(r, &["resource", "mode", "location", "binding_id"], &[]) {
            return Err(err());
        }
        if !is_valid_text(&r["resource"], 512) || !is_valid_text(&r["binding_id"], 512) {
            return Err(err());
        }
        let rname = r["resource"].as_str().unwrap_or("");
        if !names.insert(rname.to_string()) {
            return Err(err());
        }
        let pair = format!(
            "{}:{}",
            r["mode"].as_str().unwrap_or(""),
            r["location"].as_str().unwrap_or("")
        );
        if !matches!(pair.as_str(), "fake:simulation" | "real:local") {
            return Err(err());
        }
    }

    let mut identities = HashSet::new();
    let mut pairs = HashSet::new();
    for c in commands {
        if !has_exact_shape(c, COMMAND_KEYS, &["access"]) {
            return Err(err());
        }
        let co = c.as_object().expect("obj");
        if !is_valid_text(&co["binding_id"], 512)
            || !is_valid_text(&co["resource"], 512)
            || !is_valid_text(&co["operation"], 512)
        {
            return Err(err());
        }
        let access = co.get("access").and_then(Value::as_str).unwrap_or("read");
        if !matches!(access, "read" | "write") {
            return Err(err());
        }
        let Some(exec) = co["executable"].as_str() else {
            return Err(err());
        };
        if !safe_exec_name_re().is_match(exec) || forbidden_exec_re().is_match(exec) {
            return Err(err());
        }
        if !valid_limits(co) || !is_cwd_safe(&co["cwd"]) {
            return Err(err());
        }
        if !has_exact_shape(&co["stdin"], &["literal"], &[]) {
            return Err(err());
        }
        let Some(stdin_lit) = co["stdin"]["literal"].as_str() else {
            return Err(err());
        };
        if !is_safe_string(&co["stdin"]["literal"]) || stdin_lit.len() > 131_072 {
            return Err(err());
        }
        let Some(env_arr) = co["environment"].as_array() else {
            return Err(err());
        };
        if env_arr.len() > 64 {
            return Err(err());
        }
        let mut env_seen = HashSet::new();
        for ev in env_arr {
            let Some(es) = ev.as_str() else {
                return Err(err());
            };
            if !env_name_re().is_match(es) || !env_seen.insert(es) {
                return Err(err());
            }
        }
        let Some(params) = co["parameters"].as_array() else {
            return Err(err());
        };
        if params.len() > 127 {
            return Err(err());
        }
        let mut param_names = HashSet::new();
        for p in params {
            if !valid_parameter(p) {
                return Err(err());
            }
            let pname = p["name"].as_str().unwrap_or("");
            if !param_names.insert(pname.to_string()) {
                return Err(err());
            }
        }
        let Some(argv) = co["argv"].as_array() else {
            return Err(err());
        };
        if argv.len() > 127 {
            return Err(err());
        }

        let res_name = co["resource"].as_str().unwrap_or("");
        let bind_id = co["binding_id"].as_str().unwrap_or("");
        let op_name = co["operation"].as_str().unwrap_or("");
        let selected = resources
            .iter()
            .find(|r| r["resource"].as_str() == Some(res_name));
        let Some(sel_res) = selected else {
            return Err(err());
        };
        if sel_res["mode"].as_str() != Some("real")
            || sel_res["location"].as_str() != Some("local")
            || sel_res["binding_id"].as_str() != Some(bind_id)
        {
            return Err(err());
        }

        if !identities.insert((
            bind_id.to_string(),
            res_name.to_string(),
            op_name.to_string(),
        )) || !pairs.insert((res_name.to_string(), op_name.to_string()))
        {
            return Err(err());
        }

        let mut used = Vec::new();
        let mut used_set = HashSet::new();
        for a in argv {
            if has_exact_shape(a, &["literal"], &[]) {
                let Some(lit) = a["literal"].as_str() else {
                    return Err(err());
                };
                if !is_safe_string(&a["literal"]) || lit.len() > 8192 {
                    return Err(err());
                }
            } else if has_exact_shape(a, &["argument"], &[]) {
                let Some(arg_name) = a["argument"].as_str() else {
                    return Err(err());
                };
                if !param_names.contains(arg_name) || !used_set.insert(arg_name.to_string()) {
                    return Err(err());
                }
                used.push(arg_name.to_string());
            } else {
                return Err(err());
            }
        }
        if used.len() != params.len() || is_credential_dump(exec, argv) {
            return Err(err());
        }
    }

    for r in resources {
        if r["mode"].as_str() == Some("real") {
            let rname = r["resource"].as_str().unwrap_or("");
            if !commands
                .iter()
                .any(|c| c["resource"].as_str() == Some(rname))
            {
                return Err(err());
            }
        }
    }
    Ok(m.clone())
}

/// Compile either canonical `pdd.live-local-manifest.v1` or shorthand `pdd.local-commands.v1`
/// into a validated `pdd.live-local-manifest.v1`.
pub fn compile_local_manifest(
    config: &Value,
    simulated_resources: &[String],
) -> Result<Value, LiveLocalError> {
    let err = || LiveLocalError::code_only("live-local-manifest-invalid");
    let Some(cfg_obj) = config.as_object() else {
        return Err(err());
    };
    if cfg_obj.get("schema_version").and_then(Value::as_str) == Some("pdd.live-local-manifest.v1") {
        return validate_local_manifest(config);
    }
    if !has_exact_shape(
        config,
        &["commands"],
        &["schema_version", "simulated_resources"],
    ) {
        return Err(err());
    }
    if let Some(sv) = cfg_obj.get("schema_version") {
        if sv.as_str() != Some("pdd.local-commands.v1") {
            return Err(err());
        }
    }
    let Some(cmd_map) = cfg_obj.get("commands").and_then(Value::as_object) else {
        return Err(err());
    };
    if cmd_map.is_empty() {
        return Err(err());
    }

    let mut sim_input: Vec<String> = Vec::new();
    if let Some(sr) = cfg_obj.get("simulated_resources") {
        let Some(arr) = sr.as_array() else {
            return Err(err());
        };
        for item in arr {
            if !is_valid_text(item, 512) {
                return Err(err());
            }
            sim_input.push(item.as_str().unwrap_or("").to_string());
        }
    }
    for extra in simulated_resources {
        if extra.is_empty() || extra.chars().count() > 512 || extra.contains('\0') {
            return Err(err());
        }
        sim_input.push(extra.clone());
    }

    let allowed_entry_keys: &[&str] = &[
        "cmd",
        "argv",
        "access",
        "binding_id",
        "cwd",
        "env",
        "environment",
        "stdin",
        "timeout_ms",
        "stdout_limit_bytes",
        "stderr_limit_bytes",
        "params",
    ];
    let mut bindings_by_resource: BTreeMap<String, Option<String>> = BTreeMap::new();
    let mut commands: Vec<Map<String, Value>> = Vec::new();

    for (qualified, spec) in cmd_map {
        let Some(dot) = qualified.find('.') else {
            return Err(err());
        };
        if dot == 0 || dot == qualified.len() - 1 {
            return Err(err());
        }
        let resource = &qualified[..dot];
        let operation = &qualified[dot + 1..];

        let entry_val = if spec.is_array() {
            serde_json::json!({ "cmd": spec })
        } else {
            spec.clone()
        };
        let Some(entry) = entry_val.as_object() else {
            return Err(err());
        };
        if !entry
            .keys()
            .all(|k| allowed_entry_keys.contains(&k.as_str()))
        {
            return Err(err());
        }
        let Some(tokens) = entry
            .get("cmd")
            .or_else(|| entry.get("argv"))
            .and_then(Value::as_array)
        else {
            return Err(err());
        };
        if tokens.is_empty() || !tokens.iter().all(is_safe_string) {
            return Err(err());
        }
        let executable = tokens[0].as_str().unwrap_or("");
        if executable.contains('{') || executable.contains('}') {
            return Err(err());
        }
        bindings_by_resource
            .entry(resource.to_string())
            .or_insert(None);
        if let Some(bid) = entry.get("binding_id") {
            if !is_valid_text(bid, 512) {
                return Err(err());
            }
            let bid_str = bid.as_str().unwrap_or("").to_string();
            let slot = bindings_by_resource.get_mut(resource).expect("inserted");
            if let Some(ref existing) = slot {
                if existing != &bid_str {
                    return Err(err());
                }
            } else {
                *slot = Some(bid_str);
            }
        }

        let param_overrides = match entry.get("params") {
            None => Map::new(),
            Some(v) => match v.as_object() {
                Some(o) => o.clone(),
                None => return Err(err()),
            },
        };

        let mut argv: Vec<Value> = Vec::new();
        let mut param_names: Vec<String> = Vec::new();
        for tok in &tokens[1..] {
            let s = tok.as_str().unwrap_or("");
            if let Some(caps) = placeholder_re().captures(s) {
                let pname = caps[1].to_string();
                argv.push(serde_json::json!({ "argument": pname }));
                param_names.push(pname);
            } else if s.contains('{') || s.contains('}') {
                return Err(err());
            } else {
                argv.push(serde_json::json!({ "literal": s }));
            }
        }
        if param_overrides.keys().any(|k| !param_names.contains(k)) {
            return Err(err());
        }

        let mut parameters: Vec<Value> = Vec::new();
        for pname in &param_names {
            let mut base = Map::new();
            base.insert("name".to_string(), Value::String(pname.clone()));
            base.insert("type".to_string(), Value::String("string".to_string()));
            if let Some(raw_override) = param_overrides.get(pname) {
                let Some(ov_obj) = raw_override.as_object() else {
                    return Err(err());
                };
                for (k, v) in ov_obj {
                    base.insert(k.clone(), v.clone());
                }
            }
            if base.get("type").and_then(Value::as_str) == Some("string")
                && !base.contains_key("enum")
                && !base.contains_key("pattern")
                && !base.contains_key("maxLength")
            {
                base.insert("maxLength".to_string(), Value::Number(512.into()));
            }
            parameters.push(Value::Object(base));
        }

        let env_list = entry
            .get("environment")
            .or_else(|| entry.get("env"))
            .cloned()
            .unwrap_or_else(|| Value::Array(Vec::new()));
        let stdin_val = match entry.get("stdin") {
            None => serde_json::json!({ "literal": "" }),
            Some(Value::String(s)) => serde_json::json!({ "literal": s }),
            Some(other) => other.clone(),
        };

        let mut cmd = Map::new();
        cmd.insert("binding_id".to_string(), Value::String(String::new()));
        cmd.insert("resource".to_string(), Value::String(resource.to_string()));
        cmd.insert(
            "operation".to_string(),
            Value::String(operation.to_string()),
        );
        cmd.insert(
            "access".to_string(),
            entry
                .get("access")
                .cloned()
                .unwrap_or_else(|| Value::String("read".to_string())),
        );
        cmd.insert(
            "executable".to_string(),
            Value::String(executable.to_string()),
        );
        cmd.insert("argv".to_string(), Value::Array(argv));
        cmd.insert("parameters".to_string(), Value::Array(parameters));
        cmd.insert("stdin".to_string(), stdin_val);
        cmd.insert(
            "cwd".to_string(),
            entry
                .get("cwd")
                .cloned()
                .unwrap_or_else(|| Value::String(".".to_string())),
        );
        cmd.insert("environment".to_string(), env_list);
        cmd.insert(
            "timeout_ms".to_string(),
            entry
                .get("timeout_ms")
                .cloned()
                .unwrap_or_else(|| Value::Number(30_000.into())),
        );
        cmd.insert(
            "stdout_limit_bytes".to_string(),
            entry
                .get("stdout_limit_bytes")
                .cloned()
                .unwrap_or_else(|| Value::Number(16_384.into())),
        );
        cmd.insert(
            "stderr_limit_bytes".to_string(),
            entry
                .get("stderr_limit_bytes")
                .cloned()
                .unwrap_or_else(|| Value::Number(16_384.into())),
        );
        commands.push(cmd);
    }

    let resolved_bindings: BTreeMap<String, String> = bindings_by_resource
        .into_iter()
        .map(|(res, explicit)| {
            let bid = explicit.unwrap_or_else(|| format!("local-{res}"));
            (res, bid)
        })
        .collect();
    for cmd in &mut commands {
        let rname = cmd["resource"].as_str().unwrap_or("");
        if let Some(bid) = resolved_bindings.get(rname) {
            cmd.insert("binding_id".to_string(), Value::String(bid.clone()));
        }
    }

    let mut resources: Vec<Value> = resolved_bindings
        .iter()
        .map(|(res, bid)| {
            serde_json::json!({
                "resource": res,
                "mode": "real",
                "location": "local",
                "binding_id": bid,
            })
        })
        .collect();
    let mut seen_sim = HashSet::new();
    for sim in sim_input {
        if !resolved_bindings.contains_key(&sim) && seen_sim.insert(sim.clone()) {
            resources.push(serde_json::json!({
                "resource": sim,
                "mode": "fake",
                "location": "simulation",
                "binding_id": format!("sim-{sim}"),
            }));
        }
    }

    let compiled = serde_json::json!({
        "schema_version": "pdd.live-local-manifest.v1",
        "selection": {
            "schema_version": "prompt-runtime.resource-selection.v2",
            "resources": resources,
        },
        "commands": commands.into_iter().map(Value::Object).collect::<Vec<_>>(),
    });
    validate_local_manifest(&compiled)
}

fn matches_parameter(param: &Value, raw: &str) -> bool {
    let ty = param.get("type").and_then(Value::as_str).unwrap_or("");
    let parsed_val = match ty {
        "integer" => {
            if !int_str_re().is_match(raw) {
                return false;
            }
            let Ok(n) = raw.parse::<i64>() else {
                return false;
            };
            if n.to_string() != raw {
                return false;
            }
            if let Some(mn) = param.get("minimum").and_then(Value::as_i64) {
                if n < mn {
                    return false;
                }
            }
            if let Some(mx) = param.get("maximum").and_then(Value::as_i64) {
                if n > mx {
                    return false;
                }
            }
            Value::Number(n.into())
        }
        "boolean" => match raw {
            "true" => Value::Bool(true),
            "false" => Value::Bool(false),
            _ => return false,
        },
        "string" => {
            if raw.contains('\0')
                || raw.starts_with('-')
                || raw.contains('\\')
                || raw.starts_with('/')
                || raw.split('/').any(|seg| seg == "..")
            {
                return false;
            }
            if let Some(ml) = param.get("maxLength").and_then(Value::as_u64) {
                if raw.chars().count() as u64 > ml {
                    return false;
                }
            }
            if let Some(pat) = param.get("pattern").and_then(Value::as_str) {
                if Regex::new(pat).map(|re| !re.is_match(raw)).unwrap_or(true) {
                    return false;
                }
            }
            Value::String(raw.to_string())
        }
        _ => return false,
    };

    if let Some(en) = param.get("enum").and_then(Value::as_array) {
        if !en.contains(&parsed_val) {
            return false;
        }
    }
    true
}

/// Validate an incoming server `prompt-runtime.local-command-request.v1` strictly against the manifest.
pub fn validate_local_request(manifest: &Value, req: &Value) -> Result<Value, LiveLocalError> {
    validate_local_manifest(manifest)?;
    let refuse = || LiveLocalError::code_only("live-local-policy-refused");
    if !has_exact_shape(req, REQUEST_KEYS, &[]) {
        return Err(refuse());
    }
    let ro = req.as_object().expect("obj");
    if ro["schema_version"].as_str() != Some("prompt-runtime.local-command-request.v1") {
        return Err(refuse());
    }
    for key in [
        "request_id",
        "run_id",
        "action_id",
        "attempt_id",
        "call_id",
        "graph_id",
        "edge_id",
        "resource",
        "operation",
        "binding_id",
    ] {
        if !is_valid_text(&ro[key], 512) {
            return Err(refuse());
        }
    }
    let access = ro["access"].as_str().unwrap_or("");
    if !matches!(access, "read" | "write") {
        return Err(refuse());
    }
    let Some(argv) = ro["argv"].as_array() else {
        return Err(refuse());
    };
    if argv.is_empty() || argv.len() > 128 {
        return Err(refuse());
    }
    let mut total_argv_bytes = 0usize;
    for a in argv {
        let Some(s) = a.as_str() else {
            return Err(refuse());
        };
        if !is_safe_string(a) || s.len() > 8192 {
            return Err(refuse());
        }
        total_argv_bytes += s.len();
    }
    if total_argv_bytes > 65_536 {
        return Err(refuse());
    }
    let Some(stdin_str) = ro["stdin"].as_str() else {
        return Err(refuse());
    };
    if !is_safe_string(&ro["stdin"]) || stdin_str.len() > 131_072 {
        return Err(refuse());
    }
    if !is_cwd_safe(&ro["cwd"]) || !valid_limits(ro) {
        return Err(refuse());
    }
    let Some(env_arr) = ro["environment"].as_array() else {
        return Err(refuse());
    };
    if env_arr.len() > 64 {
        return Err(refuse());
    }
    let mut env_seen = HashSet::new();
    for ev in env_arr {
        let Some(es) = ev.as_str() else {
            return Err(refuse());
        };
        if !env_name_re().is_match(es) || !env_seen.insert(es) {
            return Err(refuse());
        }
    }

    let commands = manifest["commands"].as_array().ok_or_else(refuse)?;
    let cmd = commands
        .iter()
        .find(|c| {
            c["binding_id"] == ro["binding_id"]
                && c["resource"] == ro["resource"]
                && c["operation"] == ro["operation"]
        })
        .ok_or_else(refuse)?;
    let expected_access = cmd.get("access").and_then(Value::as_str).unwrap_or("read");
    let cmd_argv = cmd["argv"].as_array().ok_or_else(refuse)?;
    let cmd_params = cmd["parameters"].as_array().ok_or_else(refuse)?;
    if access != expected_access
        || argv[0].as_str() != cmd["executable"].as_str()
        || argv.len() != cmd_argv.len() + 1
        || ro["stdin"] != cmd["stdin"]["literal"]
        || ro["cwd"] != cmd["cwd"]
        || ro["environment"] != cmd["environment"]
        || ro["timeout_ms"] != cmd["timeout_ms"]
        || ro["stdout_limit_bytes"] != cmd["stdout_limit_bytes"]
        || ro["stderr_limit_bytes"] != cmd["stderr_limit_bytes"]
    {
        return Err(refuse());
    }

    for (idx, spec) in cmd_argv.iter().enumerate() {
        let got = argv[idx + 1].as_str().ok_or_else(refuse)?;
        if let Some(lit) = spec.get("literal").and_then(Value::as_str) {
            if got != lit {
                return Err(refuse());
            }
        } else if let Some(arg_name) = spec.get("argument").and_then(Value::as_str) {
            let param = cmd_params
                .iter()
                .find(|p| p.get("name").and_then(Value::as_str) == Some(arg_name))
                .ok_or_else(refuse)?;
            if !matches_parameter(param, got) {
                return Err(refuse());
            }
        } else {
            return Err(refuse());
        }
    }

    Ok(req.clone())
}

/// Truncate UTF-8 text cleanly at a character boundary not exceeding `limit` bytes.
pub fn truncate_local_text(value: &str, limit: usize) -> (String, bool) {
    let bytes = value.as_bytes();
    if bytes.len() <= limit {
        return (value.to_string(), false);
    }
    let mut end = limit;
    while end > 0 && (bytes[end] & 0xc0) == 0x80 {
        end -= 1;
    }
    let truncated = String::from_utf8_lossy(&bytes[..end]).into_owned();
    (truncated, true)
}

/// Execute one owner-local command request under full manifest/write-consent/redaction/delivery rules.
pub fn execute_local_command(
    mode: &str,
    manifest_json: &str,
    request_json: &str,
    allow_writes: bool,
    terminal: bool,
    ports: &mut dyn LiveLocalPorts,
) -> Result<LocalCommandExecutionResult, LiveLocalError> {
    if mode == "simulated" {
        return Ok(LocalCommandExecutionResult {
            status: "simulated".to_string(),
            private_report: false,
            receipt: None,
            outcome: None,
        });
    }
    if mode != "live-local" {
        return Err(LiveLocalError::code_only("live-local-policy-refused"));
    }
    let manifest_val = parse_local_json(manifest_json, "live-local-manifest-invalid")?;
    let manifest = validate_local_manifest(&manifest_val)?;
    let req_val = parse_local_json(request_json, "live-local-policy-refused")?;
    let request = validate_local_request(&manifest, &req_val)?;

    let access = request["access"].as_str().unwrap_or("read");
    let argv: Vec<String> = request["argv"]
        .as_array()
        .map(|a| {
            a.iter()
                .filter_map(Value::as_str)
                .map(String::from)
                .collect()
        })
        .unwrap_or_default();

    if access == "write" {
        if !allow_writes || !terminal {
            return Err(LiveLocalError::code_only("live-local-write-denied"));
        }
        let binding_id = request["binding_id"].as_str().unwrap_or("");
        let executable = argv.first().map(String::as_str).unwrap_or("");
        if !ports.confirm_write(binding_id, executable, &argv) {
            return Err(LiveLocalError::code_only("live-local-write-denied"));
        }
    }

    let mut outcome = ports
        .execute_request(&request)
        .map_err(|_| LiveLocalError::code_only("live-local-outcome-unknown"))?;
    if outcome.stdout.contains('\0')
        || outcome.stderr.contains('\0')
        || outcome.stdout.len() > MAX_STDOUT_STDERR_OUTCOME_BYTES
        || outcome.stderr.len() > MAX_STDOUT_STDERR_OUTCOME_BYTES
        || (outcome.timed_out && outcome.exit_code.is_some())
        || (!outcome.timed_out && outcome.exit_code.is_none())
    {
        return Err(LiveLocalError::code_only("live-local-outcome-unknown"));
    }

    let stdout_limit = request["stdout_limit_bytes"].as_u64().unwrap_or(16_384) as usize;
    let stderr_limit = request["stderr_limit_bytes"].as_u64().unwrap_or(16_384) as usize;

    let safe_out = ports
        .redact(&outcome.stdout)
        .map_err(|_| LiveLocalError::code_only("live-local-redaction-failed"))?;
    let (cut_out, trunc_out) = truncate_local_text(&safe_out, stdout_limit);
    outcome.stdout = cut_out;
    outcome.stdout_truncated = outcome.stdout_truncated || trunc_out;

    let safe_err = ports
        .redact(&outcome.stderr)
        .map_err(|_| LiveLocalError::code_only("live-local-redaction-failed"))?;
    let (cut_err, trunc_err) = truncate_local_text(&safe_err, stderr_limit);
    outcome.stderr = cut_err;
    outcome.stderr_truncated = outcome.stderr_truncated || trunc_err;

    let status = if outcome.timed_out {
        "timed_out"
    } else {
        "completed"
    };
    let result_payload = serde_json::json!({
        "request_id": request["request_id"],
        "attempt_id": request["attempt_id"],
        "call_id": request["call_id"],
        "status": status,
        "outcome": outcome,
    });

    let accepted = ports
        .deliver_reply(&result_payload)
        .map_err(|_| LiveLocalError::code_only("live-local-outcome-unknown"))?;
    if !accepted {
        return Err(LiveLocalError::code_only("live-local-outcome-unknown"));
    }

    Ok(LocalCommandExecutionResult {
        status: status.to_string(),
        private_report: true,
        receipt: Some(serde_json::json!({
            "request_id": request["request_id"],
            "call_id": request["call_id"],
            "status": status,
        })),
        outcome: Some(outcome),
    })
}

/// Interactive terminal confirmation requiring exact `yes` input for owner-local write commands.
pub fn prompt_terminal_write_confirmation(
    binding_id: &str,
    executable: &str,
    argv: &[String],
) -> bool {
    if !std::io::IsTerminal::is_terminal(&io::stdin())
        || !std::io::IsTerminal::is_terminal(&io::stderr())
    {
        return false;
    }
    let mut err = io::stderr();
    let _ = writeln!(
        err,
        "Confirm live-local WRITE command for binding {binding_id}: {} {}",
        executable,
        argv.get(1..).unwrap_or(&[]).join(" ")
    );
    let _ = write!(
        err,
        "Type exact \"yes\" to allow this single write command: "
    );
    let _ = err.flush();
    let mut line = String::new();
    if io::stdin().lock().read_line(&mut line).is_err() {
        return false;
    }
    line.trim() == "yes"
}

/// Check if the command manifest file overlaps any uploaded repository source file.
pub fn manifest_is_in_source(manifest_path: &Path, root: &Path, uploaded_paths: &[String]) -> bool {
    let real_manifest =
        fs::canonicalize(manifest_path).unwrap_or_else(|_| manifest_path.to_path_buf());
    let real_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    for rel in uploaded_paths {
        let candidate = real_root.join(rel);
        let real_cand = fs::canonicalize(&candidate).unwrap_or(candidate);
        if real_cand == real_manifest {
            return true;
        }
    }
    false
}

/// Resolve an executable name along `PATH` (returning an absolute path, never a relative one).
pub fn resolve_executable_on_path(
    executable: &str,
    env: &BTreeMap<String, String>,
) -> Option<PathBuf> {
    if executable.contains('/') || executable.contains('\\') || executable.is_empty() {
        return None;
    }
    let path_var = env
        .get("PATH")
        .cloned()
        .or_else(|| std::env::var("PATH").ok())?;
    for dir in std::env::split_paths(&path_var) {
        if !dir.is_absolute() {
            continue;
        }
        let cand = dir.join(executable);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// Execute a validated owner-local command directly (no shell) with bounded env and timeout.
pub fn spawn_local_command(
    resolved_executable: &Path,
    request: &Value,
    root: &Path,
    host_env: &BTreeMap<String, String>,
    extra_secrets: &[String],
) -> Result<LocalCommandOutcome, LiveLocalError> {
    let argv: Vec<String> = request["argv"]
        .as_array()
        .map(|a| {
            a.iter()
                .filter_map(Value::as_str)
                .map(String::from)
                .collect()
        })
        .unwrap_or_default();
    if argv.is_empty() {
        return Err(LiveLocalError::code_only("live-local-policy-refused"));
    }
    let cwd_rel = request["cwd"].as_str().unwrap_or(".");
    let work_dir = if cwd_rel == "." {
        root.to_path_buf()
    } else {
        root.join(cwd_rel)
    };
    let timeout_ms = request["timeout_ms"].as_u64().unwrap_or(30_000);
    let mut env = BTreeMap::new();
    if let Some(p) = host_env.get("PATH") {
        env.insert("PATH".to_string(), p.clone());
    }
    if let Some(names) = request["environment"].as_array() {
        for n in names {
            if let Some(key) = n.as_str() {
                if let Some(val) = host_env.get(key) {
                    env.insert(key.to_string(), val.clone());
                }
            }
        }
    }
    let exec_str = resolved_executable.to_string_lossy().into_owned();
    let out = run_direct_command(&exec_str, &argv[1..], &work_dir, &env, timeout_ms);
    if out.spawn_error().is_some() {
        return Err(LiveLocalError::code_only("live-local-outcome-unknown"));
    }
    let stdout = redact_secrets(out.stdout(), extra_secrets);
    let stderr = redact_secrets(out.stderr(), extra_secrets);
    let timed_out = out.timed_out();
    let exit_code = if timed_out {
        None
    } else {
        out.exit_code().map(i64::from)
    };
    Ok(LocalCommandOutcome {
        stdout,
        stderr,
        exit_code,
        timed_out,
        stdout_truncated: false,
        stderr_truncated: false,
    })
}

/// Validate `--live-local`, `--command-manifest`, and `--allow-live-writes` CLI option combinations.
pub fn validate_live_local_cli_options(
    live_local: &LiveLocalOptions,
    kind: &str,
    has_forbidden_flags: bool,
) -> Result<bool, (i32, String)> {
    if !live_local.enabled {
        if live_local.command_manifest.is_some() {
            return Err((2, "--command-manifest requires --live-local.".to_string()));
        }
        if live_local.allow_live_writes {
            return Err((2, "--allow-live-writes requires --live-local.".to_string()));
        }
        return Ok(false);
    }
    let manifest_path = live_local
        .command_manifest
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty());
    if manifest_path.is_none() {
        return Err((
            2,
            "--live-local requires --command-manifest PATH.".to_string(),
        ));
    }
    if has_forbidden_flags {
        return Err((
            2,
            format!(
                "This option combination is unavailable with --live-local ({kind}). Live simulations must stay in the foreground."
            ),
        ));
    }
    Ok(true)
}
