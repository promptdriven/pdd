#![allow(dead_code)]

use pdd_infra::glob_regex::sha256_hex;
use serde_json::{json, Value};

/// Hosted test commands use the lockfile dependency even with an external Cargo
/// target directory. A missing fixture must fail locally without running npm.
pub const HOSTED_TEST_ENV: [(&str, &str); 4] = [
    ("PDD_NO_UPDATE_CHECK", "1"),
    ("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1"),
    ("PDD_RUNTIME_CLIENT_NO_INSTALL", "1"),
    (
        "PDD_RUNTIME_CLIENT_PATH",
        concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../node_modules/@promptdriven/runtime-client"
        ),
    ),
];

pub const MOCK_ENGINE_SHA: &str = "eae2202a68d00ab762fcbbf1eba0d8607a132a15";

/// Extract the raw tar bytes from a multipart/form-data body (`name="source"`).
pub fn extract_multipart_source_tar(body: &[u8]) -> Option<Vec<u8>> {
    // First line of multipart body is `--<boundary>\r\n`
    let first_eol = body.windows(2).position(|w| w == b"\r\n")?;
    let boundary = &body[..first_eol];
    if !boundary.starts_with(b"--") {
        return None;
    }
    let needle = b"name=\"source\"";
    let start_pos = body.windows(needle.len()).position(|w| w == needle)?;
    let after_disp = &body[start_pos..];
    let hdr_end = after_disp.windows(4).position(|w| w == b"\r\n\r\n")?;
    let data = &after_disp[hdr_end + 4..];
    let mut closing = Vec::with_capacity(2 + boundary.len());
    closing.extend_from_slice(b"\r\n");
    closing.extend_from_slice(boundary);
    let end = data
        .windows(closing.len())
        .position(|w| w == closing.as_slice())
        .unwrap_or(data.len());
    Some(data[..end].to_vec())
}

/// Parse an uncompressed POSIX/ustar tar archive into `(path, bytes)` pairs.
pub fn untar_files(tar: &[u8]) -> Vec<(String, Vec<u8>)> {
    let mut files = Vec::new();
    let mut off = 0usize;
    while off + 512 <= tar.len() {
        let hdr = &tar[off..off + 512];
        if hdr.iter().all(|&b| b == 0) {
            break;
        }
        let name_end = hdr[..100].iter().position(|&b| b == 0).unwrap_or(100);
        let name = String::from_utf8_lossy(&hdr[..name_end]).to_string();
        let prefix_end = hdr[345..500].iter().position(|&b| b == 0).unwrap_or(155);
        let prefix = String::from_utf8_lossy(&hdr[345..345 + prefix_end]).to_string();
        let full_path = if prefix.is_empty() {
            name
        } else {
            format!("{prefix}/{name}")
        };
        let size_str = String::from_utf8_lossy(&hdr[124..136]);
        let size = usize::from_str_radix(size_str.trim_matches(['\0', ' ']), 8).unwrap_or(0);
        let typeflag = hdr[156];
        off += 512;
        if off + size > tar.len() {
            break;
        }
        if (typeflag == b'0' || typeflag == 0) && !full_path.is_empty() && !full_path.ends_with('/')
        {
            files.push((full_path, tar[off..off + size].to_vec()));
        }
        let padded = (size + 511) & !511;
        off += padded;
    }
    files.sort_by(|a, b| a.0.cmp(&b.0));
    files
}

fn build_capability_report(bytes: &[u8], all_files: &[(String, Vec<u8>)]) -> Value {
    let doc: Value = serde_json::from_slice(bytes).unwrap_or(Value::Null);
    let mut operations: Vec<Value> = doc
        .get("steps")
        .and_then(Value::as_array)
        .map(|steps| {
            steps
                .iter()
                .enumerate()
                .map(|(idx, step)| {
                    let step_id = step
                        .get("step_id")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .map(String::from)
                        .unwrap_or_else(|| format!("s{}", idx + 1));
                    let prompt_path = step
                        .get("entry_path")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .unwrap_or("prompts/app.prompt.md");
                    let op = step
                        .get("operation")
                        .and_then(Value::as_str)
                        .filter(|s| !s.is_empty())
                        .unwrap_or("run");
                    json!({
                        "selection": {
                            "step_id": step_id,
                            "node_id": op,
                            "prompt_path": prompt_path,
                            "operation": op
                        },
                        "feature": "ordinary",
                        "binding_kind": "none",
                        "resource_mode": "simulated",
                        "evaluator_mode": "default",
                        "execution_mode": "ordinary",
                        "verdict": "supported",
                        "reason_code": "supported"
                    })
                })
                .collect()
        })
        .unwrap_or_default();
    if operations.is_empty() {
        operations.push(json!({
            "selection": {
                "step_id": "s1",
                "node_id": "run",
                "prompt_path": "prompts/app.prompt.md",
                "operation": "run"
            },
            "feature": "ordinary",
            "binding_kind": "none",
            "resource_mode": "simulated",
            "evaluator_mode": "default",
            "execution_mode": "ordinary",
            "verdict": "supported",
            "reason_code": "supported"
        }));
    }
    let files_json: Vec<Value> = all_files
        .iter()
        .map(|(p, b)| json!({ "path": p, "sha256": sha256_hex(b) }))
        .collect();
    json!({
        "schema_version": "prompt-runtime.program-capabilities.v1",
        "capability_version": format!("program-capabilities.v1@{MOCK_ENGINE_SHA}"),
        "engine_build": MOCK_ENGINE_SHA,
        "complete": true,
        "verdict": "supported",
        "source": {
            "scenario_sha256": sha256_hex(bytes),
            "closure_sha256": "c".repeat(64),
            "files": files_json
        },
        "operations": operations,
        "edges": [],
        "diagnostics": [],
        "provider_calls": 0,
        "resource_calls": 0
    })
}

/// Build a canonical passing `/v1/lint` job response from either raw uploaded tar files
/// or a multipart `/v1/lint` HTTP body.
pub fn passing_lint_job(rid: &str, files: &[(String, Vec<u8>)]) -> Value {
    let mut caps = Vec::new();
    let mut tests = Vec::new();
    let mut prompts = Vec::new();
    for (path, bytes) in files {
        if path.ends_with(".prompt.md") {
            prompts.push(json!({
                "path": path,
                "state": "approved",
                "admission_state": "approved",
                "interface": { "calls": [] }
            }));
        } else if path.ends_with(".json") {
            if let Ok(doc) = serde_json::from_slice::<Value>(bytes) {
                if doc.get("schema_version").and_then(Value::as_str)
                    == Some("prompt-runtime.program-scenario.v1")
                {
                    let report = build_capability_report(bytes, files);
                    caps.push(json!({ "path": path, "report": report }));
                    tests
                        .push(json!({ "path": path, "verdict": "passed", "capabilities": report }));
                }
            }
        }
    }
    json!({
        "id": rid,
        "requestId": rid,
        "command": "lint",
        "state": "passed",
        "engine_sha": MOCK_ENGINE_SHA,
        "result": {
            "exitCode": 0,
            "ok": true,
            "refusals": [],
            "problems": [],
            "problems_complete": true,
            "capabilities_complete": true,
            "capabilities": caps,
            "report": {
                "verdict": "passed",
                "lint": { "complete": true, "tests": tests },
                "program": { "prompts": prompts, "refused_prompts": [] }
            }
        },
        "usage": { "calls": 0, "accounting_complete": true }
    })
}

/// Convenience wrapper for handlers that receive the raw multipart `/v1/lint` request body.
pub fn passing_lint_job_from_body(rid: &str, body: &[u8]) -> Value {
    let files = extract_multipart_source_tar(body)
        .map(|tar| untar_files(&tar))
        .unwrap_or_default();
    passing_lint_job(rid, &files)
}
