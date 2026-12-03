//! Single-pass saved Story evidence reader with 4 KiB top-level JSON head peek
//! (PR #3788 / #3780 anti-hang). Skips unrelated repository batches without
//! parsing multi-MB JSON payloads so local `pdd product` checks stay sub-second.

use serde_json::Value;
use std::collections::{BTreeMap, HashMap};
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone)]
pub struct SavedStoryEvidenceRow {
    pub story: String,
    pub pass: bool,
    pub current: bool,
    pub remote: bool,
    pub result: String,
    pub at: i64,
}

#[derive(Debug, Clone, Default)]
pub struct SavedStoryEvidenceReply {
    pub stories: Vec<SavedStoryEvidenceRow>,
    pub warnings: Vec<String>,
}

pub const SAVED_BATCH_HEAD_BYTES: usize = 4096;

fn is_valid_batch_name(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.is_empty() || bytes.len() > 128 {
        return false;
    }
    if !bytes[0].is_ascii_alphanumeric() {
        return false;
    }
    bytes
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || matches!(*b, b'.' | b'_' | b'-'))
}

fn scan_json_string_end(bytes: &[u8], start: usize) -> Option<usize> {
    let mut i = start + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => i += 2,
            b'"' => return Some(i),
            _ => i += 1,
        }
    }
    None
}

fn skip_ws(bytes: &[u8], mut i: usize) -> usize {
    while i < bytes.len() && matches!(bytes[i], b' ' | b'\t' | b'\n' | b'\r') {
        i += 1;
    }
    i
}

/// Extract the top-level `"root"` string from the first few kilobytes of a
/// `batch.json` file without parsing the entire payload. Returns `None` if the
/// header is truncated, malformed, or does not match `expected_batch_name`.
pub fn peek_top_level_batch_root(head: &str, expected_batch_name: &str) -> Option<String> {
    let bytes = head.as_bytes();
    let mut i = skip_ws(bytes, 0);
    if i >= bytes.len() || bytes[i] != b'{' {
        return None;
    }
    i += 1;
    while i < bytes.len() {
        i = skip_ws(bytes, i);
        if i >= bytes.len() || bytes[i] == b'}' || bytes[i] != b'"' {
            return None;
        }
        let key_end = scan_json_string_end(bytes, i)?;
        let key: String = serde_json::from_str(&head[i..=key_end]).ok()?;
        i = skip_ws(bytes, key_end + 1);
        if i >= bytes.len() || bytes[i] != b':' {
            return None;
        }
        i = skip_ws(bytes, i + 1);
        if i >= bytes.len() {
            return None;
        }
        match bytes[i] {
            b'"' => {
                let val_end = scan_json_string_end(bytes, i)?;
                let val: String = serde_json::from_str(&head[i..=val_end]).ok()?;
                i = val_end + 1;
                if key == "batch" && val != expected_batch_name {
                    return None;
                }
                if key == "version" {
                    return None;
                }
                if key == "root" {
                    return Some(val);
                }
            }
            b'{' | b'[' => {
                if matches!(key.as_str(), "root" | "batch" | "version") {
                    return None;
                }
                let mut depth = 1usize;
                i += 1;
                while i < bytes.len() && depth > 0 {
                    match bytes[i] {
                        b'"' => {
                            let end = scan_json_string_end(bytes, i)?;
                            i = end + 1;
                        }
                        b'{' | b'[' => {
                            depth += 1;
                            i += 1;
                        }
                        b'}' | b']' => {
                            depth -= 1;
                            i += 1;
                        }
                        _ => i += 1,
                    }
                }
                if depth != 0 {
                    return None;
                }
            }
            _ => {
                let start = i;
                while i < bytes.len()
                    && !matches!(bytes[i], b',' | b'}' | b' ' | b'\t' | b'\n' | b'\r')
                {
                    i += 1;
                }
                if i == start {
                    return None;
                }
                let raw_prim = &head[start..i];
                if key == "version" && raw_prim != "1" {
                    return None;
                }
                if matches!(key.as_str(), "root" | "batch") {
                    return None;
                }
            }
        }
        i = skip_ws(bytes, i);
        if i >= bytes.len() {
            return None;
        }
        if bytes[i] == b',' {
            i += 1;
        } else {
            return None;
        }
    }
    None
}

fn canonical_cached(path: &Path, cache: &mut HashMap<PathBuf, PathBuf>) -> PathBuf {
    if let Some(existing) = cache.get(path) {
        return existing.clone();
    }
    let resolved = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    cache.insert(path.to_path_buf(), resolved.clone());
    resolved
}

fn is_diagnostic_batch(batch: &serde_json::Map<String, Value>) -> bool {
    batch
        .get("diagnostic")
        .and_then(Value::as_bool)
        .unwrap_or(false)
        || batch
            .get("mode")
            .and_then(Value::as_str)
            .is_some_and(|m| m.eq_ignore_ascii_case("diagnostic") || m.eq_ignore_ascii_case("lint"))
}

fn is_safe_relative(val: Option<&str>) -> bool {
    let Some(s) = val else {
        return false;
    };
    !s.is_empty()
        && !s.starts_with('/')
        && !s.contains('\\')
        && !s
            .split('/')
            .any(|seg| seg.is_empty() || seg == "." || seg == "..")
}

fn parse_saved_timestamp(
    batch: &serde_json::Map<String, Value>,
    row: &serde_json::Map<String, Value>,
) -> i64 {
    for candidate in [
        row.get("at"),
        row.get("finished_at"),
        batch.get("finished_at"),
        batch.get("saved_at"),
        batch.get("at"),
    ] {
        let Some(v) = candidate else {
            continue;
        };
        if let Some(n) = v.as_i64() {
            return n;
        }
        if let Some(s) = v.as_str() {
            if let Ok(dt) = chrono::DateTime::parse_from_rfc3339(s) {
                return dt.timestamp_millis();
            }
        }
    }
    0
}

fn state_batches_dir(env: &BTreeMap<String, String>) -> Option<PathBuf> {
    if let Some(dir) = env.get("PDD_STATE_DIR").filter(|s| !s.trim().is_empty()) {
        return Some(PathBuf::from(dir).join("batches"));
    }
    let home = env
        .get("HOME")
        .filter(|s| !s.trim().is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(PathBuf::from))?;
    Some(home.join(".pdd").join("runtime").join("batches"))
}

/// Fast single-pass saved Story evidence reader that peeks only the first 4 KiB
/// of each `batch.json` to filter out unrelated repositories before full JSON
/// parsing.
pub fn read_saved_story_evidence_fast(
    root: &Path,
    comparison_root: Option<&Path>,
    env: &BTreeMap<String, String>,
) -> SavedStoryEvidenceReply {
    let Some(batches_dir) = state_batches_dir(env) else {
        return SavedStoryEvidenceReply::default();
    };
    let Ok(rd) = fs::read_dir(&batches_dir) else {
        return SavedStoryEvidenceReply::default();
    };
    let mut names: Vec<String> = rd
        .flatten()
        .filter_map(|e| e.file_name().into_string().ok())
        .filter(|name| is_valid_batch_name(name))
        .collect();
    names.sort();
    if names.is_empty() {
        return SavedStoryEvidenceReply::default();
    }

    let mut real_cache = HashMap::new();
    let wanted = canonical_cached(root, &mut real_cache);
    let compare_real = comparison_root.map(|p| canonical_cached(p, &mut real_cache));
    let mut head_buf = [0u8; SAVED_BATCH_HEAD_BYTES];
    let mut stories = Vec::new();
    let warnings = Vec::new();

    for name in names {
        let batch_path = batches_dir.join(&name).join("batch.json");
        let Ok(mut file) = File::open(&batch_path) else {
            continue;
        };
        let Ok(n) = file.read(&mut head_buf) else {
            continue;
        };
        let head_str = String::from_utf8_lossy(&head_buf[..n]);
        if let Some(peeked_root) = peek_top_level_batch_root(&head_str, &name) {
            if canonical_cached(Path::new(&peeked_root), &mut real_cache) != wanted {
                continue;
            }
        }

        let Ok(full_text) = fs::read_to_string(&batch_path) else {
            continue;
        };
        let Ok(Value::Object(batch)) = serde_json::from_str::<Value>(&full_text) else {
            continue;
        };
        if batch.get("version").and_then(Value::as_u64) != Some(1)
            || batch.get("batch").and_then(Value::as_str) != Some(name.as_str())
        {
            continue;
        }
        let Some(batch_root) = batch.get("root").and_then(Value::as_str) else {
            continue;
        };
        if is_diagnostic_batch(&batch) {
            continue;
        }
        let batch_root_real = canonical_cached(Path::new(batch_root), &mut real_cache);
        if batch_root_real != wanted {
            continue;
        }
        let legacy = !batch.contains_key("intent");
        if !legacy && batch.get("intent").and_then(Value::as_str) != Some("check") {
            continue;
        }
        let Some(rows) = batch.get("rows").and_then(Value::as_array) else {
            continue;
        };
        let is_current = compare_real
            .as_ref()
            .is_some_and(|cr| *cr == batch_root_real);

        for row_val in rows {
            let Some(row) = row_val.as_object() else {
                continue;
            };
            let story = row.get("story").and_then(Value::as_str);
            if !is_safe_relative(story) {
                continue;
            }
            let story = story.unwrap_or_default().to_string();
            let req_ids_empty = row
                .get("request_ids")
                .and_then(Value::as_array)
                .is_some_and(Vec::is_empty);
            if !legacy && req_ids_empty {
                continue;
            }
            let result_str = row
                .get("result")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let pass = row.get("pass").and_then(Value::as_bool).unwrap_or_else(|| {
                result_str == "✓"
                    || result_str.eq_ignore_ascii_case("pass")
                    || result_str.eq_ignore_ascii_case("passed")
            });
            let at = parse_saved_timestamp(&batch, row);
            stories.push(SavedStoryEvidenceRow {
                story,
                pass,
                current: row
                    .get("current")
                    .and_then(Value::as_bool)
                    .unwrap_or(is_current),
                remote: false,
                result: if result_str.is_empty() {
                    if pass {
                        "✓".to_string()
                    } else {
                        "✗".to_string()
                    }
                } else {
                    result_str
                },
                at,
            });
        }
    }

    SavedStoryEvidenceReply { stories, warnings }
}
