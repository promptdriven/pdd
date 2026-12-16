// Prompt: prompts/cli/usage-telemetry.prompt.md

//! Safe read-only loader for `<state_dir>/batches/*/summary.json` receipts across linked worktrees.

use super::model::{BatchRowInput, BatchSummaryInput, CallUsageRecord};
use crate::core::tz::parse_timestamp_ms;
use chrono::{NaiveDate, NaiveDateTime, NaiveTime, TimeZone, Utc};
use pdd_infra::fs_safe::read_bounded_utf8;
use pdd_infra::git::{git_context, git_exec};
use pdd_infra::glob_regex::sha256_hex;
use serde_json::Value;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

const MAX_RECEIPT_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, Clone, Default)]
pub struct RepoWorktreeScope {
    pub in_git: bool,
    pub git_common_dir_sha256: Option<String>,
    pub worktree_roots: HashSet<PathBuf>,
    pub fallback_root: Option<PathBuf>,
}

impl RepoWorktreeScope {
    pub fn detect(cwd: &Path) -> Self {
        let mut scope = Self::default();
        if let Some(ctx) = git_context(cwd) {
            scope.in_git = true;
            let common_str = ctx.common_dir.to_string_lossy();
            scope.git_common_dir_sha256 = Some(sha256_hex(common_str.as_bytes()));
            scope.worktree_roots.insert(ctx.toplevel.clone());
            let wt_out = git_exec(&ctx.toplevel, &["worktree", "list", "--porcelain"]);
            if wt_out.ok() {
                for line in wt_out.stdout_utf8().lines() {
                    if let Some(raw) = line.strip_prefix("worktree ") {
                        let p = PathBuf::from(raw.trim());
                        if let Ok(canon) = fs::canonicalize(&p) {
                            scope.worktree_roots.insert(canon);
                        }
                        scope.worktree_roots.insert(p);
                    }
                }
            }
        } else {
            let canon = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
            scope.fallback_root = Some(canon);
        }
        scope
    }

    fn matches(&self, summary: &Value) -> bool {
        if let Some(ref expected) = self.git_common_dir_sha256 {
            if let Some(got) = summary
                .get("git_common_dir_sha256")
                .and_then(Value::as_str)
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                return got.eq_ignore_ascii_case(expected);
            }
        }
        let candidate = summary
            .get("worktree_root")
            .or_else(|| summary.get("repo"))
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty());
        let Some(cand_str) = candidate else {
            return false;
        };
        let cand_path = PathBuf::from(cand_str);
        let cand_canon = fs::canonicalize(&cand_path).unwrap_or_else(|_| cand_path.clone());
        if self.in_git {
            self.worktree_roots.contains(&cand_path) || self.worktree_roots.contains(&cand_canon)
        } else if let Some(ref fallback) = self.fallback_root {
            &cand_canon == fallback || cand_canon.starts_with(fallback)
        } else {
            false
        }
    }
}

/// Resolve the runtime state directory where `@promptdriven/runtime-client` writes `batches/`.
/// Priority: `PDD_STATE_DIR` (when non-empty), else `<HOME>/.pdd/runtime`.
pub fn resolve_runtime_state_dir(env: &BTreeMap<String, String>) -> PathBuf {
    if let Some(v) = env
        .get("PDD_STATE_DIR")
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(v);
    }
    let home = env
        .get("HOME")
        .or_else(|| env.get("USERPROFILE"))
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_else(|| PathBuf::from("."));
    home.join(".pdd").join("runtime")
}

/// Parse UTC epoch ms from a batch directory name like `20261216-075846-q707`.
pub fn parse_batch_name_timestamp_ms(name: &str) -> Option<i64> {
    let bytes = name.as_bytes();
    if bytes.len() < 15 || bytes[8] != b'-' {
        return None;
    }
    let y: i32 = name.get(0..4)?.parse().ok()?;
    let m: u32 = name.get(4..6)?.parse().ok()?;
    let d: u32 = name.get(6..8)?.parse().ok()?;
    let hh: u32 = name.get(9..11)?.parse().ok()?;
    let mm: u32 = name.get(11..13)?.parse().ok()?;
    let ss: u32 = name.get(13..15)?.parse().ok()?;
    let date = NaiveDate::from_ymd_opt(y, m, d)?;
    let time = NaiveTime::from_hms_opt(hh, mm, ss)?;
    let dt = Utc.from_utc_datetime(&NaiveDateTime::new(date, time));
    Some(dt.timestamp_millis())
}

fn parse_optional_u64(val: Option<&Value>) -> (Option<u64>, bool) {
    match val {
        None | Some(Value::Null) => (None, false),
        Some(v) if v.is_u64() => (v.as_u64(), false),
        Some(Value::String(s)) if s.eq_ignore_ascii_case("unknown") => (None, true),
        Some(_) => (None, true),
    }
}

fn parse_call_records(val: &Value) -> Vec<CallUsageRecord> {
    let Some(arr) = val.as_array() else {
        return Vec::new();
    };
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(obj) = item.as_object() else {
            continue;
        };
        out.push(CallUsageRecord {
            tier: obj.get("tier").and_then(Value::as_str).map(String::from),
            input_tokens: obj.get("input_tokens").and_then(Value::as_u64).unwrap_or(0),
            cached_input_tokens: obj
                .get("cached_input_tokens")
                .and_then(Value::as_u64)
                .unwrap_or(0),
            output_tokens: obj
                .get("output_tokens")
                .and_then(Value::as_u64)
                .unwrap_or(0),
            reasoning_output_tokens: obj
                .get("reasoning_output_tokens")
                .and_then(Value::as_u64)
                .unwrap_or(0),
            attempt: obj.get("attempt").and_then(Value::as_u64).unwrap_or(1),
            dispatch_state: obj
                .get("dispatch_state")
                .and_then(Value::as_str)
                .unwrap_or("completed")
                .to_string(),
            duration_ms: obj.get("duration_ms").and_then(Value::as_u64),
        });
    }
    out
}

pub fn parse_summary_value(
    summary: &Value,
    batch_name: &str,
    created_ms: Option<i64>,
) -> Option<BatchSummaryInput> {
    let obj = summary.as_object()?;
    let batch_id = obj
        .get("batch")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .unwrap_or(batch_name)
        .to_string();

    let worktree_key = obj
        .get("worktree_root")
        .or_else(|| obj.get("repo"))
        .or_else(|| obj.get("worktree_id"))
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(|raw| sha256_hex(raw.as_bytes())[..16].to_string());

    let mut req_calls: HashMap<String, Vec<CallUsageRecord>> = HashMap::new();
    let mut req_reasoning: HashMap<String, u64> = HashMap::new();
    let mut unmetered_calls = 0u64;
    let mut extra_call_records = Vec::new();
    let mut extra_reasoning_output_tokens = 0u64;

    if let Some(ul) = obj.get("usage_ledger").and_then(Value::as_object) {
        if let Some(u) = ul.get("unmetered_calls").and_then(Value::as_u64) {
            unmetered_calls = unmetered_calls.saturating_add(u);
        }
        if let Some(reqs) = ul.get("requests").and_then(Value::as_array) {
            for req in reqs {
                let Some(robj) = req.as_object() else {
                    continue;
                };
                let rid = robj
                    .get("request_id")
                    .and_then(Value::as_str)
                    .map(String::from);
                let reasoning = req
                    .pointer("/observed_totals/reasoning_output_tokens")
                    .and_then(Value::as_u64)
                    .unwrap_or(0);
                let calls = req
                    .pointer("/model_usage/calls")
                    .map(parse_call_records)
                    .unwrap_or_default();
                if let Some(id) = rid {
                    if !calls.is_empty() {
                        req_calls.entry(id.clone()).or_default().extend(calls);
                    }
                    if reasoning > 0 {
                        *req_reasoning.entry(id).or_default() += reasoning;
                    }
                } else {
                    extra_call_records.extend(calls);
                    extra_reasoning_output_tokens =
                        extra_reasoning_output_tokens.saturating_add(reasoning);
                }
            }
        }
    }

    let mut claimed_rids: HashSet<String> = HashSet::new();
    let mut rows = Vec::new();
    if let Some(raw_rows) = obj.get("rows").and_then(Value::as_array) {
        for r in raw_rows {
            let Some(robj) = r.as_object() else {
                continue;
            };
            let story = robj
                .get("story")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let test = robj
                .get("test")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let state = robj
                .get("state")
                .and_then(Value::as_str)
                .unwrap_or("unknown")
                .to_string();
            let cached = robj
                .get("cached")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let unsent = robj
                .get("unsent")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            let (calls, calls_unknown) = parse_optional_u64(robj.get("calls"));
            let (input_tokens, in_unk) = parse_optional_u64(robj.get("input_tokens"));
            let (cached_input_tokens, cached_unk) =
                parse_optional_u64(robj.get("cached_input_tokens"));
            let (output_tokens, out_unk) = parse_optional_u64(robj.get("output_tokens"));
            let tokens_unknown = !cached
                && !unsent
                && (in_unk
                    || cached_unk
                    || out_unk
                    || (calls.unwrap_or(0) > 0 && input_tokens.is_none()));
            let seconds = robj.get("seconds").and_then(Value::as_f64);
            let refusal_codes: Vec<String> = robj
                .get("refusals")
                .and_then(Value::as_array)
                .map(|arr| {
                    arr.iter()
                        .filter_map(|item| {
                            item.get("code")
                                .and_then(Value::as_str)
                                .map(str::to_string)
                        })
                        .collect()
                })
                .unwrap_or_default();
            let note_code = r
                .pointer("/note/code")
                .and_then(Value::as_str)
                .map(String::from);
            let request_id = robj
                .get("request_id")
                .and_then(Value::as_str)
                .map(String::from);

            let mut call_records = Vec::new();
            let mut reasoning_output_tokens = robj
                .get("reasoning_output_tokens")
                .and_then(Value::as_u64)
                .unwrap_or(0);
            if let Some(ref rid) = request_id {
                if claimed_rids.insert(rid.clone()) {
                    if let Some(recs) = req_calls.remove(rid) {
                        call_records = recs;
                    }
                    if let Some(r_tok) = req_reasoning.remove(rid) {
                        reasoning_output_tokens = reasoning_output_tokens.max(r_tok);
                    }
                }
            }

            rows.push(BatchRowInput {
                story,
                test,
                state,
                cached,
                unsent,
                calls,
                calls_unknown,
                seconds,
                input_tokens,
                cached_input_tokens,
                output_tokens,
                reasoning_output_tokens,
                tokens_unknown,
                refusal_codes,
                note_code,
                request_id,
                call_records,
            });
        }
    }

    for (_, recs) in req_calls {
        extra_call_records.extend(recs);
    }
    for (_, r_tok) in req_reasoning {
        extra_reasoning_output_tokens = extra_reasoning_output_tokens.saturating_add(r_tok);
    }

    Some(BatchSummaryInput {
        batch: batch_id,
        created_ms,
        worktree_key,
        unmetered_calls,
        extra_reasoning_output_tokens,
        extra_call_records,
        rows,
    })
}

#[derive(Debug, Default)]
pub struct LoadedBatches {
    pub batches: Vec<BatchSummaryInput>,
    pub skipped: u64,
}

fn resolve_batch_created_ms(summary: &Value, folder: &Path, batch_name: &str) -> Option<i64> {
    if let Some(ts) = summary.get("created_at").and_then(Value::as_str) {
        if let Some(ms) = parse_timestamp_ms(ts) {
            return Some(ms);
        }
    }
    if let Some(ms) = parse_batch_name_timestamp_ms(batch_name) {
        return Some(ms);
    }
    let batch_json = folder.join("batch.json");
    if let Ok(raw) = read_bounded_utf8(&batch_json, MAX_RECEIPT_BYTES, true) {
        if let Ok(val) = serde_json::from_str::<Value>(&raw) {
            if let Some(ts) = val.get("created_at").and_then(Value::as_str) {
                if let Some(ms) = parse_timestamp_ms(ts) {
                    return Some(ms);
                }
            }
        }
    }
    fs::symlink_metadata(folder.join("summary.json"))
        .ok()
        .and_then(|m| m.modified().ok())
        .and_then(|st| st.duration_since(std::time::UNIX_EPOCH).ok())
        .map(|d| d.as_millis() as i64)
}

pub fn load_local_batches(
    state_dir: &Path,
    scope: Option<&RepoWorktreeScope>,
    window_bounds: Option<(i64, i64, bool)>,
) -> LoadedBatches {
    let mut loaded = LoadedBatches::default();
    let batches_dir = state_dir.join("batches");
    let Ok(dir_meta) = fs::symlink_metadata(&batches_dir) else {
        return loaded;
    };
    if dir_meta.file_type().is_symlink() || !dir_meta.file_type().is_dir() {
        return loaded;
    }
    let Ok(entries) = fs::read_dir(&batches_dir) else {
        return loaded;
    };
    let mut folders: Vec<(String, PathBuf)> = entries
        .flatten()
        .filter_map(|e| {
            let ft = e.file_type().ok()?;
            if ft.is_symlink() || !ft.is_dir() {
                return None;
            }
            let name = e.file_name().into_string().ok()?;
            Some((name, e.path()))
        })
        .collect();
    folders.sort_by(|a, b| a.0.cmp(&b.0));

    for (name, folder) in folders {
        // Fast pre-filter using folder timestamp when a time window is active.
        let name_ms = parse_batch_name_timestamp_ms(&name);
        if let (Some((since_ms, until_ms, inclusive_end)), Some(ms)) = (window_bounds, name_ms) {
            let in_win = ms >= since_ms && if inclusive_end { ms <= until_ms } else { ms < until_ms };
            if !in_win {
                continue;
            }
        }

        let summary_path = folder.join("summary.json");
        let Ok(meta) = fs::symlink_metadata(&summary_path) else {
            continue;
        };
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            loaded.skipped = loaded.skipped.saturating_add(1);
            continue;
        }
        let Ok(raw) = read_bounded_utf8(&summary_path, MAX_RECEIPT_BYTES, true) else {
            loaded.skipped = loaded.skipped.saturating_add(1);
            continue;
        };
        let Ok(parsed) = serde_json::from_str::<Value>(&raw) else {
            loaded.skipped = loaded.skipped.saturating_add(1);
            continue;
        };
        if let Some(repo_scope) = scope {
            if !repo_scope.matches(&parsed) {
                continue;
            }
        }
        let created_ms = resolve_batch_created_ms(&parsed, &folder, &name);
        if let Some((since_ms, until_ms, inclusive_end)) = window_bounds {
            let Some(ms) = created_ms else {
                continue;
            };
            let in_win = ms >= since_ms && if inclusive_end { ms <= until_ms } else { ms < until_ms };
            if !in_win {
                continue;
            }
        }
        match parse_summary_value(&parsed, &name, created_ms) {
            Some(batch) => loaded.batches.push(batch),
            None => loaded.skipped = loaded.skipped.saturating_add(1),
        }
    }
    loaded
}
