use pdd_infra::fs_safe::write_atomic_private;
use pdd_infra::glob_regex::sha256_hex;
use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};
use std::fs;
use std::path::{Path, PathBuf};
use std::thread;
use std::time::Duration;

const STORE_VERSION: u64 = 1;
const STORE_BYTES: usize = 64 * 1024 * 1024;
const STORE_ISSUES: usize = 10_000;

fn short_repo_hash(repo: &str) -> String {
    sha256_hex(repo.as_bytes())[..20].to_string()
}

pub fn issue_row_version(row: &Value) -> Option<String> {
    let obj = row.as_object()?;
    let updated_at = obj.get("updated_at")?.as_str()?;
    chrono::DateTime::parse_from_rfc3339(updated_at).ok()?;
    let arr = json!([
        updated_at,
        obj.get("comments").cloned().unwrap_or(Value::Null),
        obj.get("state").cloned().unwrap_or(Value::Null),
        obj.get("issue_dependencies_summary")
            .cloned()
            .unwrap_or(Value::Null),
    ]);
    Some(arr.to_string())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SnapshotStoreList {
    pub rows: Map<String, Value>,
    pub since: String,
    #[serde(rename = "readAt")]
    pub read_at: i64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PendingListState {
    pub at: i64,
    pub rows: Map<String, Value>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SnapshotStoreData {
    pub v: u64,
    pub repository: String,
    #[serde(rename = "refreshedAt")]
    pub refreshed_at: i64,
    pub list: SnapshotStoreList,
    pub issues: Map<String, Value>,
    #[serde(default)]
    pub invalid: Map<String, Value>,
    #[serde(
        default,
        rename = "pendingList",
        skip_serializing_if = "Option::is_none"
    )]
    pub pending_list: Option<PendingListState>,
}

pub struct DependencySnapshotStore {
    file: PathBuf,
    completion_file: PathBuf,
    repository: String,
}

impl DependencySnapshotStore {
    pub fn new(root: &Path, repository: &str) -> Self {
        let repo = repository.to_ascii_lowercase();
        let prefix = short_repo_hash(&repo);
        let dir = root.join("github");
        Self {
            file: dir.join(format!("{prefix}.snapshot.json")),
            completion_file: dir.join(format!("{prefix}.completion.json")),
            repository: repo,
        }
    }

    pub fn file(&self) -> &Path {
        &self.file
    }

    pub fn completion_file(&self) -> &Path {
        &self.completion_file
    }

    pub fn repository(&self) -> &str {
        &self.repository
    }

    pub fn load(&self) -> Option<SnapshotStoreData> {
        let text = fs::read_to_string(&self.file).ok()?;
        let data: SnapshotStoreData = serde_json::from_str(&text).ok()?;
        if data.v == STORE_VERSION && data.repository == self.repository {
            Some(data)
        } else {
            None
        }
    }

    pub fn read_completion(&self) -> Option<Value> {
        let text = fs::read_to_string(&self.completion_file).ok()?;
        let val: Value = serde_json::from_str(&text).ok()?;
        (val.get("v").and_then(Value::as_u64) == Some(STORE_VERSION)).then_some(val)
    }

    pub fn save_completion(&self, value: &Map<String, Value>) -> bool {
        let mut out = value.clone();
        out.insert("v".to_string(), json!(STORE_VERSION));
        let Ok(text) = serde_json::to_string(&Value::Object(out)) else {
            return false;
        };
        if text.len() > STORE_BYTES {
            return false;
        }
        write_atomic_private(&self.completion_file, text.as_bytes(), 0o700, 0o600).is_ok()
    }

    pub fn clear_completion(&self) {
        let _ = fs::remove_file(&self.completion_file);
    }

    pub fn save(&self, data: &SnapshotStoreData) -> Option<SnapshotStoreData> {
        let lock = PathBuf::from(format!("{}.lock", self.file.to_string_lossy()));
        if let Some(parent) = self.file.parent() {
            let _ = fs::create_dir_all(parent);
        }
        let mut held = false;
        for _ in 0..200 {
            match fs::create_dir(&lock) {
                Ok(()) => {
                    held = true;
                    break;
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(_) => return None,
            }
        }
        if !held {
            return None;
        }

        let result = (|| -> Option<SnapshotStoreData> {
            let current = self.load();
            let epoch = current
                .as_ref()
                .map(|c| c.refreshed_at.max(data.refreshed_at))
                .unwrap_or(data.refreshed_at);

            let mut sides: Vec<&SnapshotStoreData> = Vec::new();
            if let Some(ref cur) = current {
                if cur.refreshed_at == epoch {
                    sides.push(cur);
                }
            }
            if data.refreshed_at == epoch {
                sides.push(data);
            }
            let list = if sides.len() == 2 && sides[0].list.read_at > sides[1].list.read_at {
                sides[0].list.clone()
            } else {
                sides.last()?.list.clone()
            };

            let mut invalid: Map<String, Value> = Map::new();
            for side in current.iter().chain(std::iter::once(data)) {
                for (n, v) in &side.invalid {
                    if let Some(at) = v.as_i64() {
                        let prev = invalid.get(n).and_then(Value::as_i64).unwrap_or(i64::MIN);
                        invalid.insert(n.clone(), json!(prev.max(at)));
                    }
                }
            }

            let mut issues: Map<String, Value> = Map::new();
            for side in &sides {
                for (n, entry) in &side.issues {
                    let Some(obs_at) = entry.get("observedAt").and_then(Value::as_i64) else {
                        continue;
                    };
                    if obs_at < epoch {
                        continue;
                    }
                    if invalid
                        .get(n)
                        .and_then(Value::as_i64)
                        .is_some_and(|inv_at| inv_at > obs_at)
                    {
                        continue;
                    }
                    let replace = issues
                        .get(n)
                        .and_then(|e| e.get("observedAt"))
                        .and_then(Value::as_i64)
                        .is_none_or(|prev| obs_at >= prev);
                    if replace {
                        issues.insert(n.clone(), entry.clone());
                    }
                }
            }

            let mut pending: Vec<&PendingListState> = sides
                .iter()
                .filter_map(|s| s.pending_list.as_ref())
                .filter(|p| p.at >= list.read_at)
                .collect();
            pending.sort_by_key(|a| std::cmp::Reverse(a.at));
            let pending_list = pending
                .first()
                .filter(|p| data.pending_list.is_some() || p.at > list.read_at)
                .map(|p| (*p).clone());

            let mut next = SnapshotStoreData {
                v: STORE_VERSION,
                repository: self.repository.clone(),
                refreshed_at: epoch,
                list,
                issues,
                invalid,
                pending_list,
            };

            let mut text = serde_json::to_string(&next).ok()?;
            let mut ordered: Vec<(String, i64)> = next
                .issues
                .iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        v.get("observedAt").and_then(Value::as_i64).unwrap_or(0),
                    )
                })
                .collect();
            ordered.sort_by_key(|(_, at)| *at);

            while (text.len() > STORE_BYTES || ordered.len() > STORE_ISSUES) && !ordered.is_empty()
            {
                let drop_n = 1.max(ordered.len().div_ceil(10));
                for (k, _) in ordered.drain(..drop_n.min(ordered.len())) {
                    next.issues.remove(&k);
                }
                text = serde_json::to_string(&next).ok()?;
            }
            if text.len() > STORE_BYTES {
                return None;
            }
            write_atomic_private(&self.file, text.as_bytes(), 0o700, 0o600).ok()?;
            Some(next)
        })();

        let _ = fs::remove_dir(&lock);
        result
    }
}
