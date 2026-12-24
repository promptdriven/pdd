// Prompt: prompts/cli/pdd-codex.prompt.md

//! Per-account disk catalog cache store for the Codex loopback proxy.

use super::*;

// ---------------------------------------------------------------------------
// Per-account disk cache store (`<stateDir>/codex-cache/`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub(super) struct DiskCacheEntry {
    pub(super) cache_key: String,
    pub(super) account_id: String,
    pub(super) canonical_path: String,
    #[serde(default)]
    pub(super) etag: Option<String>,
    #[serde(default)]
    pub(super) x_models_etag: Option<String>,
    #[serde(default)]
    pub(super) last_modified: Option<String>,
    pub(super) content_type: String,
    pub(super) fetched_at_unix_s: i64,
    pub(super) last_accessed_unix_s: i64,
    #[serde(default)]
    pub(super) stale: bool,
    pub(super) body_utf8: String,
}

impl DiskCacheEntry {
    pub(super) fn to_meta(&self) -> CachedCatalogMeta {
        CachedCatalogMeta {
            cache_key: self.cache_key.clone(),
            etag: self.etag.clone(),
            fetched_at_unix_s: self.fetched_at_unix_s,
            stale: self.stale,
        }
    }

    pub(super) fn safe_headers(&self) -> Vec<(String, String)> {
        let mut hdrs = vec![("content-type".to_string(), self.content_type.clone())];
        if let Some(ref etag) = self.etag {
            hdrs.push(("etag".to_string(), etag.clone()));
        }
        if let Some(ref xme) = self.x_models_etag {
            hdrs.push(("x-models-etag".to_string(), xme.clone()));
        }
        if let Some(ref lm) = self.last_modified {
            hdrs.push(("last-modified".to_string(), lm.clone()));
        }
        hdrs
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(super) struct EpochSnapshot {
    pub(super) all: u64,
    pub(super) account: u64,
    pub(super) plugins: u64,
}

pub fn codex_cache_dir_path(env: &BTreeMap<String, String>) -> PathBuf {
    resolve_pdd_state_base(env).join("codex-cache")
}

pub(super) fn cache_entry_filename(cache_key: &str) -> String {
    let mut hasher = Sha256::new();
    hasher.update(cache_key.as_bytes());
    format!("{:x}.json", hasher.finalize())
}

pub(super) fn with_cache_lock<T, F>(cache_dir: &Path, f: F) -> Option<T>
where
    F: FnOnce() -> T,
{
    let opts = DirectoryLockOptions::standard("lock", "lock_timeout", "PDD Codex cache");
    with_directory_lock(cache_dir, &opts, || Ok(f())).ok()
}

pub(super) fn read_epochs_unlocked(cache_dir: &Path) -> Map<String, Value> {
    read_safe_json_regular_file(&cache_dir.join(CACHE_EPOCHS_FILE), Some(current_uid()))
        .unwrap_or_default()
}

pub(super) fn write_epochs_unlocked(cache_dir: &Path, map: &Map<String, Value>) {
    let path = cache_dir.join(CACHE_EPOCHS_FILE);
    if fs::symlink_metadata(&path).is_ok_and(|m| m.file_type().is_symlink()) {
        return;
    }
    let body = Value::Object(map.clone()).to_string();
    let _ = write_atomic_private(&path, body.as_bytes(), 0o700, 0o600);
}

pub(super) fn read_epoch_snapshot_unlocked(cache_dir: &Path, account_id: &str) -> EpochSnapshot {
    let epochs = read_epochs_unlocked(cache_dir);
    let get_u64 = |k: &str| epochs.get(k).and_then(Value::as_u64).unwrap_or(0);
    EpochSnapshot {
        all: get_u64("__all__"),
        account: get_u64(&format!("acc:{account_id}")),
        plugins: get_u64(&format!("plugins:{account_id}")),
    }
}

pub(super) fn read_cache_entry_file(path: &Path) -> Option<DiskCacheEntry> {
    let uid = current_uid();
    let meta = fs::symlink_metadata(path).ok()?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return None;
    }
    if metadata_uid(&meta) != uid {
        return None;
    }
    let raw = fs::read_to_string(path).ok()?;
    serde_json::from_str::<DiskCacheEntry>(&raw).ok()
}

pub(super) fn enforce_cache_lru_unlocked(cache_dir: &Path) {
    let Ok(entries) = fs::read_dir(cache_dir) else {
        return;
    };
    let mut files: Vec<(PathBuf, i64, u64)> = Vec::new();
    let mut total_bytes: u64 = 0;
    for ent in entries.flatten() {
        let name = ent.file_name().to_string_lossy().into_owned();
        if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
            continue;
        }
        let path = ent.path();
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if meta.file_type().is_symlink() || !meta.file_type().is_file() {
            continue;
        }
        let len = meta.len();
        total_bytes = total_bytes.saturating_add(len);
        let accessed = read_cache_entry_file(&path)
            .map(|e| e.last_accessed_unix_s)
            .unwrap_or(0);
        files.push((path, accessed, len));
    }
    if files.len() <= MAX_CACHE_ENTRIES && total_bytes <= MAX_CACHE_TOTAL_BYTES as u64 {
        return;
    }
    files.sort_by_key(|(_, accessed, _)| *accessed);
    let mut remaining_count = files.len();
    for (path, _, len) in files {
        if remaining_count <= MAX_CACHE_ENTRIES && total_bytes <= MAX_CACHE_TOTAL_BYTES as u64 {
            break;
        }
        if fs::remove_file(&path).is_ok() {
            remaining_count = remaining_count.saturating_sub(1);
            total_bytes = total_bytes.saturating_sub(len);
        }
    }
}

pub(super) fn is_existing_safe_cache_dir(cache_dir: &Path) -> bool {
    match fs::symlink_metadata(cache_dir) {
        Ok(_) => {
            assert_safe_private_dir(cache_dir, true, Some(current_uid()), "PDD Codex cache").is_ok()
        }
        Err(_) => false,
    }
}

pub fn purge_codex_catalog_cache_for_account(env: &BTreeMap<String, String>, account_id: &str) {
    let _ = purge_codex_catalog_cache_for_account_checked(env, account_id);
}

pub fn purge_codex_catalog_cache_for_account_checked(
    env: &BTreeMap<String, String>,
    account_id: &str,
) -> Result<(), String> {
    let trimmed = account_id.trim();
    if trimmed.is_empty() {
        return Ok(());
    }
    let cache_dir = codex_cache_dir_path(env);
    match fs::symlink_metadata(&cache_dir) {
        Ok(_) => {
            assert_safe_private_dir(&cache_dir, true, Some(current_uid()), "PDD Codex cache")?;
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(err) => return Err(err.to_string()),
    }
    let opts = DirectoryLockOptions::standard("lock", "lock_timeout", "PDD Codex cache");
    with_directory_lock(&cache_dir, &opts, || {
        let mut first_err: Option<String> = None;
        let mut epochs = read_epochs_unlocked(&cache_dir);
        let key = format!("acc:{trimmed}");
        let next = epochs.get(&key).and_then(Value::as_u64).unwrap_or(0) + 1;
        epochs.insert(key, json!(next));
        let epochs_path = cache_dir.join(CACHE_EPOCHS_FILE);
        if fs::symlink_metadata(&epochs_path).is_ok_and(|m| m.file_type().is_symlink()) {
            return Err(crate::core::types::CloudAccountsError::new(
                "refusing symlink at epochs file",
                "io_error",
            ));
        }
        let body = Value::Object(epochs).to_string();
        if let Err(err) = write_atomic_private(&epochs_path, body.as_bytes(), 0o700, 0o600) {
            return Err(crate::core::types::CloudAccountsError::new(err, "io_error"));
        }
        match fs::read_dir(&cache_dir) {
            Ok(entries) => {
                for ent in entries {
                    let ent = match ent {
                        Ok(ent) => ent,
                        Err(err) => {
                            first_err.get_or_insert_with(|| err.to_string());
                            continue;
                        }
                    };
                    let name = ent.file_name().to_string_lossy().into_owned();
                    if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
                        continue;
                    }
                    let path = ent.path();
                    let meta = match fs::symlink_metadata(&path) {
                        Ok(m) => m,
                        Err(err) if err.kind() == std::io::ErrorKind::NotFound => continue,
                        Err(err) => {
                            first_err.get_or_insert_with(|| err.to_string());
                            continue;
                        }
                    };
                    if meta.file_type().is_symlink()
                        || !meta.file_type().is_file()
                        || metadata_uid(&meta) != current_uid()
                    {
                        continue;
                    }
                    let raw = match fs::read_to_string(&path) {
                        Ok(raw) => raw,
                        Err(err) if err.kind() == std::io::ErrorKind::NotFound => continue,
                        Err(err) => {
                            first_err.get_or_insert_with(|| err.to_string());
                            continue;
                        }
                    };
                    if let Ok(entry) = serde_json::from_str::<DiskCacheEntry>(&raw) {
                        if entry.account_id == trimmed {
                            if let Err(err) = fs::remove_file(&path) {
                                if err.kind() != std::io::ErrorKind::NotFound {
                                    first_err.get_or_insert_with(|| err.to_string());
                                }
                            }
                        }
                    }
                }
            }
            Err(err) => {
                first_err.get_or_insert_with(|| err.to_string());
            }
        }
        match first_err {
            Some(msg) => Err(crate::core::types::CloudAccountsError::new(msg, "io_error")),
            None => Ok(()),
        }
    })
    .map_err(|err| err.message().to_string())
}

pub fn purge_all_codex_catalog_cache(env: &BTreeMap<String, String>) {
    let cache_dir = codex_cache_dir_path(env);
    if !is_existing_safe_cache_dir(&cache_dir) {
        return;
    }
    purge_all_in_dir(&cache_dir);
}

pub(super) fn purge_account_in_dir(cache_dir: &Path, account_id: &str) {
    let _ = with_cache_lock(cache_dir, || {
        let mut epochs = read_epochs_unlocked(cache_dir);
        let key = format!("acc:{account_id}");
        let next = epochs.get(&key).and_then(Value::as_u64).unwrap_or(0) + 1;
        epochs.insert(key, json!(next));
        write_epochs_unlocked(cache_dir, &epochs);

        if let Ok(entries) = fs::read_dir(cache_dir) {
            for ent in entries.flatten() {
                let name = ent.file_name().to_string_lossy().into_owned();
                if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
                    continue;
                }
                let path = ent.path();
                if let Some(entry) = read_cache_entry_file(&path) {
                    if entry.account_id == account_id {
                        unlink_quiet(&path);
                    }
                }
            }
        }
    });
}

pub(super) fn purge_plugins_in_dir(cache_dir: &Path, account_id: &str) {
    let _ = with_cache_lock(cache_dir, || {
        let mut epochs = read_epochs_unlocked(cache_dir);
        let key = format!("plugins:{account_id}");
        let next = epochs.get(&key).and_then(Value::as_u64).unwrap_or(0) + 1;
        epochs.insert(key, json!(next));
        write_epochs_unlocked(cache_dir, &epochs);

        if let Ok(entries) = fs::read_dir(cache_dir) {
            for ent in entries.flatten() {
                let name = ent.file_name().to_string_lossy().into_owned();
                if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
                    continue;
                }
                let path = ent.path();
                if let Some(entry) = read_cache_entry_file(&path) {
                    if entry.account_id == account_id
                        && entry.canonical_path == "/ps/plugins/installed"
                    {
                        unlink_quiet(&path);
                    }
                }
            }
        }
    });
}

pub(super) fn purge_all_in_dir(cache_dir: &Path) {
    let _ = with_cache_lock(cache_dir, || {
        let mut epochs = read_epochs_unlocked(cache_dir);
        let next = epochs.get("__all__").and_then(Value::as_u64).unwrap_or(0) + 1;
        epochs.insert("__all__".to_string(), json!(next));
        write_epochs_unlocked(cache_dir, &epochs);

        if let Ok(entries) = fs::read_dir(cache_dir) {
            for ent in entries.flatten() {
                let name = ent.file_name().to_string_lossy().into_owned();
                if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
                    continue;
                }
                let path = ent.path();
                if fs::symlink_metadata(&path)
                    .is_ok_and(|m| !m.file_type().is_symlink() && m.file_type().is_file())
                {
                    unlink_quiet(&path);
                }
            }
        }
    });
}

pub(super) fn mark_models_stale_in_dir(cache_dir: &Path, account_id: &str) {
    let _ = with_cache_lock(cache_dir, || {
        if let Ok(entries) = fs::read_dir(cache_dir) {
            for ent in entries.flatten() {
                let name = ent.file_name().to_string_lossy().into_owned();
                if !name.ends_with(".json") || name == CACHE_EPOCHS_FILE {
                    continue;
                }
                let path = ent.path();
                if let Some(mut entry) = read_cache_entry_file(&path) {
                    if entry.account_id == account_id && entry.canonical_path == "/codex/models" {
                        entry.stale = true;
                        if let Ok(txt) = serde_json::to_string(&entry) {
                            let _ = write_atomic_private(&path, txt.as_bytes(), 0o700, 0o600);
                        }
                    }
                }
            }
        }
    });
}

pub(super) fn read_entry_and_epoch(
    cache_dir: &Path,
    account_id: &str,
    cache_key: &str,
) -> (Option<DiskCacheEntry>, EpochSnapshot) {
    with_cache_lock(cache_dir, || {
        let epoch = read_epoch_snapshot_unlocked(cache_dir, account_id);
        let path = cache_dir.join(cache_entry_filename(cache_key));
        let entry = read_cache_entry_file(&path).filter(|e| e.cache_key == cache_key);
        (entry, epoch)
    })
    .unwrap_or((None, EpochSnapshot::default()))
}

pub(super) fn touch_entry_accessed(cache_dir: &Path, cache_key: &str, now_unix_s: i64) {
    let _ = with_cache_lock(cache_dir, || {
        let path = cache_dir.join(cache_entry_filename(cache_key));
        if let Some(mut entry) = read_cache_entry_file(&path) {
            if entry.cache_key == cache_key {
                entry.last_accessed_unix_s = now_unix_s;
                if let Ok(txt) = serde_json::to_string(&entry) {
                    let _ = write_atomic_private(&path, txt.as_bytes(), 0o700, 0o600);
                }
            }
        }
    });
}

pub(super) fn store_entry_if_epoch_unchanged(
    cache_dir: &Path,
    entry: &DiskCacheEntry,
    expected_epoch: EpochSnapshot,
) -> bool {
    with_cache_lock(cache_dir, || {
        let current = read_epoch_snapshot_unlocked(cache_dir, &entry.account_id);
        if current.all != expected_epoch.all || current.account != expected_epoch.account {
            return false;
        }
        if entry.canonical_path == "/ps/plugins/installed"
            && current.plugins != expected_epoch.plugins
        {
            return false;
        }
        let path = cache_dir.join(cache_entry_filename(&entry.cache_key));
        if fs::symlink_metadata(&path).is_ok_and(|m| m.file_type().is_symlink()) {
            return false;
        }
        let Ok(txt) = serde_json::to_string(entry) else {
            return false;
        };
        if write_atomic_private(&path, txt.as_bytes(), 0o700, 0o600).is_ok() {
            enforce_cache_lru_unlocked(cache_dir);
            true
        } else {
            false
        }
    })
    .unwrap_or(false)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn refresh_entry_on_304_if_epoch_unchanged(
    cache_dir: &Path,
    account_id: &str,
    canonical_path: &str,
    cache_key: &str,
    expected_epoch: EpochSnapshot,
    now_unix_s: i64,
    new_etag: Option<&str>,
    new_x_models_etag: Option<&str>,
    new_last_modified: Option<&str>,
) -> Option<DiskCacheEntry> {
    with_cache_lock(cache_dir, || {
        let current = read_epoch_snapshot_unlocked(cache_dir, account_id);
        if current.all != expected_epoch.all || current.account != expected_epoch.account {
            return None;
        }
        if canonical_path == "/ps/plugins/installed" && current.plugins != expected_epoch.plugins {
            return None;
        }
        let path = cache_dir.join(cache_entry_filename(cache_key));
        let mut entry = read_cache_entry_file(&path)?;
        if entry.cache_key != cache_key {
            return None;
        }
        entry.stale = false;
        entry.fetched_at_unix_s = now_unix_s;
        entry.last_accessed_unix_s = now_unix_s;
        if let Some(etag) = new_etag.map(str::trim).filter(|s| !s.is_empty()) {
            entry.etag = Some(etag.to_string());
        }
        if let Some(xme) = new_x_models_etag.map(str::trim).filter(|s| !s.is_empty()) {
            entry.x_models_etag = Some(xme.to_string());
        }
        if let Some(lm) = new_last_modified.map(str::trim).filter(|s| !s.is_empty()) {
            entry.last_modified = Some(lm.to_string());
        }
        if let Ok(txt) = serde_json::to_string(&entry) {
            let _ = write_atomic_private(&path, txt.as_bytes(), 0o700, 0o600);
        }
        Some(entry)
    })
    .flatten()
}
