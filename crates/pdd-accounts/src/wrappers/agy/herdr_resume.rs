// Prompt: prompts/cli/pdd-agy.prompt.md

use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

pub(super) fn agy_pid_record(
    pid: u32,
    env: &BTreeMap<String, String>,
    record_herdr_pane: bool,
) -> Value {
    let mut rec = json!({ "pid": pid });
    if record_herdr_pane {
        if let Some(pane_id) = crate::wrappers::session::get_env_key(env, "HERDR_PANE_ID")
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            rec["herdr_pane_id"] = Value::String(pane_id.to_string());
        }
    }
    rec
}

fn normalize_resume_path_for_platform(raw: &str, is_windows: bool) -> String {
    let s = if is_windows {
        if let Some(rest) = raw
            .strip_prefix(r"\\?\UNC\")
            .or_else(|| raw.strip_prefix(r"\\?\unc\"))
        {
            std::borrow::Cow::Owned(format!(r"\\{rest}"))
        } else if let Some(rest) = raw.strip_prefix(r"\\?\") {
            std::borrow::Cow::Borrowed(rest)
        } else {
            std::borrow::Cow::Borrowed(raw)
        }
    } else {
        std::borrow::Cow::Borrowed(raw)
    };
    if is_windows {
        let trimmed = s.trim_end_matches(['\\', '/']);
        if trimmed.is_empty() {
            s.chars().next().map_or_else(String::new, |c| c.to_string())
        } else if trimmed.len() == 2 && trimmed.as_bytes()[1] == b':' {
            format!(r"{trimmed}\")
        } else {
            trimmed.to_string()
        }
    } else {
        let trimmed = s.trim_end_matches('/');
        if trimmed.is_empty() && s.starts_with('/') {
            "/".to_string()
        } else {
            trimmed.to_string()
        }
    }
}

fn push_resume_key_candidates(keys: &mut Vec<String>, raw: &str, is_windows: bool) {
    let normalized = normalize_resume_path_for_platform(raw, is_windows);
    if !normalized.is_empty() && !keys.iter().any(|existing| existing == &normalized) {
        keys.push(normalized.clone());
    }
    // Preserve exact original spelling alongside Windows normalized paths so an existing
    // verbatim `\\?\C:\...` entry in `last_conversations.json` remains reachable.
    if is_windows && !raw.is_empty() && raw != normalized && !keys.iter().any(|e| e == raw) {
        keys.push(raw.to_string());
    }
}

pub(super) fn workspace_resume_keys(cwd: &Path, env: &BTreeMap<String, String>) -> Vec<String> {
    let mut keys = Vec::with_capacity(4);
    let canonical_cwd = fs::canonicalize(cwd).ok();
    // Match `agy`'s own Go `os.Getwd()` lookup priority: validated logical `$PWD` first,
    // then raw `cwd`, then canonical `cwd` so `--continue` reporting always agrees with `agy`.
    if let Some(ref canon) = canonical_cwd {
        if let Some(pwd) =
            crate::wrappers::session::get_env_key(env, "PWD").filter(|s| !s.is_empty())
        {
            let pwd_path = Path::new(pwd);
            if pwd_path.is_absolute() && fs::canonicalize(pwd_path).ok().as_ref() == Some(canon) {
                push_resume_key_candidates(&mut keys, pwd, cfg!(windows));
            }
        }
    }
    if let Some(raw_str) = cwd.to_str() {
        push_resume_key_candidates(&mut keys, raw_str, cfg!(windows));
    }
    if let Some(ref canon) = canonical_cwd {
        if let Some(canon_str) = canon.to_str() {
            push_resume_key_candidates(&mut keys, canon_str, cfg!(windows));
        }
    }
    keys
}

pub(super) fn lookup_workspace_conversation<'a>(
    index: &'a BTreeMap<String, String>,
    workspace_keys: &[String],
) -> Option<&'a str> {
    workspace_keys
        .iter()
        .find_map(|key| index.get(key).map(String::as_str))
}

pub(super) fn changed_workspace_conversation<'a>(
    previous: &BTreeMap<String, String>,
    latest: &'a BTreeMap<String, String>,
    workspace_keys: &[String],
) -> Option<&'a str> {
    workspace_keys.iter().find_map(|key| {
        let new_id = latest.get(key).map(String::as_str)?;
        let old_id = previous.get(key).map(String::as_str);
        (old_id != Some(new_id)).then_some(new_id)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wrappers::agy_profile::Profile;

    #[test]
    fn changed_workspace_conversation_detects_raw_fallback_update_when_canonical_unchanged() {
        let keys = vec!["/private/var/work".to_string(), "/var/work".to_string()];
        let prev = BTreeMap::from([
            ("/private/var/work".to_string(), "old-canon".to_string()),
            ("/var/work".to_string(), "old-raw".to_string()),
        ]);
        let latest = BTreeMap::from([
            ("/private/var/work".to_string(), "old-canon".to_string()),
            ("/var/work".to_string(), "new-raw-42".to_string()),
        ]);
        assert_eq!(
            changed_workspace_conversation(&prev, &latest, &keys),
            Some("new-raw-42")
        );
        assert_eq!(changed_workspace_conversation(&prev, &prev, &keys), None);
    }

    #[cfg(unix)]
    #[test]
    fn workspace_resume_keys_includes_validated_pwd_and_reconciles_aliases_on_merge() {
        let tmp = tempfile::tempdir().unwrap();
        let personal = tmp.path().join("personal");
        let isolated = tmp.path().join("isolated");
        let real_ws = tmp.path().join("real-ws");
        let link_ws = tmp.path().join("link-ws");
        fs::create_dir_all(&personal).unwrap();
        fs::create_dir_all(&real_ws).unwrap();
        std::os::unix::fs::symlink(&real_ws, &link_ws).unwrap();

        let canon_str = fs::canonicalize(&real_ws)
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let link_str = link_ws.to_string_lossy().into_owned();

        let personal_idx_path =
            personal.join(".gemini/antigravity-cli/cache/last_conversations.json");
        fs::create_dir_all(personal_idx_path.parent().unwrap()).unwrap();
        fs::write(
            &personal_idx_path,
            serde_json::to_vec(&json!({
                &canon_str: "old-canon",
                &link_str: "old-link",
            }))
            .unwrap(),
        )
        .unwrap();

        let profile = Profile::stage(&personal, &isolated).unwrap();
        let mut env = BTreeMap::new();
        env.insert("PWD".to_string(), link_str.clone());
        let keys = workspace_resume_keys(&real_ws, &env);
        assert!(keys.contains(&canon_str));
        assert!(keys.contains(&link_str));

        let previous = profile.resume_index().unwrap().unwrap();
        let mut latest = previous.clone();
        latest.insert(link_str.clone(), "new-raw-42".to_string());
        assert_eq!(
            changed_workspace_conversation(&previous, &latest, &keys),
            Some("new-raw-42")
        );
        let mut expected_personal: BTreeMap<String, Option<String>> = keys
            .iter()
            .map(|k| (k.clone(), previous.get(k).cloned()))
            .collect();
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &previous,
                    &latest,
                    &keys,
                    Some("new-raw-42"),
                    &mut expected_personal,
                )
                .unwrap(),
            crate::wrappers::agy_profile::MergeResumeOutcome::Applied
        );

        let merged: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(&personal_idx_path).unwrap()).unwrap();
        assert_eq!(
            merged.get(&link_str).map(String::as_str),
            Some("new-raw-42")
        );
        assert_eq!(
            merged.get(&canon_str).map(String::as_str),
            Some("new-raw-42")
        );
        assert_eq!(
            lookup_workspace_conversation(&merged, &keys),
            Some("new-raw-42")
        );

        let previous2 = latest;
        let mut latest2 = previous2.clone();
        latest2.insert(link_str.clone(), "new-raw-99".to_string());
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &previous2,
                    &latest2,
                    &keys,
                    Some("new-raw-99"),
                    &mut expected_personal,
                )
                .unwrap(),
            crate::wrappers::agy_profile::MergeResumeOutcome::Applied
        );
        let merged2: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(&personal_idx_path).unwrap()).unwrap();
        assert_eq!(
            merged2.get(&link_str).map(String::as_str),
            Some("new-raw-99")
        );
        assert_eq!(
            merged2.get(&canon_str).map(String::as_str),
            Some("new-raw-99")
        );

        let mut ext = merged2.clone();
        ext.insert(canon_str.clone(), "external-X".to_string());
        fs::write(&personal_idx_path, serde_json::to_vec(&ext).unwrap()).unwrap();
        let previous3 = latest2;
        let mut latest3 = previous3.clone();
        latest3.insert(link_str.clone(), "new-raw-100".to_string());
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &previous3,
                    &latest3,
                    &keys,
                    Some("new-raw-100"),
                    &mut expected_personal,
                )
                .unwrap(),
            crate::wrappers::agy_profile::MergeResumeOutcome::Applied
        );
        let merged3: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(&personal_idx_path).unwrap()).unwrap();
        assert_eq!(
            merged3.get(&canon_str).map(String::as_str),
            Some("external-X"),
            "concurrent external edit on personal canonical entry must be preserved"
        );
        assert_eq!(
            merged3.get(&link_str).map(String::as_str),
            Some("new-raw-100")
        );
    }

    #[test]
    fn normalize_resume_path_handles_windows_verbatim_and_drive_roots() {
        assert_eq!(
            normalize_resume_path_for_platform(r"\\?\C:\Users\dev\repo\", true),
            r"C:\Users\dev\repo"
        );
        assert_eq!(normalize_resume_path_for_platform(r"\\?\C:\", true), r"C:\");
        assert_eq!(normalize_resume_path_for_platform(r"C:\", true), r"C:\");
        assert_eq!(
            normalize_resume_path_for_platform(r"\\?\UNC\server\share\proj\", true),
            r"\\server\share\proj"
        );
        assert_eq!(
            normalize_resume_path_for_platform("/var/work///", false),
            "/var/work"
        );
        assert_eq!(normalize_resume_path_for_platform("///", false), "/");

        let mut win_keys = Vec::new();
        push_resume_key_candidates(&mut win_keys, r"\\?\C:\Users\dev\repo\", true);
        assert_eq!(
            win_keys,
            vec![
                r"C:\Users\dev\repo".to_string(),
                r"\\?\C:\Users\dev\repo\".to_string(),
            ],
            "Windows normalization must preserve original verbatim spelling alongside normalized key"
        );
    }

    #[cfg(unix)]
    #[test]
    fn workspace_resume_keys_prefers_validated_pwd_over_canonical_when_diverged() {
        let tmp = tempfile::tempdir().unwrap();
        let real_ws = tmp.path().join("real-ws");
        let link_ws = tmp.path().join("link-ws");
        fs::create_dir_all(&real_ws).unwrap();
        std::os::unix::fs::symlink(&real_ws, &link_ws).unwrap();
        let canon_str = fs::canonicalize(&real_ws)
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let link_str = link_ws.to_string_lossy().into_owned();
        let env = BTreeMap::from([("PWD".to_string(), link_str.clone())]);
        let keys = workspace_resume_keys(&real_ws, &env);
        assert_eq!(keys[0], link_str);
        let idx = BTreeMap::from([
            (canon_str, "conv-real-older".to_string()),
            (link_str, "conv-link-active".to_string()),
        ]);
        assert_eq!(
            lookup_workspace_conversation(&idx, &keys),
            Some("conv-link-active")
        );
    }
}
