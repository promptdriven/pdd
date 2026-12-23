// Prompt: prompts/cli/accounts-cli.prompt.md

//! Account lookup, GitHub user resolution, and share/unshare payload helpers
//! matching `src/accounts/share-helpers.mjs`.

use super::format::sanitize_label;
use crate::cloud::client::{
    cloud_accounts_request, encode_path_segment, list_cloud_accounts, CloudRequestOptions,
};
use crate::core::types::{sanitize_inline_text, CloudAccountsError};
use pdd_infra::subprocess::run_direct_command;
use regex::Regex;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::sync::OnceLock;

const SHARE_ARRAY_FIELDS: &[&str] = &[
    "shares",
    "shared_with",
    "active_shares",
    "pending_shares",
    "pending_invites",
    "invites",
    "accepted_users",
    "accepted_logins",
];

fn valid_slug_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,79}$").expect("re"))
}

pub struct ListedAccounts {
    accounts: Vec<Value>,
    pending_invites: Vec<Value>,
}

impl ListedAccounts {
    pub fn accounts(&self) -> &[Value] {
        &self.accounts
    }

    pub fn pending_invites(&self) -> &[Value] {
        &self.pending_invites
    }

    pub fn into_parts(self) -> (Vec<Value>, Vec<Value>) {
        (self.accounts, self.pending_invites)
    }
}

pub fn fetch_accounts_list(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    refresh: bool,
) -> Result<ListedAccounts, CloudAccountsError> {
    Ok(listed_from(&list_cloud_accounts(
        refresh, cwd, env, 30_000, None,
    )?))
}

/// The saved Cloud list (no live refresh) with a short budget and no retry, for the
/// `pdd accounts` fallback after a failed refresh.
pub fn fetch_saved_accounts_list(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<ListedAccounts, CloudAccountsError> {
    Ok(listed_from(&list_cloud_accounts(
        false,
        cwd,
        env,
        5_000,
        Some(0),
    )?))
}

fn listed_from(data: &Value) -> ListedAccounts {
    let accounts = data
        .get("accounts")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    let pending_invites = data
        .get("pending_invites")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    ListedAccounts {
        accounts,
        pending_invites,
    }
}

pub fn is_non_owner_account(acc: &Value) -> bool {
    let Some(obj) = acc.as_object() else {
        return false;
    };
    if let Some(owner) = obj.get("is_owner").and_then(Value::as_bool) {
        return !owner;
    }
    if obj.get("shared").and_then(Value::as_bool) == Some(true) {
        return true;
    }
    if let Some(role) = obj
        .get("role")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        if !role.eq_ignore_ascii_case("owner") {
            return true;
        }
    }
    for key in ["access_type", "share_type", "share_kind"] {
        if let Some(kind) = obj
            .get(key)
            .and_then(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
        {
            if !kind.eq_ignore_ascii_case("owner") && !kind.eq_ignore_ascii_case("owned") {
                return true;
            }
        }
    }
    false
}

pub fn is_owned_account(acc: &Value) -> bool {
    if !acc.is_object() || acc.get("revoked").and_then(Value::as_bool) == Some(true) {
        return false;
    }
    !is_non_owner_account(acc)
}

pub fn resolve_github_user(
    login: &str,
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<(String, Option<i64>), CloudAccountsError> {
    let args = vec![
        "api".to_string(),
        format!("users/{}", encode_path_segment(login)),
    ];
    let res = run_direct_command("gh", &args, cwd, env, 3000);
    let parsed: Option<Value> = if res.spawn_error().is_none() && res.exit_code() == Some(0) {
        serde_json::from_str(res.stdout()).ok()
    } else {
        None
    };

    if let Some(ref p) = parsed {
        if let Some(ty) = p.get("type").and_then(Value::as_str) {
            if ty == "Organization" {
                return Err(CloudAccountsError::new(
                    format!(
                        "\"{login}\" is a GitHub organization. Pass --with {login}/<team> to share with an organization team."
                    ),
                    "organization_requires_team",
                ));
            }
            if ty != "User" {
                return Err(CloudAccountsError::new(
                    format!("\"{login}\" is not a GitHub user account."),
                    "invalid_share_target",
                ));
            }
        }
    }

    let resolved_login = parsed
        .as_ref()
        .and_then(|p| p.get("login").and_then(Value::as_str))
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(login)
        .to_string();
    let uid = parsed
        .as_ref()
        .and_then(|p| p.get("id").and_then(Value::as_i64));
    Ok((resolved_login, uid))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ShareTarget {
    Org {
        raw: String,
        org: String,
    },
    Team {
        raw: String,
        org: String,
        team: String,
    },
    User {
        raw: String,
        login: String,
    },
}

pub fn parse_with_targets(raw_with: &str) -> Result<Vec<ShareTarget>, String> {
    if raw_with.trim().is_empty() {
        return Ok(Vec::new());
    }
    let slug_re = valid_slug_re();
    let mut seen = BTreeSet::new();
    let mut targets = Vec::new();
    for raw_part in raw_with.split(',') {
        let item = raw_part.trim();
        if item.is_empty() {
            return Err(
                "Share target list contains an empty entry. Pass --with USER|ORG/TEAM[,...]."
                    .to_string(),
            );
        }
        if item.chars().any(char::is_whitespace) {
            return Err(format!(
                "Invalid share target \"{item}\". Separate multiple targets with commas."
            ));
        }
        if let Some(org) = item.strip_prefix('@') {
            if org.is_empty() || org.contains('/') || !slug_re.is_match(org) {
                return Err(format!(
                    "Invalid organization target \"{item}\". Use @ORG or ORG/TEAM."
                ));
            }
            let key = format!("org:{}", org.to_ascii_lowercase());
            if seen.insert(key) {
                targets.push(ShareTarget::Org {
                    raw: item.to_string(),
                    org: org.to_string(),
                });
            }
            continue;
        }
        if item.contains('/') {
            let parts: Vec<&str> = item.split('/').collect();
            if parts.len() != 2
                || parts[0].is_empty()
                || parts[1].is_empty()
                || !slug_re.is_match(parts[0])
                || !slug_re.is_match(parts[1])
            {
                return Err("Use ORG/TEAM for team sharing.".to_string());
            }
            let key = format!(
                "team:{}/{}",
                parts[0].to_ascii_lowercase(),
                parts[1].to_ascii_lowercase()
            );
            if seen.insert(key) {
                targets.push(ShareTarget::Team {
                    raw: item.to_string(),
                    org: parts[0].to_string(),
                    team: parts[1].to_string(),
                });
            }
            continue;
        }
        if !slug_re.is_match(item) {
            return Err(format!("Invalid GitHub user target \"{item}\"."));
        }
        let key = format!("user:{}", item.to_ascii_lowercase());
        if seen.insert(key) {
            targets.push(ShareTarget::User {
                raw: item.to_string(),
                login: item.to_string(),
            });
        }
    }
    Ok(targets)
}

#[derive(Debug, Clone)]
pub struct SharePayload {
    display: String,
    body: Value,
}

impl SharePayload {
    pub fn display(&self) -> &str {
        &self.display
    }

    pub fn body(&self) -> &Value {
        &self.body
    }
}

pub fn resolve_share_payloads(
    parsed_targets: &[ShareTarget],
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<Vec<SharePayload>, CloudAccountsError> {
    let mut payloads = Vec::with_capacity(parsed_targets.len());
    for target in parsed_targets {
        match target {
            ShareTarget::Org { org, .. } => payloads.push(SharePayload {
                display: format!("@{org}"),
                body: json!({ "org": org }),
            }),
            ShareTarget::Team { org, team, .. } => payloads.push(SharePayload {
                display: format!("{org}/{team}"),
                body: json!({ "org": org, "team": team }),
            }),
            ShareTarget::User { raw, login } => {
                let (res_login, uid) = resolve_github_user(login, cwd, env)?;
                let mut body = json!({ "github_login": res_login });
                if let Some(id) = uid {
                    if let Some(obj) = body.as_object_mut() {
                        obj.insert("github_user_id".to_string(), Value::from(id));
                    }
                }
                payloads.push(SharePayload {
                    display: raw.clone(),
                    body,
                });
            }
        }
    }
    Ok(payloads)
}

fn share_payload_key(item: &SharePayload) -> String {
    let b = &item.body;
    if let (Some(org), Some(team)) = (
        b.get("org").and_then(Value::as_str),
        b.get("team").and_then(Value::as_str),
    ) {
        return format!(
            "team:{}/{}",
            org.to_ascii_lowercase(),
            team.to_ascii_lowercase()
        );
    }
    if let Some(org) = b.get("org").and_then(Value::as_str) {
        return format!("org:{}", org.to_ascii_lowercase());
    }
    if let Some(login) = b.get("github_login").and_then(Value::as_str) {
        return format!("user:{}", login.to_ascii_lowercase());
    }
    if let Some(uid) = b.get("github_user_id").and_then(Value::as_i64) {
        return format!("uid:{uid}");
    }
    String::new()
}

fn add_raw_share_entry_keys(keys: &mut BTreeSet<String>, entry: &Value) {
    if let Some(s) = entry.as_str() {
        let trimmed = s.trim();
        if trimmed.is_empty() {
            return;
        }
        if let Some(org) = trimmed.strip_prefix('@') {
            keys.insert(format!("org:{}", org.to_ascii_lowercase()));
        } else if trimmed.contains('/') {
            keys.insert(format!("team:{}", trimmed.to_ascii_lowercase()));
        } else {
            keys.insert(format!("user:{}", trimmed.to_ascii_lowercase()));
        }
        return;
    }
    let Some(obj) = entry.as_object() else {
        return;
    };
    let st = obj
        .get("state")
        .and_then(Value::as_str)
        .map(str::to_ascii_lowercase)
        .unwrap_or_default();
    if matches!(
        st.as_str(),
        "revoked" | "declined" | "cancelled" | "expired"
    ) {
        return;
    }
    if let (Some(org), Some(team)) = (
        obj.get("org").and_then(Value::as_str),
        obj.get("team").and_then(Value::as_str),
    ) {
        keys.insert(format!(
            "team:{}/{}",
            org.to_ascii_lowercase(),
            team.to_ascii_lowercase()
        ));
        return;
    }
    if let Some(team) = obj.get("team").and_then(Value::as_str) {
        if team.contains('/') {
            keys.insert(format!("team:{}", team.to_ascii_lowercase()));
            return;
        }
    }
    if let Some(org) = obj.get("org").and_then(Value::as_str) {
        keys.insert(format!("org:{}", org.to_ascii_lowercase()));
        return;
    }
    for key in [
        "github_login",
        "recipient_login",
        "invited_login",
        "login",
        "user",
    ] {
        if let Some(login) = obj.get(key).and_then(Value::as_str).map(str::trim) {
            if !login.is_empty() {
                keys.insert(format!("user:{}", login.to_ascii_lowercase()));
                break;
            }
        }
    }
    for key in ["github_user_id", "recipient_github_id", "user_id"] {
        if let Some(uid) = obj.get(key).and_then(Value::as_i64) {
            keys.insert(format!("uid:{uid}"));
            break;
        }
    }
}

pub fn collect_existing_share_keys(
    account: &Value,
    pending_invites: &[Value],
    session_shared_keys: Option<&BTreeSet<String>>,
) -> BTreeSet<String> {
    let mut keys = BTreeSet::new();
    let Some(obj) = account.as_object() else {
        return keys;
    };
    let acc_id = obj.get("account_id").and_then(Value::as_str);
    for field in SHARE_ARRAY_FIELDS {
        if let Some(arr) = obj.get(*field).and_then(Value::as_array) {
            for entry in arr {
                add_raw_share_entry_keys(&mut keys, entry);
            }
        }
    }
    if let Some(arr) = obj.get("org_shares").and_then(Value::as_array) {
        for org in arr.iter().filter_map(Value::as_str) {
            let t = org.trim().trim_start_matches('@');
            if !t.is_empty() {
                keys.insert(format!("org:{}", t.to_ascii_lowercase()));
            }
        }
    }
    if let Some(arr) = obj.get("team_shares").and_then(Value::as_array) {
        for team in arr.iter().filter_map(Value::as_str) {
            let t = team.trim();
            if !t.is_empty() {
                keys.insert(format!("team:{}", t.to_ascii_lowercase()));
            }
        }
    }
    if let Some(arr) = obj.get("accepted_user_ids").and_then(Value::as_array) {
        for uid in arr.iter().filter_map(Value::as_i64) {
            keys.insert(format!("uid:{uid}"));
        }
    }
    if let Some(aid) = acc_id {
        for inv in pending_invites {
            if inv.get("account_id").and_then(Value::as_str) == Some(aid) {
                add_raw_share_entry_keys(&mut keys, inv);
            }
        }
        if let Some(sk_set) = session_shared_keys {
            let prefix = format!("{aid}:");
            for sk in sk_set {
                if let Some(rest) = sk.strip_prefix(&prefix) {
                    keys.insert(rest.to_string());
                }
            }
        }
    }
    keys
}

pub fn extract_share_payloads_from_account(
    account: &Value,
    pending_invites: &[Value],
) -> Vec<SharePayload> {
    let Some(obj) = account.as_object() else {
        return Vec::new();
    };
    let mut login_to_uid: BTreeMap<String, i64> = BTreeMap::new();
    let mut covered_uids: BTreeSet<i64> = BTreeSet::new();

    let mut inspect_entry = |entry: &Value| {
        let Some(eobj) = entry.as_object() else {
            return;
        };
        let st = eobj
            .get("state")
            .and_then(Value::as_str)
            .map(str::to_ascii_lowercase)
            .unwrap_or_default();
        if matches!(
            st.as_str(),
            "revoked" | "declined" | "cancelled" | "expired"
        ) || eobj.contains_key("team")
            || eobj.contains_key("org")
        {
            return;
        }
        let login = [
            "github_login",
            "recipient_login",
            "invited_login",
            "login",
            "user",
        ]
        .iter()
        .find_map(|k| eobj.get(*k).and_then(Value::as_str))
        .map(|s| s.trim().to_ascii_lowercase())
        .unwrap_or_default();
        let uid = ["github_user_id", "recipient_github_id", "user_id"]
            .iter()
            .find_map(|k| eobj.get(*k).and_then(Value::as_i64));
        if !login.is_empty() {
            if let Some(u) = uid {
                login_to_uid.insert(login, u);
                covered_uids.insert(u);
            }
        }
    };

    for field in SHARE_ARRAY_FIELDS {
        if let Some(arr) = obj.get(*field).and_then(Value::as_array) {
            for entry in arr {
                inspect_entry(entry);
            }
        }
    }
    if let Some(aid) = obj.get("account_id").and_then(Value::as_str) {
        for inv in pending_invites {
            if inv.get("account_id").and_then(Value::as_str) == Some(aid) {
                inspect_entry(inv);
            }
        }
    }

    let mut existing = Vec::new();
    for k in collect_existing_share_keys(account, pending_invites, None) {
        if let Some(org) = k.strip_prefix("org:") {
            existing.push(SharePayload {
                display: format!("@{org}"),
                body: json!({ "org": org }),
            });
        } else if let Some(rest) = k.strip_prefix("team:") {
            let mut parts = rest.splitn(2, '/');
            if let (Some(org), Some(team)) = (parts.next(), parts.next()) {
                if !org.is_empty() && !team.is_empty() {
                    existing.push(SharePayload {
                        display: format!("{org}/{team}"),
                        body: json!({ "org": org, "team": team }),
                    });
                }
            }
        } else if let Some(login) = k.strip_prefix("user:") {
            let mut body = json!({ "github_login": login });
            if let Some(uid) = login_to_uid.get(login) {
                if let Some(m) = body.as_object_mut() {
                    m.insert("github_user_id".to_string(), Value::from(*uid));
                }
            }
            existing.push(SharePayload {
                display: login.to_string(),
                body,
            });
        } else if let Some(uid_str) = k.strip_prefix("uid:") {
            if let Ok(uid) = uid_str.parse::<i64>() {
                if !covered_uids.contains(&uid) {
                    existing.push(SharePayload {
                        display: format!("github_user_id:{uid}"),
                        body: json!({ "github_user_id": uid }),
                    });
                }
            }
        }
    }
    existing
}

pub fn merge_share_payloads(base: &[SharePayload], extra: &[SharePayload]) -> Vec<SharePayload> {
    let mut seen_keys = BTreeSet::new();
    let mut uid_index: BTreeMap<i64, usize> = BTreeMap::new();
    let mut merged: Vec<SharePayload> = Vec::new();
    for item in base.iter().chain(extra.iter()) {
        let key = share_payload_key(item);
        if key.is_empty() {
            continue;
        }
        let uid = item.body.get("github_user_id").and_then(Value::as_i64);
        if let Some(u) = uid {
            if let Some(&prev_idx) = uid_index.get(&u) {
                if merged[prev_idx].body.get("github_login").is_none()
                    && item.body.get("github_login").is_some()
                {
                    merged[prev_idx] = item.clone();
                    seen_keys.insert(key);
                }
                continue;
            }
        }
        if !seen_keys.insert(key) {
            continue;
        }
        if let Some(u) = uid {
            uid_index.insert(u, merged.len());
        }
        merged.push(item.clone());
    }
    merged
}

#[derive(Debug, Clone)]
pub struct ShareNote {
    display: String,
    invite_id: Option<String>,
    already_shared: bool,
}

impl ShareNote {
    pub fn display(&self) -> &str {
        &self.display
    }

    pub fn invite_id(&self) -> Option<&str> {
        self.invite_id.as_deref()
    }

    pub fn already_shared(&self) -> bool {
        self.already_shared
    }
}

pub fn apply_share_payloads_to_accounts(
    accounts: &[Value],
    share_payloads: &[SharePayload],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    pending_invites: &[Value],
    mut session_shared_keys: Option<&mut BTreeSet<String>>,
) -> Result<Vec<ShareNote>, CloudAccountsError> {
    let mut notes = Vec::new();
    for account in accounts {
        let acc_id = account
            .get("account_id")
            .and_then(Value::as_str)
            .unwrap_or("");
        let mut existing_keys =
            collect_existing_share_keys(account, pending_invites, session_shared_keys.as_deref());
        for item in share_payloads {
            let key = share_payload_key(item);
            let uid_key = item
                .body
                .get("github_user_id")
                .and_then(Value::as_i64)
                .map(|u| format!("uid:{u}"))
                .unwrap_or_default();
            if (!key.is_empty() && existing_keys.contains(&key))
                || (!uid_key.is_empty() && existing_keys.contains(&uid_key))
            {
                notes.push(ShareNote {
                    display: item.display.clone(),
                    invite_id: None,
                    already_shared: true,
                });
                continue;
            }
            let res = match cloud_accounts_request(
                "POST",
                &format!("/v1/accounts/{}/share", encode_path_segment(acc_id)),
                &CloudRequestOptions {
                    body: Some(&item.body),
                    cwd,
                    env,
                    timeout_ms: 20_000,
                    max_retries: None,
                    deadline_ms: None,
                },
            ) {
                Ok(v) => v,
                Err(err) if err.status() == 409 => {
                    notes.push(ShareNote {
                        display: item.display.clone(),
                        invite_id: None,
                        already_shared: true,
                    });
                    continue;
                }
                Err(err) => return Err(err),
            };

            if !key.is_empty() {
                existing_keys.insert(key.clone());
                if !acc_id.is_empty() {
                    if let Some(ref mut sk) = session_shared_keys {
                        sk.insert(format!("{acc_id}:{key}"));
                    }
                }
            }
            if !uid_key.is_empty() {
                existing_keys.insert(uid_key);
            }
            let has_user_target = item.body.get("github_login").is_some()
                || item.body.get("github_user_id").is_some();
            let invite_id = res
                .pointer("/invite/invite_id")
                .or_else(|| res.get("invite_id"))
                .and_then(Value::as_str)
                .map(String::from);
            let server_already_shared = res.get("already_shared").and_then(Value::as_bool)
                == Some(true)
                || (has_user_target
                    && res.get("already_shared").and_then(Value::as_bool) != Some(false)
                    && res.get("invite").is_none()
                    && invite_id.is_none());
            notes.push(ShareNote {
                display: item.display.clone(),
                invite_id: if server_already_shared {
                    None
                } else {
                    invite_id
                },
                already_shared: server_already_shared,
            });
        }
    }
    Ok(notes)
}

pub fn build_unshare_payloads(
    user_option: Option<&str>,
    with_option: Option<&str>,
) -> Result<Vec<SharePayload>, String> {
    let mut seen = BTreeSet::new();
    let mut payloads = Vec::new();
    if let Some(raw_user) = user_option.map(str::trim).filter(|s| !s.is_empty()) {
        if !valid_slug_re().is_match(raw_user) {
            return Err(format!("Invalid GitHub user \"{raw_user}\"."));
        }
        seen.insert(format!("user:{}", raw_user.to_ascii_lowercase()));
        payloads.push(SharePayload {
            display: raw_user.to_string(),
            body: json!({ "github_login": raw_user }),
        });
    }
    if let Some(raw_with) = with_option.filter(|s| !s.trim().is_empty()) {
        for target in parse_with_targets(raw_with)? {
            match target {
                ShareTarget::Org { org, .. } => {
                    let key = format!("org:{}", org.to_ascii_lowercase());
                    if seen.insert(key) {
                        payloads.push(SharePayload {
                            display: format!("@{org}"),
                            body: json!({ "org": org }),
                        });
                    }
                }
                ShareTarget::Team { org, team, .. } => {
                    let key = format!(
                        "team:{}/{}",
                        org.to_ascii_lowercase(),
                        team.to_ascii_lowercase()
                    );
                    if seen.insert(key) {
                        payloads.push(SharePayload {
                            display: format!("{org}/{team}"),
                            body: json!({ "org": org, "team": team }),
                        });
                    }
                }
                ShareTarget::User { login, .. } => {
                    let key = format!("user:{}", login.to_ascii_lowercase());
                    if seen.insert(key) {
                        payloads.push(SharePayload {
                            display: login.clone(),
                            body: json!({ "github_login": login }),
                        });
                    }
                }
            }
        }
    }
    Ok(payloads)
}

pub fn format_share_suffix(share_notes: &[ShareNote]) -> String {
    if share_notes.is_empty() {
        return String::new();
    }
    let formatted: Vec<String> = share_notes
        .iter()
        .map(|n| {
            if let Some(inv) = n.invite_id() {
                format!("{} (invite {inv})", n.display())
            } else if n.already_shared() {
                format!("{} (already shared)", n.display())
            } else {
                n.display().to_string()
            }
        })
        .collect();
    format!(" Shared with {}.", formatted.join(", "))
}

pub struct ResolvedAccount {
    account: Value,
    accounts: Vec<Value>,
    pending_invites: Vec<Value>,
}

impl ResolvedAccount {
    pub fn account(&self) -> &Value {
        &self.account
    }

    pub fn accounts(&self) -> &[Value] {
        &self.accounts
    }

    pub fn pending_invites(&self) -> &[Value] {
        &self.pending_invites
    }
}

pub fn resolve_account(
    label_or_id: Option<&str>,
    cwd: &Path,
    env: &BTreeMap<String, String>,
    provider: Option<&str>,
) -> Result<ResolvedAccount, CloudAccountsError> {
    let target = label_or_id.map(str::trim).unwrap_or("");
    if target.is_empty() {
        return Err(
            CloudAccountsError::new("Account label is required.", "missing_label")
                .with_exit_code(2),
        );
    }
    let (accounts, pending_invites) = fetch_accounts_list(cwd, env, false)?.into_parts();
    let candidates: Vec<&Value> = accounts
        .iter()
        .filter(|a| {
            a.get("revoked").and_then(Value::as_bool) != Some(true)
                && provider.is_none_or(|p| a.get("provider").and_then(Value::as_str) == Some(p))
        })
        .collect();

    let pick_tier = |matches: Vec<&Value>| -> Result<Option<Value>, CloudAccountsError> {
        if matches.len() == 1 {
            return Ok(Some(matches[0].clone()));
        }
        if matches.len() > 1 {
            let display_target = sanitize_inline_text(Some(target));
            let mut provs: Vec<&str> = Vec::new();
            for m in &matches {
                if let Some(p) = m.get("provider").and_then(Value::as_str) {
                    if !provs.contains(&p) {
                        provs.push(p);
                    }
                }
            }
            if provider.is_none() && provs.len() > 1 {
                let display_providers: Vec<_> = provs
                    .iter()
                    .map(|p| sanitize_inline_text(Some(p)))
                    .collect();
                let flags: Vec<_> = display_providers
                    .iter()
                    .map(|p| format!("--provider {p}"))
                    .collect();
                return Err(CloudAccountsError::new(
                    format!(
                        "Account label \"{display_target}\" exists for multiple providers ({}). Pass {}.",
                        display_providers.join(", "),
                        flags.join(" or ")
                    ),
                    "ambiguous_provider",
                )
                .with_exit_code(2));
            }
            let provider = provider
                .or_else(|| provs.first().copied())
                .unwrap_or("unknown");
            let display_provider = sanitize_inline_text(Some(provider));
            let seats: Vec<_> = matches
                .iter()
                .map(|account| {
                    let login = sanitize_inline_text(account["owner_login"].as_str());
                    let owner = if is_owned_account(account) {
                        "you"
                    } else if login.is_empty() {
                        "unknown owner"
                    } else {
                        &login
                    };
                    let id = account["account_id"].as_str().unwrap_or("unknown ID");
                    let id = sanitize_inline_text(Some(id));
                    format!("{owner} ({id})")
                })
                .collect();
            return Err(CloudAccountsError::new(
                format!(
                    "Account label \"{display_target}\" matches multiple seats for provider \"{display_provider}\": {}. Re-run with the intended account_id.",
                    seats.join(", ")
                ),
                "ambiguous_account",
            )
            .with_exit_code(2));
        }
        Ok(None)
    };

    if let Some(acc) = pick_tier(
        candidates
            .iter()
            .copied()
            .filter(|a| a.get("account_id").and_then(Value::as_str) == Some(target))
            .collect(),
    )? {
        return Ok(ResolvedAccount {
            account: acc,
            accounts,
            pending_invites,
        });
    }
    if let Some(acc) = pick_tier(
        candidates
            .iter()
            .copied()
            .filter(|a| a.get("label").and_then(Value::as_str) == Some(target))
            .collect(),
    )? {
        return Ok(ResolvedAccount {
            account: acc,
            accounts,
            pending_invites,
        });
    }
    let lower = target.to_ascii_lowercase();
    if let Some(acc) = pick_tier(
        candidates
            .iter()
            .copied()
            .filter(|a| {
                a.get("label")
                    .and_then(Value::as_str)
                    .is_some_and(|l| l.to_ascii_lowercase() == lower)
            })
            .collect(),
    )? {
        return Ok(ResolvedAccount {
            account: acc,
            accounts,
            pending_invites,
        });
    }
    let sanitized = sanitize_label(target, "");
    if !sanitized.is_empty() {
        if let Some(acc) = pick_tier(
            candidates
                .iter()
                .copied()
                .filter(|a| {
                    a.get("label").and_then(Value::as_str).is_some_and(|l| {
                        l.to_ascii_lowercase() == sanitized || sanitize_label(l, "") == sanitized
                    })
                })
                .collect(),
        )? {
            return Ok(ResolvedAccount {
                account: acc,
                accounts,
                pending_invites,
            });
        }
    }

    let prov_note = provider
        .map(|p| format!(" for provider \"{p}\""))
        .unwrap_or_default();
    Err(CloudAccountsError::new(
        format!("Account \"{target}\"{prov_note} was not found. Run pdd accounts list."),
        "not_found",
    ))
}

#[cfg(test)]
mod tests {
    use super::{is_non_owner_account, is_owned_account};
    use serde_json::json;

    #[test]
    fn ownership_classification_handles_direct_org_team_and_owner_seats() {
        assert!(!is_non_owner_account(
            &json!({ "is_owner": true, "shared": true })
        ));
        assert!(is_owned_account(
            &json!({ "is_owner": true, "shared": true })
        ));

        assert!(!is_non_owner_account(
            &json!({ "account_id": "acc_1", "label": "minimal" })
        ));
        assert!(is_owned_account(
            &json!({ "account_id": "acc_1", "label": "minimal" })
        ));

        for shared in [
            json!({ "is_owner": false }),
            json!({ "is_owner": false, "shared": true }),
            json!({ "shared": true }),
            json!({ "role": "member" }),
            json!({ "access_type": "org_share" }),
            json!({ "share_type": "team_share" }),
            json!({ "share_kind": "direct" }),
        ] {
            assert!(
                is_non_owner_account(&shared),
                "expected non-owner: {shared}"
            );
            assert!(!is_owned_account(&shared), "expected not owned: {shared}");
        }

        assert!(!is_non_owner_account(
            &json!({ "role": "owner", "access_type": "owned" })
        ));
        assert!(is_owned_account(
            &json!({ "role": "owner", "access_type": "owned" })
        ));
    }
}
