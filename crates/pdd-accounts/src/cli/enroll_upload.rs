// Prompt: prompts/cli/accounts-cli.prompt.md

//! Upload conflict, replacement, setup-approval, and transient-retry handling
//! for `pdd accounts add` and `pdd accounts import`.

use super::agy_auth::validate_agy_bundle;
use super::format::{extract_codex_email, next_disambiguated_label, sanitize_label};
use super::share::{
    extract_share_payloads_from_account, fetch_accounts_list, is_owned_account,
    merge_share_payloads, SharePayload,
};
use crate::cloud::client::{
    cloud_accounts_request, encode_path_segment, remember_agy_bundle_secrets, CloudRequestOptions,
};
use crate::cloud::state::record_account_sign_in;
use crate::cloud::upload_crypto::{
    encrypt_upload_bundle_with_public_key_pem, fetch_upload_public_key, UploadPublicKeyResolution,
};
use crate::core::types::{now_epoch_ms, CloudAccountsError};
use pdd_infra::redact::remember_secrets_from_json;
use regex::Regex;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, Write};
use std::path::Path;
use std::sync::OnceLock;

pub(super) fn ask_prompt_raw(question: &str) -> Option<String> {
    let mut stdout = io::stdout();
    let _ = write!(stdout, "{question}");
    let _ = stdout.flush();
    let mut line = String::new();
    match io::stdin().lock().read_line(&mut line) {
        Ok(0) | Err(_) => None,
        Ok(_) => Some(line.trim_end_matches(&['\r', '\n'][..]).to_string()),
    }
}

fn is_duplicate_label_conflict_error(err: &CloudAccountsError) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    if err.status() == 409 {
        return true;
    }
    let re = RE.get_or_init(|| {
        Regex::new(r"(?i)duplicate[_ ]label|label.*already exists|already exists.*label")
            .expect("re")
    });
    re.is_match(&format!("{} {}", err.code(), err.message()))
}

fn credentials_route_unavailable(err: &CloudAccountsError) -> bool {
    if err.status() == 405 {
        return true;
    }
    if err.status() != 404 {
        return false;
    }

    let Some(payload) = err.payload() else {
        return false;
    };

    let generic_text = |message: &str| {
        [
            "not found",
            "404 not found",
            "route not found",
            "endpoint not found",
        ]
        .iter()
        .any(|generic| message.trim().eq_ignore_ascii_case(generic))
    };
    let message = err
        .message()
        .split_once(" failed (404): ")
        .map_or(err.message(), |(_, message)| message);
    // The client uses HTTP 404 as the display message when the response has none.
    if !generic_text(message) && message != "HTTP 404" {
        return false;
    }

    // A 404 can authorize DELETE only when the entire payload matches a known route miss.
    match (err.code(), payload) {
        ("http_404", Value::String(detail)) => generic_text(detail),
        ("http_404", Value::Object(fields)) if fields.len() == 1 => fields
            .get("detail")
            .and_then(Value::as_str)
            .is_some_and(generic_text),
        ("not_found", payload) => {
            *payload
                == json!({
                    "detail": {"error": "not_found", "message": "Not Found"},
                    "error": {"code": "not_found", "message": "Not Found"},
                    "code": "not_found",
                    "message": "Not Found",
                })
        }
        (code @ ("route_not_found" | "endpoint_not_found"), Value::Object(fields)) => {
            fields.get("code").and_then(Value::as_str) == Some(code)
                && fields.iter().all(|(key, value)| match key.as_str() {
                    "code" => true,
                    "detail" | "message" => value.as_str().is_some_and(generic_text),
                    _ => false,
                })
        }
        _ => false,
    }
}

fn is_transient_upload_error(err: &CloudAccountsError) -> bool {
    err.code() == "timeout"
        || err.code() == "network_error"
        || err.status() == 429
        || err.status() >= 500
}

fn assert_valid_upload_bundle(provider: &str, bundle: &Value) -> Result<(), CloudAccountsError> {
    if provider == "codex" {
        let tokens = bundle
            .pointer("/auth_json/tokens")
            .and_then(Value::as_object);
        for key in ["access_token", "refresh_token", "id_token", "account_id"] {
            let valid = tokens
                .and_then(|t| t.get(key))
                .and_then(Value::as_str)
                .is_some_and(|s| !s.trim().is_empty());
            if !valid {
                return Err(CloudAccountsError::new(
                    format!("Invalid local Codex credential bundle: missing {key}."),
                    "invalid_local_login",
                ));
            }
        }
        return Ok(());
    }
    if provider == "agy" {
        return validate_agy_bundle(bundle);
    }
    if !bundle
        .get("oauth_token")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty())
    {
        return Err(CloudAccountsError::new(
            "Invalid local Claude OAuth token.",
            "invalid_local_login",
        ));
    }
    Ok(())
}

struct DeletedBackup {
    account_id: String,
    label: String,
    shares: Vec<String>,
}

fn format_deleted_recovery(
    backup: Option<&DeletedBackup>,
    provider: &str,
    source_hint: Option<&Path>,
) -> String {
    let Some(b) = backup else {
        return String::new();
    };
    let share_note = if b.shares.is_empty() {
        String::new()
    } else {
        format!(" (preserved shares: --with {})", b.shares.join(","))
    };
    let source_note = source_hint
        .map(|s| {
            format!(
                " Local credential file \"{}\" was left unscrubbed.",
                s.display()
            )
        })
        .unwrap_or_default();
    format!(
        " Previous {provider} account \"{}\" ({}) was removed before the replacement upload failed{share_note}.{source_note} Re-run enroll/import to restore \"{}\".",
        b.label, b.account_id, b.label
    )
}

fn with_deleted_recovery(
    err: CloudAccountsError,
    backup: Option<&DeletedBackup>,
    provider: &str,
    source_hint: Option<&Path>,
) -> CloudAccountsError {
    if backup.is_none() {
        return err;
    }
    let recovery = format_deleted_recovery(backup, provider, source_hint);
    CloudAccountsError::new(format!("{}{recovery}", err.message()), err.code())
        .with_status(err.status())
        .with_exit_code(err.exit_code())
        .with_payload(err.payload().cloned())
}

pub(super) enum UploadOutcome {
    Skipped {
        candidate_label: String,
        message: String,
        deleted_existing_id: Option<String>,
        inherited_shares: Vec<SharePayload>,
    },
    Created {
        created: Value,
        replaced_in_place: bool,
        deleted_existing_id: Option<String>,
        candidate_label: String,
        effective_share_payloads: Vec<SharePayload>,
        pending_invites: Vec<Value>,
    },
}

pub(super) struct UploadParams<'a> {
    pub(super) provider: &'a str,
    pub(super) initial_label: &'a str,
    pub(super) base_label: &'a str,
    pub(super) label_was_explicit: bool,
    pub(super) replace: bool,
    pub(super) plan: &'a str,
    pub(super) interpreter_enabled: Option<bool>,
    pub(super) bundle: &'a Value,
    pub(super) share_payloads: &'a [SharePayload],
    pub(super) source_hint: Option<&'a Path>,
    pub(super) known_accounts: Option<Vec<Value>>,
    pub(super) known_pending_invites: Vec<Value>,
    pub(super) used_labels: BTreeSet<String>,
    pub(super) interactive: bool,
    pub(super) cwd: &'a Path,
    pub(super) env: &'a BTreeMap<String, String>,
}

pub(super) fn upload_account_with_conflict_and_retry(
    mut p: UploadParams<'_>,
) -> Result<UploadOutcome, CloudAccountsError> {
    assert_valid_upload_bundle(p.provider, p.bundle)?;
    if p.provider == "agy" {
        remember_agy_bundle_secrets(p.bundle);
    } else {
        remember_secrets_from_json(p.bundle);
    }
    let mut candidate_label = p.initial_label.to_string();
    let mut inherited_shares: Vec<SharePayload> = Vec::new();
    let mut deleted_backup: Option<DeletedBackup> = None;

    let find_existing =
        |accounts: &Option<Vec<Value>>, provider: &str, label: &str| -> Option<Value> {
            let lower = label.to_ascii_lowercase();
            accounts
                .as_ref()?
                .iter()
                .find(|a| {
                    is_owned_account(a)
                        && a.get("provider").and_then(Value::as_str) == Some(provider)
                        && a.get("label")
                            .and_then(Value::as_str)
                            .is_some_and(|l| l.to_ascii_lowercase() == lower)
                })
                .cloned()
        };

    if p.replace && p.known_accounts.is_none() {
        let (accounts, invites) = fetch_accounts_list(p.cwd, p.env, false)?.into_parts();
        p.known_accounts = Some(accounts);
        p.known_pending_invites = invites;
    }

    let mut replacement = if p.replace {
        find_existing(&p.known_accounts, p.provider, &candidate_label)
    } else {
        None
    };

    let upload_key_resolution = fetch_upload_public_key(p.cwd, p.env)?;
    let mut setup_approval = false;
    let mut setup_offered = false;
    for _attempt in 0..12 {
        let mut body = match upload_key_resolution {
            UploadPublicKeyResolution::Encrypted(ref pub_info) => {
                let encrypted_bundle = encrypt_upload_bundle_with_public_key_pem(
                    p.bundle,
                    &pub_info.public_key_pem,
                    &pub_info.key_id,
                    &pub_info.key_fingerprint_sha256,
                    p.provider,
                    pub_info.owner_github_id,
                )?;
                json!({
                    "provider": p.provider,
                    "plan": p.plan,
                    "encrypted_bundle": encrypted_bundle,
                })
            }
            UploadPublicKeyResolution::PlaintextLoopback => json!({
                "provider": p.provider,
                "plan": p.plan,
                "bundle": p.bundle,
            }),
        };
        let replacement_id = replacement
            .as_ref()
            .map(|account| {
                account["account_id"]
                    .as_str()
                    .filter(|id| !id.is_empty())
                    .ok_or_else(|| {
                        CloudAccountsError::new("Cloud account has no ID.", "invalid_account")
                    })
            })
            .transpose()?;
        let path = if let Some(id) = replacement_id {
            format!("/v1/accounts/{}/credentials", encode_path_segment(id))
        } else {
            if p.provider != "agy"
                || p.label_was_explicit
                || p.bundle["id_token_email"].as_str() != Some(candidate_label.as_str())
            {
                body["label"] = json!(candidate_label);
            }
            "/v1/accounts".to_string()
        };
        if p.provider == "codex" {
            if replacement_id.is_none() {
                body["runtime_permission"] = json!("disabled");
                body["interpreter_enabled"] = json!(false);
            } else if let Some(enabled) = p.interpreter_enabled {
                if !enabled {
                    body["runtime_permission"] = json!("disabled");
                }
                body["interpreter_enabled"] = json!(enabled);
            }
        }
        let approve_setup = std::mem::take(&mut setup_approval);
        if approve_setup {
            body["approve_agy_setup"] = json!(true);
        }
        let req_res = cloud_accounts_request(
            "POST",
            &path,
            &CloudRequestOptions {
                body: Some(&body),
                cwd: p.cwd,
                env: p.env,
                timeout_ms: 20_000,
                max_retries: approve_setup.then_some(0),
                deadline_ms: None,
            },
        );
        match req_res {
            Ok(mut created) => {
                let effective_share_payloads = if let Some(id) = replacement_id {
                    let account = &created["account"];
                    if created["replaced"] != true || account["account_id"].as_str() != Some(id) {
                        super::invalidate_seat_runtime(p.provider, p.env);
                        return Err(CloudAccountsError::new(
                            "PDD Cloud returned an invalid credential replacement response.",
                            "invalid_account",
                        ));
                    }
                    if p.provider == "codex" && account.get("provider_email").is_none() {
                        let email = extract_codex_email(&p.bundle["auth_json"]);
                        if !email.is_empty() {
                            created["account"]["provider_email"] = json!(email);
                        }
                    }
                    record_account_sign_in(&created["account"], p.env, now_epoch_ms());
                    if p.provider == "codex" && created["account"]["interpreter_enabled"].is_null()
                    {
                        let previous = replacement
                            .as_ref()
                            .and_then(|seat| seat["interpreter_enabled"].as_bool());
                        if let Some(enabled) = p.interpreter_enabled.or(previous) {
                            created["account"]["interpreter_enabled"] = json!(enabled);
                        }
                    }
                    p.share_payloads.to_vec()
                } else {
                    merge_share_payloads(&inherited_shares, p.share_payloads)
                };
                super::invalidate_seat_runtime(p.provider, p.env);
                return Ok(UploadOutcome::Created {
                    created,
                    replaced_in_place: replacement_id.is_some(),
                    deleted_existing_id: deleted_backup.map(|backup| backup.account_id),
                    candidate_label,
                    effective_share_payloads,
                    pending_invites: p.known_pending_invites,
                });
            }
            Err(err) => {
                let recovery_error = |err| {
                    with_deleted_recovery(err, deleted_backup.as_ref(), p.provider, p.source_hint)
                };
                if p.provider == "agy" && err.code() == "agy_setup_required" {
                    if !p.interactive || setup_offered {
                        return Err(recovery_error(err));
                    }
                    setup_offered = true;
                    let answer = ask_prompt_raw(
                        "Let Google finish setting up Antigravity for this account? [y/N] ",
                    );
                    if answer.is_some_and(|line| {
                        matches!(line.trim().to_ascii_lowercase().as_str(), "y" | "yes")
                    }) {
                        setup_approval = true;
                        continue;
                    }
                    let message = if deleted_backup.is_some() {
                        format!(
                            "Skipped Antigravity account setup. {}",
                            recovery_error(err).message()
                        )
                    } else {
                        "Skipped Antigravity account setup.".to_string()
                    };
                    return Ok(UploadOutcome::Skipped {
                        candidate_label,
                        message,
                        deleted_existing_id: deleted_backup.map(|backup| backup.account_id),
                        inherited_shares,
                    });
                }
                if approve_setup && err.code() == "agy_setup_pending" {
                    return Err(recovery_error(err));
                }
                if p.interactive && is_transient_upload_error(&err) {
                    let prompt = format!(
                        "Upload failed ({}). [R]etry upload without signing in again, or [s]kip? [R/s] ",
                        err.message()
                    );
                    let ans = ask_prompt_raw(&prompt);
                    let norm = ans
                        .as_deref()
                        .map(|s| s.trim().to_ascii_lowercase())
                        .unwrap_or_else(|| "s".to_string());
                    if matches!(norm.as_str(), "s" | "skip" | "n" | "no") {
                        return Ok(UploadOutcome::Skipped {
                            message: format!(
                                "Skipped {} account \"{candidate_label}\" after upload failure.{}",
                                p.provider,
                                if deleted_backup.is_some() {
                                    format!(" {}", recovery_error(err).message())
                                } else {
                                    String::new()
                                }
                            ),
                            candidate_label,
                            deleted_existing_id: deleted_backup.map(|backup| backup.account_id),
                            inherited_shares,
                        });
                    }
                    continue;
                }

                if let Some(id) = replacement_id {
                    if !credentials_route_unavailable(&err) {
                        return Err(err);
                    }
                    let existing = replacement.as_ref().expect("replacement account");
                    inherited_shares =
                        extract_share_payloads_from_account(existing, &p.known_pending_invites);
                    cloud_accounts_request(
                        "DELETE",
                        &format!("/v1/accounts/{}", encode_path_segment(id)),
                        &CloudRequestOptions {
                            body: None,
                            cwd: p.cwd,
                            env: p.env,
                            timeout_ms: 20_000,
                            max_retries: None,
                            deadline_ms: None,
                        },
                    )?;
                    super::invalidate_seat_runtime(p.provider, p.env);
                    deleted_backup = Some(DeletedBackup {
                        account_id: id.to_string(),
                        label: existing["label"]
                            .as_str()
                            .unwrap_or(&candidate_label)
                            .to_string(),
                        shares: inherited_shares
                            .iter()
                            .map(|share| share.display().to_string())
                            .collect(),
                    });
                    if let Some(accounts) = p.known_accounts.as_mut() {
                        accounts.retain(|account| account["account_id"].as_str() != Some(id));
                    }
                    p.known_pending_invites
                        .retain(|invite| invite["account_id"].as_str() != Some(id));
                    replacement = None;
                    setup_approval = approve_setup;
                    continue;
                }
                if deleted_backup.is_some() {
                    return Err(recovery_error(err));
                }
                if is_duplicate_label_conflict_error(&err) {
                    if p.known_accounts.is_none() || (p.replace && deleted_backup.is_none()) {
                        if let Ok(fetched) = fetch_accounts_list(p.cwd, p.env, false) {
                            let (accs, invs) = fetched.into_parts();
                            p.known_accounts = Some(accs);
                            p.known_pending_invites = invs;
                        } else {
                            p.known_accounts = Some(Vec::new());
                        }
                    }
                    if let Some(ref accs) = p.known_accounts {
                        for item in accs {
                            if item.get("revoked").and_then(Value::as_bool) != Some(true)
                                && item.get("provider").and_then(Value::as_str) == Some(p.provider)
                            {
                                if let Some(lbl) = item.get("label").and_then(Value::as_str) {
                                    p.used_labels.insert(lbl.to_ascii_lowercase());
                                }
                            }
                        }
                    }
                    p.used_labels.insert(candidate_label.to_ascii_lowercase());
                    let existing_owned =
                        find_existing(&p.known_accounts, p.provider, &candidate_label);

                    if p.replace && deleted_backup.is_none() && existing_owned.is_some() {
                        replacement = existing_owned;
                        continue;
                    }

                    if !p.label_was_explicit {
                        let base = if p.base_label.is_empty() {
                            &candidate_label
                        } else {
                            p.base_label
                        };
                        candidate_label = next_disambiguated_label(base, &p.used_labels, 2);
                        continue;
                    }

                    if p.interactive {
                        let base = if p.base_label.is_empty() {
                            &candidate_label
                        } else {
                            p.base_label
                        };
                        let disambig = next_disambiguated_label(base, &p.used_labels, 2);
                        let prompt = format!(
                            "Account label \"{candidate_label}\" already exists for {}. [r]eplace existing, save as \"{disambig}\", or [s]kip? [r/2/s] ",
                            p.provider
                        );
                        let choice = ask_prompt_raw(&prompt);
                        let norm = choice
                            .as_deref()
                            .map(|s| s.trim().to_ascii_lowercase())
                            .unwrap_or_else(|| "s".to_string());
                        if matches!(norm.as_str(), "r" | "replace")
                            && deleted_backup.is_none()
                            && existing_owned.is_some()
                        {
                            replacement = existing_owned;
                            continue;
                        }
                        if matches!(norm.as_str(), "2" | "d" | "n" | "new" | "y" | "yes" | "") {
                            candidate_label = disambig;
                            continue;
                        }
                        if norm == "s" || norm == "skip" {
                            return Ok(UploadOutcome::Skipped {
                                message: format!(
                                    "Skipped enrolling {} account \"{candidate_label}\".",
                                    p.provider
                                ),
                                candidate_label,
                                deleted_existing_id: None,
                                inherited_shares: Vec::new(),
                            });
                        }
                        let custom = sanitize_label(&norm, "");
                        candidate_label = if !custom.is_empty()
                            && !p.used_labels.contains(&custom.to_ascii_lowercase())
                        {
                            custom
                        } else {
                            disambig
                        };
                        continue;
                    }

                    let hint = if err.message().contains("--replace") {
                        ""
                    } else {
                        " Pass --replace to replace the existing account."
                    };
                    let mut out_err = CloudAccountsError::new(
                        format!("{}{hint}", err.message()),
                        if err.code().is_empty() {
                            "duplicate_label"
                        } else {
                            err.code()
                        },
                    )
                    .with_status(if err.status() != 0 {
                        err.status()
                    } else {
                        409
                    });
                    if let Some(pl) = err.payload() {
                        out_err = out_err.with_payload(Some(pl.clone()));
                    }
                    return Err(out_err);
                }

                return Err(recovery_error(err));
            }
        }
    }

    Err(CloudAccountsError::new(
        format!(
            "Unable to enroll {} account \"{candidate_label}\" after multiple attempts.{}",
            p.provider,
            format_deleted_recovery(deleted_backup.as_ref(), p.provider, p.source_hint)
        ),
        "enroll_failed",
    ))
}

pub(super) struct LoopState {
    pub(super) has_explicit_prefix: bool,
    pub(super) prefix: String,
    pub(super) replace: bool,
    pub(super) counter: usize,
    pub(super) known_accounts: Vec<Value>,
    pub(super) known_pending_invites: Vec<Value>,
    pub(super) used_labels: BTreeSet<String>,
    pub(super) session_enrolled_labels: BTreeSet<String>,
    pub(super) by_subject_id: BTreeMap<String, String>,
    pub(super) seen_account_ids: BTreeSet<String>,
    pub(super) shared_keys: BTreeSet<String>,
    pub(super) skipped_shares: BTreeMap<(String, String), Vec<SharePayload>>,
}

impl LoopState {
    pub(super) fn remember_skipped_recreation(
        &mut self,
        provider: &str,
        label: &str,
        deleted_existing_id: Option<&str>,
        inherited_shares: Vec<SharePayload>,
    ) {
        self.forget_deleted_account(deleted_existing_id);
        if deleted_existing_id.is_some() && !inherited_shares.is_empty() {
            let saved = self
                .skipped_shares
                .entry((provider.to_owned(), label.to_ascii_lowercase()))
                .or_default();
            *saved = merge_share_payloads(saved, &inherited_shares);
        }
    }

    pub(super) fn recover_skipped_shares(
        &mut self,
        provider: &str,
        label: &str,
        shares: &mut Vec<SharePayload>,
    ) -> bool {
        let Some(saved) = self
            .skipped_shares
            .remove(&(provider.to_owned(), label.to_ascii_lowercase()))
        else {
            return false;
        };
        *shares = merge_share_payloads(&saved, shares);
        true
    }

    pub(super) fn forget_deleted_account(&mut self, deleted_existing_id: Option<&str>) {
        if let Some(id) = deleted_existing_id {
            self.known_accounts
                .retain(|seat| seat["account_id"].as_str() != Some(id));
            self.known_pending_invites
                .retain(|invite| invite["account_id"].as_str() != Some(id));
            self.seen_account_ids.remove(id);
            let share_prefix = format!("{id}:");
            self.shared_keys
                .retain(|key| !key.starts_with(&share_prefix));
        }
    }

    pub(super) fn remember_uploaded_account(
        &mut self,
        account: &Value,
        deleted_existing_id: Option<&str>,
    ) {
        self.forget_deleted_account(deleted_existing_id);
        let Some(id) = account["account_id"].as_str().filter(|id| !id.is_empty()) else {
            return;
        };
        if let Some(known) = self
            .known_accounts
            .iter_mut()
            .find(|seat| seat["account_id"].as_str() == Some(id))
        {
            *known = account.clone();
        } else {
            self.known_accounts.push(account.clone());
        }
        self.seen_account_ids.insert(id.to_owned());
    }

    pub(super) fn refresh_after_legacy_recreation(
        &mut self,
        account_id: &str,
        confirmed_shares: &[SharePayload],
        cwd: &Path,
        env: &BTreeMap<String, String>,
    ) {
        if let Ok(listed) = fetch_accounts_list(cwd, env, false) {
            (self.known_accounts, self.known_pending_invites) = listed.into_parts();
        } else if !confirmed_shares.is_empty() {
            if let Some(row) = self
                .known_accounts
                .iter_mut()
                .find(|row| row["account_id"].as_str() == Some(account_id))
            {
                if !row["shares"].is_array() {
                    row["shares"] = json!([]);
                }
                if let Some(shares) = row["shares"].as_array_mut() {
                    shares.extend(confirmed_shares.iter().map(|share| share.body().clone()));
                }
            }
        }
    }

    pub(super) fn peek_next_numbered_label(&mut self) -> String {
        while !self.replace
            && self
                .used_labels
                .contains(&format!("{}-{}", self.prefix, self.counter).to_ascii_lowercase())
        {
            self.counter += 1;
        }
        format!("{}-{}", self.prefix, self.counter)
    }

    pub(super) fn commit_candidate_label(
        &mut self,
        candidate: &str,
        actual: &str,
        advance_counter: bool,
    ) {
        self.used_labels.insert(candidate.to_ascii_lowercase());
        self.session_enrolled_labels
            .insert(candidate.to_ascii_lowercase());
        if !actual.is_empty() {
            self.used_labels.insert(actual.to_ascii_lowercase());
            self.session_enrolled_labels
                .insert(actual.to_ascii_lowercase());
        }
        if advance_counter {
            self.counter += 1;
        }
    }

    pub(super) fn commit_iteration_label(
        &mut self,
        candidate: &str,
        actual: &str,
        advance_counter: bool,
        duplicate: bool,
        replaced_in_place: bool,
    ) {
        let first_replacement = replaced_in_place
            && !self
                .session_enrolled_labels
                .contains(&candidate.to_ascii_lowercase())
            && !self
                .session_enrolled_labels
                .contains(&actual.to_ascii_lowercase());
        if !duplicate || first_replacement {
            self.commit_candidate_label(candidate, actual, advance_counter);
        }
    }
}
