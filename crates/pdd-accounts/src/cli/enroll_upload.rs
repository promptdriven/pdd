// Prompt: prompts/cli/accounts-cli.prompt.md

//! Upload conflict, replacement, setup-approval, and transient-retry handling
//! for `pdd accounts add` and `pdd accounts import`.

use super::agy_auth::validate_agy_bundle;
use super::format::{next_disambiguated_label, sanitize_label};
use super::share::{
    extract_share_payloads_from_account, fetch_accounts_list, is_owned_account,
    merge_share_payloads, SharePayload,
};
use crate::cloud::client::{cloud_accounts_request, encode_path_segment, CloudRequestOptions};
use crate::cloud::upload_crypto::{
    encrypt_upload_bundle_with_public_key_pem, fetch_upload_public_key,
};
use crate::core::types::CloudAccountsError;
use crate::wrappers::agy::invalidate_shared_agy_lease_if_agy;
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

pub(super) enum UploadOutcome {
    Skipped {
        candidate_label: String,
        message: String,
    },
    Created {
        created: Value,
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
    let mut candidate_label = p.initial_label.to_string();
    let mut inherited_shares: Vec<SharePayload> = Vec::new();
    let mut deleted_existing_id: Option<String> = None;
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

    if p.replace {
        if let Some(prior) = find_existing(&p.known_accounts, p.provider, &candidate_label) {
            inherited_shares =
                extract_share_payloads_from_account(&prior, &p.known_pending_invites);
        }
    }

    let upload_pub_key = fetch_upload_public_key(p.cwd, p.env);
    let mut setup_approval = false;
    let mut setup_offered = false;
    for _attempt in 0..12 {
        let mut body = if let Some(ref pub_info) = upload_pub_key {
            let encrypted_bundle = encrypt_upload_bundle_with_public_key_pem(
                p.bundle,
                &pub_info.public_key_pem,
                &pub_info.key_id,
                Some(&pub_info.key_fingerprint_sha256),
                p.provider,
                pub_info.owner_github_id,
            )
            .map_err(|msg| CloudAccountsError::new(msg, "upload_encryption_failed"))?;
            json!({
                "label": candidate_label,
                "provider": p.provider,
                "plan": p.plan,
                "encrypted_bundle": encrypted_bundle,
            })
        } else {
            json!({
                "label": candidate_label,
                "provider": p.provider,
                "plan": p.plan,
                "bundle": p.bundle,
            })
        };
        if let Some(enabled) = p.interpreter_enabled {
            body["interpreter_enabled"] = json!(enabled);
        }
        if p.provider == "agy"
            && !p.label_was_explicit
            && p.bundle["id_token_email"].as_str() == Some(candidate_label.as_str())
        {
            body.as_object_mut()
                .expect("enrollment request object")
                .remove("label");
        }
        let approve_setup = std::mem::take(&mut setup_approval);
        if approve_setup {
            body["approve_agy_setup"] = json!(true);
        }
        let req_res = cloud_accounts_request(
            "POST",
            "/v1/accounts",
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
            Ok(created) => {
                if p.replace
                    && created.get("already_enrolled").and_then(Value::as_bool) != Some(true)
                {
                    if p.known_accounts.is_none() {
                        if let Ok(fetched) = fetch_accounts_list(p.cwd, p.env, false) {
                            let (accs, invs) = fetched.into_parts();
                            p.known_accounts = Some(accs);
                            p.known_pending_invites = invs;
                        } else {
                            p.known_accounts = Some(Vec::new());
                        }
                    }
                    if let Some(prior) =
                        find_existing(&p.known_accounts, p.provider, &candidate_label)
                    {
                        let prior_id = prior
                            .get("account_id")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        let created_id = created
                            .pointer("/account/account_id")
                            .or_else(|| created.get("account_id"))
                            .and_then(Value::as_str);
                        if !prior_id.is_empty()
                            && deleted_existing_id.as_deref() != Some(prior_id)
                            && created_id != Some(prior_id)
                        {
                            inherited_shares = merge_share_payloads(
                                &inherited_shares,
                                &extract_share_payloads_from_account(
                                    &prior,
                                    &p.known_pending_invites,
                                ),
                            );
                            let _ = cloud_accounts_request(
                                "DELETE",
                                &format!("/v1/accounts/{}", encode_path_segment(prior_id)),
                                &CloudRequestOptions {
                                    body: None,
                                    cwd: p.cwd,
                                    env: p.env,
                                    timeout_ms: 20_000,
                                    max_retries: None,
                                    deadline_ms: None,
                                },
                            );
                            if let Some(ref mut accs) = p.known_accounts {
                                accs.retain(|a| {
                                    a.get("account_id").and_then(Value::as_str) != Some(prior_id)
                                });
                            }
                        }
                    }
                }
                invalidate_shared_agy_lease_if_agy(p.provider, p.env);
                return Ok(UploadOutcome::Created {
                    created,
                    candidate_label,
                    effective_share_payloads: merge_share_payloads(
                        &inherited_shares,
                        p.share_payloads,
                    ),
                    pending_invites: p.known_pending_invites,
                });
            }
            Err(err) => {
                if p.provider == "agy" && err.code() == "agy_setup_required" {
                    if !p.interactive || setup_offered {
                        return Err(err);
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
                    return Ok(UploadOutcome::Skipped {
                        candidate_label,
                        message: "Skipped Antigravity account setup.".to_string(),
                    });
                }
                if approve_setup && err.code() == "agy_setup_pending" {
                    return Err(err);
                }
                if is_duplicate_label_conflict_error(&err) {
                    if p.known_accounts.is_none() {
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

                    let delete_existing = |existing: &Value,
                                           inherited: &mut Vec<SharePayload>,
                                           del_id: &mut Option<String>,
                                           backup: &mut Option<DeletedBackup>,
                                           accs: &mut Option<Vec<Value>>|
                     -> Result<(), CloudAccountsError> {
                        let aid = existing
                            .get("account_id")
                            .and_then(Value::as_str)
                            .unwrap_or("");
                        *inherited = merge_share_payloads(
                            inherited,
                            &extract_share_payloads_from_account(
                                existing,
                                &p.known_pending_invites,
                            ),
                        );
                        cloud_accounts_request(
                            "DELETE",
                            &format!("/v1/accounts/{}", encode_path_segment(aid)),
                            &CloudRequestOptions {
                                body: None,
                                cwd: p.cwd,
                                env: p.env,
                                timeout_ms: 20_000,
                                max_retries: None,
                                deadline_ms: None,
                            },
                        )?;
                        invalidate_shared_agy_lease_if_agy(p.provider, p.env);
                        *del_id = Some(aid.to_string());
                        *backup = Some(DeletedBackup {
                            account_id: aid.to_string(),
                            label: existing
                                .get("label")
                                .and_then(Value::as_str)
                                .unwrap_or(&candidate_label)
                                .to_string(),
                            shares: inherited.iter().map(|s| s.display().to_string()).collect(),
                        });
                        if let Some(ref mut list) = accs {
                            list.retain(|a| {
                                a.get("account_id").and_then(Value::as_str) != Some(aid)
                            });
                        }
                        Ok(())
                    };

                    if p.replace {
                        if let Some(ref ex) = existing_owned {
                            let aid = ex.get("account_id").and_then(Value::as_str);
                            if aid != deleted_existing_id.as_deref() {
                                delete_existing(
                                    ex,
                                    &mut inherited_shares,
                                    &mut deleted_existing_id,
                                    &mut deleted_backup,
                                    &mut p.known_accounts,
                                )?;
                                continue;
                            }
                        }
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
                        if norm == "r" || norm == "replace" {
                            if let Some(ref ex) = existing_owned {
                                if ex.get("account_id").and_then(Value::as_str)
                                    != deleted_existing_id.as_deref()
                                {
                                    delete_existing(
                                        ex,
                                        &mut inherited_shares,
                                        &mut deleted_existing_id,
                                        &mut deleted_backup,
                                        &mut p.known_accounts,
                                    )?;
                                    continue;
                                }
                            }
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
                                format_deleted_recovery(
                                    deleted_backup.as_ref(),
                                    p.provider,
                                    p.source_hint
                                )
                            ),
                            candidate_label,
                        });
                    }
                    continue;
                }

                if deleted_backup.is_some() {
                    let mut out_err = CloudAccountsError::new(
                        format!(
                            "{}{}",
                            err.message(),
                            format_deleted_recovery(
                                deleted_backup.as_ref(),
                                p.provider,
                                p.source_hint
                            )
                        ),
                        err.code(),
                    )
                    .with_status(err.status())
                    .with_exit_code(err.exit_code());
                    if let Some(pl) = err.payload() {
                        out_err = out_err.with_payload(Some(pl.clone()));
                    }
                    return Err(out_err);
                }
                return Err(err);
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
