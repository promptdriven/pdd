// Prompt: prompts/cli/login-pool.prompt.md

//! Isolated per-step Codex/Claude overlays and `prepare_cloud_step_execution`
//! matching `src/accounts/step-overlay.mjs`.

use super::claude_gateway::{
    build_claude_step_env, create_claude_step_settings_overlay, OverlayCleanupGuard,
};
use super::codex_gateway::{
    build_codex_gateway_feature_patch, build_codex_gateway_provider_block, build_gateway_auth_json,
    is_embedded_lease_gateway_grant, resolve_codex_gateway_endpoints,
    resolve_effective_sqlite_home, sync_managed_codex_home_links, REQUIRED_CODEX_SUBSHELL_EXCLUDES,
};
use super::codex_mirror::{remap_codex_home_config_object, resolve_user_codex_config_target};
use crate::cloud::state::{local_codex_home, pdd_managed_codex_home, strip_codex_auth_bundle};
use crate::core::toml_codec::{
    read_codex_toml_object, serialize_toml_config, strip_gateway_from_toml_object,
    CODEX_GATEWAY_PROVIDER_ID,
};
use crate::core::types::{login_environment, CloudAccountsError, LoginSpec};
use pdd_infra::fs_safe::{
    create_private_dir_atomic, resolve_absolute, resolve_pdd_state_base, write_atomic_private,
};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use uuid::Uuid;

fn build_overlay_shell_env_policy(base_config: &Map<String, Value>) -> Map<String, Value> {
    let mut prev_policy = base_config
        .get("shell_environment_policy")
        .and_then(Value::as_object)
        .cloned()
        .unwrap_or_default();
    let had_existing_filters = prev_policy.get("filters").is_some_and(Value::is_object);
    let mut prev_filters = prev_policy
        .get("filters")
        .and_then(Value::as_object)
        .cloned()
        .unwrap_or_default();

    let has_ci =
        |map: &Map<String, Value>, key: &str| map.keys().any(|k| k.eq_ignore_ascii_case(key));

    if let Some(Value::Array(arr)) = prev_policy.remove("exclude") {
        for item in &arr {
            if let Some(s) = item.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                if !has_ci(&prev_filters, s) {
                    prev_filters.insert(s.to_string(), Value::String("exclude".to_string()));
                }
            }
        }
    }
    if let Some(Value::Array(arr)) = prev_policy.remove("include_only") {
        if !had_existing_filters && !prev_policy.contains_key("inherit") {
            prev_policy.insert("inherit".to_string(), Value::String("none".to_string()));
        }
        for item in &arr {
            if let Some(s) = item.as_str().map(str::trim).filter(|s| !s.is_empty()) {
                if !has_ci(&prev_filters, s) {
                    prev_filters.insert(s.to_string(), Value::String("include".to_string()));
                }
            }
        }
    }

    let req_lower: BTreeSet<String> = REQUIRED_CODEX_SUBSHELL_EXCLUDES
        .iter()
        .map(|k| k.to_ascii_lowercase())
        .collect();
    prev_filters.retain(|k, _| !req_lower.contains(&k.to_ascii_lowercase()));

    if let Some(Value::Object(mut set_map)) = prev_policy.remove("set") {
        set_map.retain(|k, _| !req_lower.contains(&k.to_ascii_lowercase()));
        if !set_map.is_empty() {
            prev_policy.insert("set".to_string(), Value::Object(set_map));
        }
    }

    for key in REQUIRED_CODEX_SUBSHELL_EXCLUDES {
        prev_filters.insert((*key).to_string(), Value::String("exclude".to_string()));
    }
    prev_policy.insert("filters".to_string(), Value::Object(prev_filters));
    prev_policy
}

pub struct CodexStepOverlay {
    overlay_dir: PathBuf,
    auth_path: Option<PathBuf>,
    config_path: Option<PathBuf>,
    gateway_token: Option<String>,
    gateway_url: Option<String>,
    backend_api_url: Option<String>,
    guard: OverlayCleanupGuard,
}

impl CodexStepOverlay {
    pub fn overlay_dir(&self) -> &Path {
        &self.overlay_dir
    }

    pub fn auth_path(&self) -> Option<&Path> {
        self.auth_path.as_deref()
    }

    pub fn config_path(&self) -> Option<&Path> {
        self.config_path.as_deref()
    }

    pub fn gateway_token(&self) -> Option<&str> {
        self.gateway_token.as_deref()
    }

    pub fn gateway_url(&self) -> Option<&str> {
        self.gateway_url.as_deref()
    }

    pub fn backend_api_url(&self) -> Option<&str> {
        self.backend_api_url.as_deref()
    }

    pub fn cleanup(&mut self) {
        self.guard.cleanup();
    }
}

pub fn create_codex_step_overlay(
    auth_or_lease: &Value,
    env: &BTreeMap<String, String>,
    tmp_root: Option<&Path>,
    detached: bool,
    now_ms: Option<i64>,
) -> Result<CodexStepOverlay, CloudAccountsError> {
    let source_codex_home = local_codex_home(env);
    let managed_home = pdd_managed_codex_home(env);
    let is_gateway =
        auth_or_lease.get("delivery_mode").and_then(Value::as_str) == Some("gateway_grant");
    let endpoints = if is_gateway {
        Some(resolve_codex_gateway_endpoints(auth_or_lease, None, true)?)
    } else {
        None
    };

    let root_dir = tmp_root
        .map(Path::to_path_buf)
        .or_else(|| {
            env.get("PDD_CODEX_RUNTIME_ROOT")
                .map(|s| s.trim())
                .filter(|s| !s.is_empty())
                .map(PathBuf::from)
        })
        .unwrap_or_else(|| resolve_pdd_state_base(env).join("codex-runtime"));

    if !root_dir.exists() {
        create_private_dir_atomic(&root_dir, true).map_err(|e| {
            CloudAccountsError::new(format!("mkdir {}: {e}", root_dir.display()), "io_error")
        })?;
    }

    let unique = &Uuid::new_v4().simple().to_string()[..12];
    let overlay_dir = root_dir.join(format!("pdd-cx-{unique}"));
    create_private_dir_atomic(&overlay_dir, false).map_err(|e| {
        CloudAccountsError::new(format!("mkdir {}: {e}", overlay_dir.display()), "io_error")
    })?;

    let mut guard = OverlayCleanupGuard::new(overlay_dir.clone(), detached);
    let resolved_source = resolve_absolute(&source_codex_home);

    let result = (|| -> Result<CodexStepOverlay, CloudAccountsError> {
        sync_managed_codex_home_links(
            &source_codex_home,
            &overlay_dir,
            std::slice::from_ref(&managed_home),
            &BTreeSet::new(),
        );
        let src_config_path = resolved_source.join("config.toml");
        let resolved_src_cfg = resolve_user_codex_config_target(
            &src_config_path,
            &[overlay_dir.clone(), managed_home.clone()],
            false,
        )?;

        if let Some(ep) = endpoints {
            let raw_base = match resolved_src_cfg.read_path() {
                Some(p) => read_codex_toml_object(p, false)?.into_data(),
                None => Map::new(),
            };
            let stripped_base = strip_gateway_from_toml_object(&raw_base, None).into_next_data();
            let base_config = remap_codex_home_config_object(
                &stripped_base,
                Some(&resolved_source),
                Some(&overlay_dir),
                env,
            );
            let prev_policy = build_overlay_shell_env_policy(&base_config);
            let mut prev_providers = base_config
                .get("model_providers")
                .and_then(Value::as_object)
                .cloned()
                .unwrap_or_default();
            prev_providers.remove(CODEX_GATEWAY_PROVIDER_ID);

            let config_path = overlay_dir.join("config.toml");
            let effective_sqlite = resolve_effective_sqlite_home(
                Some(&resolved_source),
                None,
                Some(&base_config),
                env,
            );
            let features = build_codex_gateway_feature_patch(
                base_config.get("features").and_then(Value::as_object),
                ep.native_backend_api(),
                true,
            );
            let codex_api_url = ep.codex_api_url().unwrap_or("");
            let backend_api_url = ep.backend_api_url().unwrap_or("");
            let provider_block = build_codex_gateway_provider_block(
                codex_api_url,
                ep.native_backend_api(),
                ep.embedded_lease_grant(),
                Some(ep.grant_token()),
                "env",
            );
            prev_providers.insert(
                CODEX_GATEWAY_PROVIDER_ID.to_string(),
                Value::Object(provider_block),
            );

            let mut overlay_cfg = base_config;
            if let Some(sq) = effective_sqlite {
                overlay_cfg.insert("sqlite_home".to_string(), Value::String(sq));
            }
            overlay_cfg.insert("features".to_string(), Value::Object(features));
            overlay_cfg.insert(
                "shell_environment_policy".to_string(),
                Value::Object(prev_policy),
            );
            overlay_cfg.insert("model_providers".to_string(), Value::Object(prev_providers));

            if ep.embedded_lease_grant() {
                overlay_cfg.insert(
                    "cli_auth_credentials_store".to_string(),
                    Value::String("file".to_string()),
                );
                overlay_cfg.insert(
                    "openai_base_url".to_string(),
                    Value::String(codex_api_url.to_string()),
                );
                overlay_cfg.insert(
                    "chatgpt_base_url".to_string(),
                    Value::String(backend_api_url.to_string()),
                );
                overlay_cfg.remove("model_provider");
                let cfg_text = serialize_toml_config(&overlay_cfg, &config_path.to_string_lossy())?;
                let plan_type = auth_or_lease
                    .get("plan_type")
                    .or_else(|| auth_or_lease.get("plan"))
                    .and_then(Value::as_str);
                let auth_val = build_gateway_auth_json(ep.grant_token(), plan_type, now_ms);
                let auth_text = format!(
                    "{}\n",
                    serde_json::to_string_pretty(&auth_val).unwrap_or_else(|_| "{}".to_string())
                );
                let auth_path = overlay_dir.join("auth.json");
                write_atomic_private(&config_path, cfg_text.as_bytes(), 0o700, 0o600)
                    .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
                write_atomic_private(&auth_path, auth_text.as_bytes(), 0o700, 0o600)
                    .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
                return Ok(CodexStepOverlay {
                    overlay_dir: overlay_dir.clone(),
                    auth_path: Some(auth_path),
                    config_path: Some(config_path),
                    gateway_token: Some(ep.grant_token().to_string()),
                    gateway_url: ep.gateway_url().map(String::from),
                    backend_api_url: ep.backend_api_url().map(String::from),
                    guard: OverlayCleanupGuard::new(overlay_dir.clone(), true),
                });
            }

            overlay_cfg.insert(
                "model_provider".to_string(),
                Value::String(CODEX_GATEWAY_PROVIDER_ID.to_string()),
            );
            let cfg_text = serialize_toml_config(&overlay_cfg, &config_path.to_string_lossy())?;
            write_atomic_private(&config_path, cfg_text.as_bytes(), 0o700, 0o600)
                .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
            return Ok(CodexStepOverlay {
                overlay_dir: overlay_dir.clone(),
                auth_path: None,
                config_path: Some(config_path),
                gateway_token: Some(ep.grant_token().to_string()),
                gateway_url: ep.gateway_url().map(String::from),
                backend_api_url: ep.backend_api_url().map(String::from),
                guard: OverlayCleanupGuard::new(overlay_dir.clone(), true),
            });
        }

        if resolved_src_cfg.exists() {
            let _ = symlink(&src_config_path, &overlay_dir.join("config.toml"));
        }
        let auth_path = overlay_dir.join("auth.json");
        let stripped = strip_codex_auth_bundle(auth_or_lease);
        let auth_text = format!(
            "{}\n",
            serde_json::to_string_pretty(&stripped).unwrap_or_else(|_| "{}".to_string())
        );
        write_atomic_private(&auth_path, auth_text.as_bytes(), 0o700, 0o600)
            .map_err(|e| CloudAccountsError::new(e, "io_error"))?;
        Ok(CodexStepOverlay {
            overlay_dir: overlay_dir.clone(),
            auth_path: Some(auth_path),
            config_path: None,
            gateway_token: None,
            gateway_url: None,
            backend_api_url: None,
            guard: OverlayCleanupGuard::new(overlay_dir.clone(), true),
        })
    })();

    match result {
        Ok(mut ov) => {
            ov.guard = guard;
            Ok(ov)
        }
        Err(err) => {
            guard.cleanup();
            Err(err)
        }
    }
}

pub struct PreparedCloudStep {
    env: BTreeMap<String, String>,
    extra_args: Vec<String>,
    settings_path: Option<PathBuf>,
    overlay_dir: Option<PathBuf>,
    guard: Option<OverlayCleanupGuard>,
}

impl PreparedCloudStep {
    pub fn env(&self) -> &BTreeMap<String, String> {
        &self.env
    }

    pub fn extra_args(&self) -> &[String] {
        &self.extra_args
    }

    pub fn settings_path(&self) -> Option<&Path> {
        self.settings_path.as_deref()
    }

    pub fn overlay_dir(&self) -> Option<&Path> {
        self.overlay_dir.as_deref()
    }

    pub fn cleanup(&mut self) {
        if let Some(ref mut g) = self.guard {
            g.cleanup();
        }
    }
}

pub fn prepare_cloud_step_execution(
    lease_reply: &Value,
    base_env: &BTreeMap<String, String>,
    tmp_root: Option<&Path>,
    detached: bool,
    user_settings: Option<&Map<String, Value>>,
    now_ms: Option<i64>,
) -> Result<PreparedCloudStep, CloudAccountsError> {
    let provider = lease_reply
        .pointer("/account/provider")
        .and_then(Value::as_str)
        .unwrap_or("codex");
    let lease = lease_reply.get("lease").unwrap_or(&Value::Null);
    let clean_base = login_environment(base_env, Some(&LoginSpec::minimal(provider)));

    if provider == "codex" {
        let scrub = |env: &mut BTreeMap<String, String>| {
            for k in [
                "OPENAI_API_KEY",
                "CODEX_API_KEY",
                "CODEX_ACCESS_TOKEN",
                "CODEX_CONNECTORS_TOKEN",
                "OPENAI_BASE_URL",
                "PDD_CODEX_GATEWAY_GRANT",
            ] {
                env.remove(k);
            }
        };
        if lease.get("delivery_mode").and_then(Value::as_str) == Some("gateway_grant") {
            let mut lease_obj = lease.as_object().cloned().unwrap_or_default();
            if !lease_obj.contains_key("plan_type") {
                if let Some(pt) = lease_reply
                    .pointer("/account/plan_type")
                    .or_else(|| lease_reply.pointer("/account/plan"))
                    .cloned()
                {
                    lease_obj.insert("plan_type".to_string(), pt);
                }
            }
            let overlay = create_codex_step_overlay(
                &Value::Object(lease_obj),
                base_env,
                tmp_root,
                detached,
                now_ms,
            )?;
            let mut env = clean_base;
            scrub(&mut env);
            env.insert(
                "CODEX_HOME".to_string(),
                overlay.overlay_dir().to_string_lossy().into_owned(),
            );
            env.insert("PDD_CLOUD_STEP_ISOLATED".to_string(), "1".to_string());
            if let Some(gt) = overlay.gateway_token() {
                if !is_embedded_lease_gateway_grant(gt) {
                    env.insert("PDD_CODEX_GATEWAY_GRANT".to_string(), gt.to_string());
                }
            }
            return Ok(PreparedCloudStep {
                env,
                extra_args: Vec::new(),
                settings_path: None,
                overlay_dir: Some(overlay.overlay_dir),
                guard: Some(overlay.guard),
            });
        }
        let Some(auth_json) = lease.get("codex_auth_json").filter(|v| v.is_object()) else {
            return Err(CloudAccountsError::new(
                "Cloud lease returned no Codex auth bundle.",
                "invalid_lease",
            ));
        };
        let overlay = create_codex_step_overlay(auth_json, base_env, tmp_root, detached, now_ms)?;
        let mut env = clean_base;
        scrub(&mut env);
        env.insert(
            "CODEX_HOME".to_string(),
            overlay.overlay_dir().to_string_lossy().into_owned(),
        );
        env.insert("PDD_CLOUD_STEP_ISOLATED".to_string(), "1".to_string());
        return Ok(PreparedCloudStep {
            env,
            extra_args: Vec::new(),
            settings_path: None,
            overlay_dir: Some(overlay.overlay_dir),
            guard: Some(overlay.guard),
        });
    }

    if provider == "claude" {
        let mut env = build_claude_step_env(&clean_base, lease)?;
        env.insert("PDD_CLOUD_STEP_ISOLATED".to_string(), "1".to_string());
        let has_token = lease
            .get("claude_oauth_token")
            .or_else(|| lease.get("gateway_bearer_token"))
            .and_then(Value::as_str)
            .is_some_and(|s| !s.trim().is_empty());
        if has_token {
            let overlay = create_claude_step_settings_overlay(
                lease,
                base_env,
                tmp_root,
                user_settings,
                detached,
            )?;
            let (od, sp, guard) = overlay.into_parts();
            return Ok(PreparedCloudStep {
                env,
                extra_args: vec!["--settings".to_string(), sp.to_string_lossy().into_owned()],
                settings_path: Some(sp),
                overlay_dir: Some(od),
                guard: Some(guard),
            });
        }
        return Ok(PreparedCloudStep {
            env,
            extra_args: Vec::new(),
            settings_path: None,
            overlay_dir: None,
            guard: None,
        });
    }

    Ok(PreparedCloudStep {
        env: clean_base,
        extra_args: Vec::new(),
        settings_path: None,
        overlay_dir: None,
        guard: None,
    })
}

fn symlink(src: &Path, dst: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(src, dst)
    }
    #[cfg(windows)]
    {
        if src.is_dir() {
            std::os::windows::fs::symlink_dir(src, dst)
        } else {
            std::os::windows::fs::symlink_file(src, dst)
        }
    }
}
