// Prompt: prompts/pdd-core/prove.prompt.md

pub mod formal;
pub mod polyglot;
pub mod verify_config;

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::core::glob::compile_glob_matcher;
use crate::core::prove::verify_config::LoadedVerifyConfigPort;
use crate::core::prove::verify_config::{match_capabilities, match_verify_paths, VerifyConfig};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MergeBaseInfo {
    #[serde(rename = "baseRef")]
    pub base_ref: String,
    #[serde(rename = "baseSha")]
    pub base_sha: String,
    #[serde(rename = "headSha")]
    pub head_sha: String,
    #[serde(rename = "touchedFiles")]
    pub touched_files: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CmdExecOutput {
    pub status: i32,
    pub stdout: String,
    pub stderr: String,
    #[serde(default)]
    pub timed_out: bool,
    #[serde(default)]
    pub signal: Option<i32>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProvePhaseResult {
    pub id: String,
    pub command: String,
    pub status: i32,
    pub ok: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveFormalSummary {
    pub applicable: bool,
    pub state: String,
    pub tier: String,
    pub ok: bool,
    pub summary: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProveReceipt {
    pub schema_version: String,
    pub mode: String,
    pub outcome: String,
    pub exit_code: i32,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(rename = "baseRef", skip_serializing_if = "Option::is_none")]
    pub base_ref: Option<String>,
    #[serde(rename = "baseSha", skip_serializing_if = "Option::is_none")]
    pub base_sha: Option<String>,
    #[serde(rename = "headSha", skip_serializing_if = "Option::is_none")]
    pub head_sha: Option<String>,
    #[serde(rename = "notProvedReasons")]
    pub not_proved_reasons: Vec<String>,
    #[serde(skip_serializing)]
    pub not_proved_reasons_snake: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dirty: Option<bool>,
    #[serde(rename = "proofScope", skip_serializing_if = "Option::is_none")]
    pub proof_scope: Option<String>,
    #[serde(rename = "dirtyFiles", skip_serializing_if = "Option::is_none")]
    pub dirty_files: Option<Vec<String>>,
    #[serde(rename = "configSource", skip_serializing_if = "Option::is_none")]
    pub config_source: Option<String>,
    #[serde(rename = "touchedFiles", skip_serializing_if = "Option::is_none")]
    pub touched_files: Option<Vec<String>>,
    #[serde(rename = "changedSurfaces", skip_serializing_if = "Option::is_none")]
    pub changed_surfaces: Option<Vec<String>>,
    #[serde(rename = "completedPhases", skip_serializing_if = "Option::is_none")]
    pub completed_phases: Option<Vec<serde_json::Value>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lint: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diff: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub formal: Option<ProveFormalSummary>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub paths: Option<Vec<ProvePhaseResult>>,
    #[serde(rename = "overlayPaths", skip_serializing_if = "Option::is_none")]
    pub overlay_paths: Option<Vec<String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub test: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expect: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub base: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub head: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub test_obj: Option<serde_json::Value>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub paths_json: Option<Vec<serde_json::Value>>,
    #[serde(rename = "proofTiers", skip_serializing_if = "Option::is_none")]
    pub proof_tiers: Option<serde_json::Value>,
}

impl ProveReceipt {
    pub fn to_json_value(&self) -> serde_json::Value {
        let mut v = serde_json::to_value(self).unwrap();
        if let Some(obj) = v.as_object_mut() {
            // Omit empty dirtyFiles (matches JS `...(dirtyFiles.length ? { dirtyFiles } : {})`)
            if obj
                .get("dirtyFiles")
                .and_then(|d| d.as_array())
                .is_some_and(|a| a.is_empty())
            {
                obj.remove("dirtyFiles");
            }
            // In verify mode, replace `test` string with rich `test_obj` and `paths` with rich `paths_json`
            if let Some(tobj) = obj.remove("test_obj") {
                obj.insert("test".to_string(), tobj);
            } else if self.mode == "verify" && self.completed_phases.is_some() {
                obj.entry("test".to_string())
                    .or_insert(serde_json::Value::Null);
            }
            if self.mode == "verify" && self.completed_phases.is_some() {
                obj.entry("configSource".to_string())
                    .or_insert(serde_json::Value::Null);
            }
            if let Some(pjson) = obj.remove("paths_json") {
                obj.insert("paths".to_string(), pjson);
            }
            // Expand `formal` with full 0.1.56 schema keys matching JS formal-verify.mjs
            let target_mods = obj
                .get("changedSurfaces")
                .cloned()
                .unwrap_or_else(|| serde_json::json!([]));
            if let Some(formal_val) = obj.get_mut("formal") {
                if let Some(fobj) = formal_val.as_object_mut() {
                    let ok_val = fobj.get("ok").and_then(|x| x.as_bool()).unwrap_or(true);
                    fobj.entry("satisfiesCodeVerification".to_string())
                        .or_insert(serde_json::json!(ok_val));
                    fobj.entry("files".to_string())
                        .or_insert(serde_json::json!([]));
                    fobj.entry("formalProofs".to_string())
                        .or_insert(serde_json::json!([]));
                    fobj.entry("targetModules".to_string())
                        .or_insert(target_mods);
                    fobj.entry("invariantRules".to_string())
                        .or_insert(serde_json::json!([]));
                    fobj.entry("mutationControl".to_string())
                        .or_insert(serde_json::Value::Null);
                    fobj.entry("errors".to_string())
                        .or_insert(serde_json::json!([]));
                    fobj.entry("notProvedReasons".to_string())
                        .or_insert(serde_json::json!([]));
                    fobj.entry("advisory".to_string())
                        .or_insert(serde_json::Value::Null);
                }
            }
        }
        v
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunProveInput {
    pub cwd: String,
    pub base: Option<String>,
    pub test: Option<String>,
    pub expect: Option<String>,
    pub overlay: Vec<String>,
    pub setup: Option<String>,
    pub timeout_minutes: i64,
    pub json: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunProveResult {
    pub exit_code: i32,
    pub outcome: String,
    pub receipt: Option<ProveReceipt>,
    pub stdout: String,
    pub stderr: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExtraModeAChecks {
    pub tamper_reasons: Vec<String>,
    pub lint_failed: bool,
    pub lint_errors: Vec<String>,
    pub test_integrity_reasons: Vec<String>,
    pub formal_summary: Option<ProveFormalSummary>,
    pub formal_failed: bool,
    pub formal_not_proved: Vec<String>,
    pub multi_part_count: usize,
    pub detected_test_cmd: Option<String>,
}

pub trait ProvePorts {
    fn is_in_git_repo(&mut self, _cwd: &str) -> bool {
        true
    }
    fn merge_base(&mut self, root: &str, base_ref: Option<&str>) -> Option<MergeBaseInfo>;
    fn load_config(&mut self, root: &str, base_sha: Option<&str>)
        -> Option<LoadedVerifyConfigPort>;
    fn exec_cmd(&mut self, key: &str, timeout_minutes: i64) -> Option<CmdExecOutput>;
    fn host_capability(&mut self, name: &str) -> bool;
    fn run_extra_mode_a_checks(
        &mut self,
        _root: &str,
        _mb: &MergeBaseInfo,
        _base_cfg: &VerifyConfig,
        _timeout_minutes: i64,
    ) -> ExtraModeAChecks {
        ExtraModeAChecks::default()
    }
    #[allow(clippy::too_many_arguments)]
    fn run_bug_contrast_native(
        &mut self,
        _root: &str,
        _mb: &MergeBaseInfo,
        _test_cmd: &str,
        _expect: &str,
        _overlay: &[String],
        _setup: Option<&str>,
        _timeout_minutes: i64,
    ) -> Option<(CmdExecOutput, CmdExecOutput, Vec<String>, Option<String>)> {
        // Default None means use ports.exec_cmd("<cwd>:base:<test>") and "<cwd>:head:<test>"
        None
    }
}

fn normalize_diag_line(line: &str) -> &str {
    let t = line.trim_start();
    if let Some(rest) = t.strip_prefix("# ") {
        rest.trim_start()
    } else if let Some(rest) = t.strip_prefix("E ") {
        rest.trim_start()
    } else {
        t
    }
}

pub fn classify_bug_contrast_base_failure(
    base: &CmdExecOutput,
    expect: &str,
) -> Option<&'static str> {
    if base.timed_out {
        return Some("base-timeout");
    }
    if base.signal.is_some()
        || base.status == 126
        || base.status == 127
        || (129..=192).contains(&base.status)
    {
        return Some("setup-error");
    }

    // stderr before stdout
    let combined = format!("{}\n{}", base.stderr, base.stdout);

    const HARD_SETUP_PATTERNS: &[&str] = &[
        "ERR_MODULE_NOT_FOUND",
        "Cannot find module",
        "ModuleNotFoundError",
        "ERROR collecting",
        "command not found",
        "error[E",
        "[build failed]",
        "ENOENT",
    ];
    for pat in HARD_SETUP_PATTERNS {
        if combined.contains(pat) {
            return Some("setup-error");
        }
    }

    const SOFT_ERROR_CLASSES: &[&str] = &["SyntaxError", "ImportError", "FileNotFoundError"];
    for err_cls in SOFT_ERROR_CLASSES {
        let matched_lines: Vec<&str> = combined
            .lines()
            .map(normalize_diag_line)
            .filter(|l| l.contains(err_cls))
            .collect();
        if !matched_lines.is_empty() {
            // Cleared ONLY when --expect names that error class with specific detail matching the diagnostic line itself
            let expect_names_cls = expect.contains(err_cls);
            let expect_has_detail = expect.trim().len() > err_cls.len() + 1;
            let line_matches_expect = matched_lines.iter().any(|l| l.contains(expect));
            if !(expect_names_cls && expect_has_detail && line_matches_expect) {
                return Some("setup-error");
            }
        }
    }

    None
}

fn format_prove_human(receipt: &ProveReceipt) -> String {
    let mut out = format!("Prove ({}): {}\n", receipt.mode, receipt.outcome);
    if let Some(reason) = &receipt.reason {
        out.push_str(&format!("Reason: {reason}\n"));
    }
    if let Some(formal) = &receipt.formal {
        out.push_str(&format!("{}\n", formal.summary));
    }
    if let Some(paths) = &receipt.paths {
        for p in paths {
            out.push_str(&format!(
                "  {} ({}): exit {}\n",
                p.id,
                if p.ok { "ok" } else { "failed" },
                p.status
            ));
        }
    }
    if !receipt.not_proved_reasons.is_empty() {
        out.push_str("Not proved:\n");
        for r in &receipt.not_proved_reasons {
            out.push_str(&format!("  - {r}\n"));
        }
    }
    out
}

fn finalize_result(receipt: ProveReceipt, json: bool) -> RunProveResult {
    let exit_code = receipt.exit_code;
    let outcome = receipt.outcome.clone();
    let stdout = if json {
        format!(
            "{}\n",
            serde_json::to_string(&receipt.to_json_value()).unwrap()
        )
    } else {
        format_prove_human(&receipt)
    };
    RunProveResult {
        exit_code,
        outcome,
        receipt: Some(receipt),
        stdout,
        stderr: String::new(),
    }
}

fn usage_error(msg: impl Into<String>) -> RunProveResult {
    let mut stderr = msg.into();
    if !stderr.ends_with('\n') {
        stderr.push('\n');
    }
    RunProveResult {
        exit_code: 2,
        outcome: "Usage".to_string(),
        receipt: None,
        stdout: String::new(),
        stderr,
    }
}

pub fn run_prove<P: ProvePorts>(input: &RunProveInput, ports: &mut P) -> RunProveResult {
    // 1. Strict upfront validation BEFORE any Git or command execution
    if !(1..=120).contains(&input.timeout_minutes) {
        return usage_error(format!(
            "Invalid --timeout value {}: expected integer in 1..=120.",
            input.timeout_minutes
        ));
    }
    if let Some(ref b) = input.base {
        if b.trim().is_empty() {
            return usage_error("--base must not be blank.");
        }
    }
    if let Some(ref s) = input.setup {
        if s.trim().is_empty() {
            return usage_error("--setup must not be blank.");
        }
    }

    let is_bug_contrast = input.test.is_some() || input.expect.is_some();
    if is_bug_contrast {
        match (&input.test, &input.expect) {
            (Some(t), Some(e)) if !t.trim().is_empty() && !e.trim().is_empty() => {}
            _ => {
                return usage_error(
                    "Bug-contrast mode requires both non-blank --test CMD and --expect TEXT.",
                );
            }
        }
        for ov in &input.overlay {
            if let Err(err) = compile_glob_matcher(ov) {
                return usage_error(format!("Invalid --overlay glob \"{ov}\" ({}).", err.code()));
            }
        }
    }

    if !ports.is_in_git_repo(&input.cwd) {
        return usage_error("pdd prove works inside a Git repository.");
    }

    if is_bug_contrast {
        run_prove_bug_contrast(input, ports)
    } else {
        run_prove_mode_a(input, ports)
    }
}

fn make_not_proved(
    mode: &str,
    reason: Option<&str>,
    base_ref: Option<String>,
    base_sha: Option<String>,
    head_sha: Option<String>,
    mut reasons: Vec<String>,
    json: bool,
) -> RunProveResult {
    reasons.sort();
    reasons.dedup();
    let receipt = ProveReceipt {
        schema_version: "pdd.prove.v1".to_string(),
        mode: mode.to_string(),
        outcome: "Not proved".to_string(),
        exit_code: 3,
        reason: reason.map(str::to_string),
        base_ref,
        base_sha,
        head_sha,
        not_proved_reasons: reasons.clone(),
        not_proved_reasons_snake: reasons,
        dirty: None,
        proof_scope: None,
        dirty_files: None,
        config_source: None,
        touched_files: None,
        changed_surfaces: None,
        formal: None,
        paths: None,
        overlay_paths: None,
        test: None,
        expect: None,
        completed_phases: None,
        lint: None,
        diff: None,
        base: None,
        head: None,
        test_obj: None,
        paths_json: None,
        proof_tiers: None,
    };
    finalize_result(receipt, json)
}

fn run_prove_mode_a<P: ProvePorts>(input: &RunProveInput, ports: &mut P) -> RunProveResult {
    let Some(mb) = ports.merge_base(&input.cwd, input.base.as_deref()) else {
        return make_not_proved(
            "verify",
            Some("base-unavailable"),
            input.base.clone(),
            None,
            None,
            vec!["Could not resolve local Git merge-base".to_string()],
            input.json,
        );
    };

    let loaded_cfg = ports.load_config(&input.cwd, Some(&mb.base_sha));
    let base_verify = match loaded_cfg {
        Some(c) => VerifyConfig {
            configured: c.test.is_some() || c.formal_command.is_some() || !c.paths.is_empty(),
            load_status: if c.errors.is_empty() {
                "ok".to_string()
            } else {
                "invalid".to_string()
            },
            source: Some(format!("{}:pdd.json", mb.base_sha)),
            test: c.test,
            report: None,
            formal_command: c.formal_command,
            mutation_command: None,
            paths: c.paths,
            errors: c.errors,
        },
        None => VerifyConfig {
            configured: false,
            load_status: "absent".to_string(),
            source: None,
            test: None,
            report: None,
            formal_command: None,
            mutation_command: None,
            paths: Vec::new(),
            errors: Vec::new(),
        },
    };

    // Invalid base verify schema -> Failed (exit 1)
    if !base_verify.errors.is_empty() {
        let receipt = ProveReceipt {
            schema_version: "pdd.prove.v1".to_string(),
            mode: "verify".to_string(),
            outcome: "Failed".to_string(),
            exit_code: 1,
            reason: Some("invalid-verify-config".to_string()),
            base_ref: Some(mb.base_ref),
            base_sha: Some(mb.base_sha),
            head_sha: Some(mb.head_sha),
            not_proved_reasons: Vec::new(),
            not_proved_reasons_snake: Vec::new(),
            dirty: None,
            proof_scope: None,
            dirty_files: None,
            config_source: base_verify.source,
            touched_files: Some(mb.touched_files),
            changed_surfaces: None,
            formal: None,
            paths: None,
            overlay_paths: None,
            test: None,
            expect: None,
            completed_phases: None,
            lint: None,
            diff: None,
            base: None,
            head: None,
            test_obj: None,
            paths_json: None,
            proof_tiers: None,
        };
        return finalize_result(receipt, input.json);
    }

    // Record dirty status from `git status --porcelain` BEFORE running tests
    let git_status_key = format!("{}:git status --porcelain", input.cwd);
    let Some(gs_out) = ports.exec_cmd(&git_status_key, input.timeout_minutes) else {
        return make_not_proved(
            "verify",
            Some("git-status-failed"),
            Some(mb.base_ref),
            Some(mb.base_sha),
            Some(mb.head_sha),
            vec!["git status --porcelain failed".to_string()],
            input.json,
        );
    };
    if gs_out.status != 0 {
        return make_not_proved(
            "verify",
            Some("git-status-failed"),
            Some(mb.base_ref),
            Some(mb.base_sha),
            Some(mb.head_sha),
            vec!["git status --porcelain returned non-zero status".to_string()],
            input.json,
        );
    }

    let dirty_lines: Vec<String> = gs_out
        .stdout
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.trim().to_string())
        .collect();
    let dirty = !dirty_lines.is_empty();
    let dirty_files: Vec<String> = dirty_lines.into_iter().take(12).collect();
    let proof_scope = if dirty {
        "working-tree".to_string()
    } else {
        "commit".to_string()
    };

    // Extra native checks (tamper check, lint, diff spotlight, formal, multi-part)
    let extra = ports.run_extra_mode_a_checks(&input.cwd, &mb, &base_verify, input.timeout_minutes);

    if !extra.tamper_reasons.is_empty() {
        return make_not_proved(
            "verify",
            Some("untrusted-config"),
            Some(mb.base_ref),
            Some(mb.base_sha),
            Some(mb.head_sha),
            extra.tamper_reasons,
            input.json,
        );
    }

    if extra.lint_failed {
        let receipt = ProveReceipt {
            schema_version: "pdd.prove.v1".to_string(),
            mode: "verify".to_string(),
            outcome: "Failed".to_string(),
            exit_code: 1,
            reason: Some("lint-failed".to_string()),
            base_ref: Some(mb.base_ref),
            base_sha: Some(mb.base_sha),
            head_sha: Some(mb.head_sha),
            not_proved_reasons: Vec::new(),
            not_proved_reasons_snake: Vec::new(),
            dirty: Some(dirty),
            proof_scope: Some(proof_scope),
            dirty_files: Some(dirty_files),
            config_source: base_verify.source,
            touched_files: Some(mb.touched_files),
            changed_surfaces: None,
            formal: extra.formal_summary,
            paths: None,
            overlay_paths: None,
            test: None,
            expect: None,
            completed_phases: None,
            lint: None,
            diff: None,
            base: None,
            head: None,
            test_obj: None,
            paths_json: None,
            proof_tiers: None,
        };
        return finalize_result(receipt, input.json);
    }

    let matched = match_verify_paths(&base_verify, &mb.touched_files);
    let mut not_proved_reasons: Vec<String> = Vec::new();
    not_proved_reasons.extend(extra.test_integrity_reasons);

    if !matched.unmapped_surfaces.is_empty() {
        not_proved_reasons.push(format!(
            "Unmapped changed production surface(s): {}",
            matched.unmapped_surfaces.join(", ")
        ));
    }

    // Check host capabilities for all matched verify.paths
    for mp in &matched.matched {
        if !mp.needs.is_empty() {
            let mut probed = BTreeMap::new();
            for need in &mp.needs {
                probed.insert(need.clone(), ports.host_capability(need));
            }
            let cap_res = match_capabilities(&mp.needs, &probed, None, &BTreeMap::new());
            if !cap_res.satisfied {
                not_proved_reasons.push(format!(
                    "Missing host capability for verify path \"{}\": {}",
                    mp.id,
                    cap_res.missing.join(", ")
                ));
            }
        }
    }

    // Multi-part integration requirement
    if extra.multi_part_count >= 2 && !matched.changed_surfaces.is_empty() {
        let has_cross_part = base_verify.paths.iter().any(|p| {
            matches!(
                p.scope.as_deref(),
                Some("integration") | Some("cross-part") | Some("journey") | Some("e2e")
            )
        });
        if !has_cross_part {
            not_proved_reasons.push(
                "[multi-part-integration-missing] multi-part product/plan.md requires a cross-part verify.paths recipe"
                    .to_string(),
            );
        } else {
            let ran_cross_part = matched.matched.iter().any(|p| {
                matches!(
                    p.scope.as_deref(),
                    Some("integration") | Some("cross-part") | Some("journey") | Some("e2e")
                )
            });
            if !ran_cross_part {
                not_proved_reasons.push(
                    "[multi-part-integration-not-executed] cross-part verify.paths recipe did not match touched surfaces"
                        .to_string(),
                );
            }
        }
    }

    if !not_proved_reasons.is_empty() {
        not_proved_reasons.sort();
        not_proved_reasons.dedup();
        let receipt = ProveReceipt {
            schema_version: "pdd.prove.v1".to_string(),
            mode: "verify".to_string(),
            outcome: "Not proved".to_string(),
            exit_code: 3,
            reason: Some("uncovered-or-missing-capability".to_string()),
            base_ref: Some(mb.base_ref),
            base_sha: Some(mb.base_sha),
            head_sha: Some(mb.head_sha),
            not_proved_reasons: not_proved_reasons.clone(),
            not_proved_reasons_snake: not_proved_reasons,
            dirty: Some(dirty),
            proof_scope: Some(proof_scope),
            dirty_files: Some(dirty_files),
            config_source: base_verify.source,
            touched_files: Some(mb.touched_files),
            changed_surfaces: Some(matched.changed_surfaces),
            formal: extra.formal_summary,
            paths: Some(Vec::new()),
            overlay_paths: None,
            test: None,
            expect: None,
            completed_phases: None,
            lint: None,
            diff: None,
            base: None,
            head: None,
            test_obj: None,
            paths_json: None,
            proof_tiers: None,
        };
        return finalize_result(receipt, input.json);
    }

    // Run matched base-trusted verify.paths recipes + repo test command (matching JS prove.mjs order & receipt!)
    let mut phase_results = Vec::new();
    let mut rich_paths: Vec<serde_json::Value> = Vec::new();
    let mut any_failed = false;

    for mp in &matched.matched {
        let key = format!("{}:{}", input.cwd, mp.run);
        match ports.exec_cmd(&key, input.timeout_minutes) {
            None => {
                not_proved_reasons.push(format!("Runner missing for verify path \"{}\"", mp.id));
            }
            Some(out) => {
                if out.timed_out {
                    not_proved_reasons.push(format!("Verify path \"{}\" timed out", mp.id));
                } else if out.status == 126 || out.status == 127 {
                    not_proved_reasons.push(format!(
                        "Runner binary unavailable for verify path \"{}\"",
                        mp.id
                    ));
                } else {
                    let ok = out.status == 0;
                    if !ok {
                        any_failed = true;
                    }
                    let summary = summarize_prove_output(&out.stdout, &out.stderr);
                    let path_matched_files = mp.matched_files.clone();
                    phase_results.push(ProvePhaseResult {
                        id: mp.id.clone(),
                        command: mp.run.clone(),
                        status: out.status,
                        ok,
                        reason: if ok {
                            None
                        } else {
                            Some("verify-path-failed".to_string())
                        },
                    });
                    rich_paths.push(serde_json::json!({
                        "id": mp.id,
                        "name": mp.name,
                        "tier": "real-host",
                        "run": mp.run,
                        "matchedFiles": path_matched_files,
                        "needs": mp.needs,
                        "status": if ok { "proved" } else { "failed" },
                        "timedOut": out.timed_out,
                        "stuck": false,
                        "exitCode": out.status,
                        "durationMs": 0,
                        "ok": ok,
                        "summary": summary,
                    }));
                }
            }
        }
    }

    let mut test_result_json: Option<serde_json::Value> = None;
    let mut test_phase_status = "ok";
    let repo_test_cmd = base_verify.test.clone().or(extra.detected_test_cmd);
    if let Some(ref test_cmd) = repo_test_cmd {
        let key = format!("{}:{test_cmd}", input.cwd);
        match ports.exec_cmd(&key, input.timeout_minutes) {
            None => {
                test_phase_status = "not-proved";
                not_proved_reasons.push(format!("Missing test runner for \"{test_cmd}\""));
            }
            Some(out) => {
                let summary = summarize_prove_output(&out.stdout, &out.stderr);
                if out.timed_out {
                    test_phase_status = "not-proved";
                    not_proved_reasons.push(format!("Repo test \"{test_cmd}\" timed out"));
                } else if out.status == 126 || out.status == 127 {
                    test_phase_status = "not-proved";
                    not_proved_reasons
                        .push(format!("Test runner binary unavailable for \"{test_cmd}\""));
                } else {
                    let ok = out.status == 0;
                    if !ok {
                        any_failed = true;
                        test_phase_status = "failed";
                    }
                    test_result_json = Some(serde_json::json!({
                        "command": test_cmd,
                        "ok": ok,
                        "timedOut": out.timed_out,
                        "stuck": false,
                        "hardSetupFailure": false,
                        "notProved": false,
                        "exitCode": out.status,
                        "durationMs": 0,
                        "setupError": "",
                        "summary": summary,
                    }));
                }
            }
        }
    }

    if repo_test_cmd.is_none() {
        test_phase_status = "not-proved";
        not_proved_reasons.push(
            "No verify.test command configured in merge-base pdd.json and no standard test runner detected."
                .to_string(),
        );
    }

    if extra.formal_summary.as_ref().is_some_and(|f| !f.ok) {
        any_failed = true;
    }

    let (outcome, exit_code, reason) = if any_failed {
        ("Failed", 1, Some("tests-failed".to_string()))
    } else if !not_proved_reasons.is_empty() {
        ("Not proved", 3, None)
    } else {
        ("Proved", 0, None)
    };

    not_proved_reasons.sort();
    not_proved_reasons.dedup();

    let paths_ok_count = phase_results.iter().filter(|p| p.ok).count();
    let formal_state = extra
        .formal_summary
        .as_ref()
        .map(|f| f.state.clone())
        .unwrap_or_else(|| "not-applicable".to_string());
    let mut completed_phases = vec![
        serde_json::json!({ "phase": "lint", "status": if extra.lint_failed { "failed" } else { "ok" } }),
        serde_json::json!({ "phase": "diff", "status": "ok" }),
    ];
    if !phase_results.is_empty() {
        completed_phases.push(serde_json::json!({
            "phase": "paths",
            "status": format!("{paths_ok_count}/{} ok", phase_results.len())
        }));
    }
    completed_phases.push(serde_json::json!({ "phase": "formal", "status": formal_state }));
    if repo_test_cmd.is_some() {
        completed_phases.push(serde_json::json!({ "phase": "test", "status": test_phase_status }));
    }
    let sim_runs: Vec<String> = repo_test_cmd.clone().into_iter().collect();
    let real_runs: Vec<String> = phase_results.iter().map(|p| p.id.clone()).collect();
    let proof_tiers = serde_json::json!({
        "simulated": {
            "label": "simulated",
            "status": if !sim_runs.is_empty() && test_phase_status == "ok" { "Proved" } else if test_phase_status == "failed" { "Failed" } else { "Not proved" },
            "runs": sim_runs,
        },
        "realHost": {
            "label": "real-host run",
            "status": if !real_runs.is_empty() && paths_ok_count == phase_results.len() { "Proved" } else if !real_runs.is_empty() { "Failed" } else { "Not proved" },
            "runs": real_runs,
        },
        "adversarial": {
            "label": "adversarial run",
            "status": "Not proved",
            "runs": [],
        },
    });
    let cfg_source = base_verify.source.map(|src| {
        if src == "pdd.json" {
            format!("{}:pdd.json", mb.base_sha)
        } else {
            src
        }
    });

    let receipt = ProveReceipt {
        schema_version: "pdd.prove.v1".to_string(),
        mode: "verify".to_string(),
        outcome: outcome.to_string(),
        exit_code,
        reason,
        base_ref: Some(mb.base_ref),
        base_sha: Some(mb.base_sha),
        head_sha: Some(mb.head_sha),
        not_proved_reasons: not_proved_reasons.clone(),
        not_proved_reasons_snake: not_proved_reasons,
        dirty: Some(dirty),
        proof_scope: Some(proof_scope),
        dirty_files: if dirty_files.is_empty() {
            None
        } else {
            Some(dirty_files)
        },
        config_source: cfg_source,
        touched_files: Some(mb.touched_files),
        changed_surfaces: Some(matched.changed_surfaces),
        completed_phases: Some(completed_phases),
        lint: Some(
            serde_json::json!({ "ok": !extra.lint_failed, "errors": extra.lint_errors, "warnings": [] }),
        ),
        diff: Some(serde_json::json!({ "ok": true, "errors": [], "advisories": [] })),
        formal: extra.formal_summary,
        paths: Some(phase_results),
        overlay_paths: None,
        test: None,
        expect: None,
        base: None,
        head: None,
        test_obj: test_result_json,
        paths_json: Some(rich_paths),
        proof_tiers: Some(proof_tiers),
    };

    finalize_result(receipt, input.json)
}

fn run_prove_bug_contrast<P: ProvePorts>(input: &RunProveInput, ports: &mut P) -> RunProveResult {
    let test_cmd = input.test.as_deref().unwrap();
    let expect = input.expect.as_deref().unwrap();

    let Some(mb) = ports.merge_base(&input.cwd, input.base.as_deref()) else {
        return make_not_proved(
            "bug-contrast",
            Some("base-unavailable"),
            input.base.clone(),
            None,
            None,
            vec!["Could not resolve local Git merge-base".to_string()],
            input.json,
        );
    };

    let (base_out, head_out, overlay_paths, setup_err) = if let Some(native_res) = ports
        .run_bug_contrast_native(
            &input.cwd,
            &mb,
            test_cmd,
            expect,
            &input.overlay,
            input.setup.as_deref(),
            input.timeout_minutes,
        ) {
        native_res
    } else {
        let base_key = format!("{}:base:{test_cmd}", input.cwd);
        let head_key = format!("{}:head:{test_cmd}", input.cwd);
        let Some(b_out) = ports.exec_cmd(&base_key, input.timeout_minutes) else {
            return make_not_proved(
                "bug-contrast",
                Some("setup-error"),
                Some(mb.base_ref),
                Some(mb.base_sha),
                Some(mb.head_sha),
                vec!["Base command execution failed to start".to_string()],
                input.json,
            );
        };
        let Some(h_out) = ports.exec_cmd(&head_key, input.timeout_minutes) else {
            return make_not_proved(
                "bug-contrast",
                Some("setup-error"),
                Some(mb.base_ref),
                Some(mb.base_sha),
                Some(mb.head_sha),
                vec!["Head command execution failed to start".to_string()],
                input.json,
            );
        };
        (b_out, h_out, Vec::new(), None)
    };

    let summarize_cmd = |out: &CmdExecOutput, check_expect: bool| -> serde_json::Value {
        let combined = format!("{}\n{}", out.stdout, out.stderr);
        let summary = summarize_prove_output(&out.stdout, &out.stderr);
        let expected_found = check_expect && combined.contains(expect);
        serde_json::json!({
            "exitCode": out.status,
            "signal": out.signal,
            "ok": out.status == 0 && !out.timed_out,
            "timedOut": out.timed_out,
            "stuck": false,
            "durationMs": 0,
            "setupError": "",
            "expectedFound": expected_found,
            "summary": summary,
        })
    };
    let base_summary_json = summarize_cmd(&base_out, true);
    let head_summary_json = summarize_cmd(&head_out, false);
    let base_summary_line = summarize_prove_output(&base_out.stdout, &base_out.stderr);

    let build_bc_receipt =
        |outcome: &str, exit_code: i32, reason: &str, reasons: Vec<String>| -> ProveReceipt {
            ProveReceipt {
                schema_version: "pdd.prove.v1".to_string(),
                mode: "bug-contrast".to_string(),
                outcome: outcome.to_string(),
                exit_code,
                reason: Some(reason.to_string()),
                base_ref: Some(mb.base_ref.clone()),
                base_sha: Some(mb.base_sha.clone()),
                head_sha: Some(mb.head_sha.clone()),
                not_proved_reasons: reasons.clone(),
                not_proved_reasons_snake: reasons,
                dirty: None,
                proof_scope: None,
                dirty_files: None,
                config_source: None,
                touched_files: None,
                changed_surfaces: None,
                completed_phases: None,
                lint: None,
                diff: None,
                formal: None,
                paths: None,
                overlay_paths: Some(overlay_paths.clone()),
                test: Some(test_cmd.to_string()),
                expect: Some(expect.to_string()),
                base: Some(base_summary_json.clone()),
                head: Some(head_summary_json.clone()),
                test_obj: None,
                paths_json: None,
                proof_tiers: None,
            }
        };

    if let Some(err) = setup_err {
        return finalize_result(
            build_bc_receipt("Not proved", 3, "setup-error", vec![err]),
            input.json,
        );
    }

    if let Some(base_reason) = classify_bug_contrast_base_failure(&base_out, expect) {
        let msg = if base_reason == "base-timeout" {
            "Base test command timed out".to_string()
        } else {
            "Base test command failed with a setup/compile/import/signal error".to_string()
        };
        return finalize_result(
            build_bc_receipt("Not proved", 3, base_reason, vec![msg]),
            input.json,
        );
    }

    if base_out.status == 0 {
        return finalize_result(
            build_bc_receipt("Failed", 1, "base-passes", Vec::new()),
            input.json,
        );
    }

    let combined_base = format!("{}\n{}", base_out.stderr, base_out.stdout);
    if !combined_base.contains(expect) {
        return finalize_result(
            build_bc_receipt(
                "Not proved",
                3,
                "wrong-reason",
                vec![format!(
                    "Base failed (exit {}), but output did not contain expected symptom {} (observed: {}).",
                    base_out.status,
                    serde_json::to_string(expect).unwrap_or_else(|_| format!("\"{expect}\"")),
                    if base_summary_line.is_empty() { "no output" } else { &base_summary_line }
                )],
            ),
            input.json,
        );
    }

    if head_out.timed_out {
        return finalize_result(
            build_bc_receipt(
                "Not proved",
                3,
                "head-timeout",
                vec!["Head test command timed out".to_string()],
            ),
            input.json,
        );
    }

    if head_out.status != 0 {
        return finalize_result(
            build_bc_receipt("Failed", 1, "head-fails", Vec::new()),
            input.json,
        );
    }

    finalize_result(
        build_bc_receipt("Proved", 0, "proved", Vec::new()),
        input.json,
    )
}

fn summarize_prove_output(stdout: &str, stderr: &str) -> String {
    let combined = format!("{stdout}\n{stderr}");
    let mut last_canonical: Option<String> = None;
    let mut last_non_empty: Option<String> = None;
    for raw in combined.lines() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        last_non_empty = Some(line.to_string());
        if line.starts_with("# fail ")
            || line.starts_with("# pass ")
            || line.starts_with("# tests ")
            || line.starts_with("test result:")
        {
            last_canonical = Some(line.to_string());
        }
    }
    last_canonical.or(last_non_empty).unwrap_or_default()
}
