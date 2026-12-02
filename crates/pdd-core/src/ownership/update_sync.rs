use crate::ownership::changed_map::{
    analyze_changed_map, format_changed_rows_text, reminder_for_module, ChangedMapRequest,
    ChangedModuleRow, ChangedPromptGroup, ChangedScope, ChangedSymbol, DiffStats, UnownedRow,
};
use pdd_infra::subprocess::{write_stderr_safe, write_stdout_epipe_safe};
use serde::Serialize;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

const WRITE_RETIRED_MESSAGE: &str = "\
Location: pdd update --write
Invariant: pdd update is read-only and does not write .pdd/sync/ sidecars or rewrite source header hashes.
Fix: inspect affected prompts with read-only `pdd update` (or `pdd status --changed`), update owning *.prompt.md prose directly, and verify with `pdd lint`.
Rerun: pdd update [FILE...] [--from RANGE] [--branch] [--all] [--json]";

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DriftedItem {
    path: String,
    owner: String,
    status: String,
}

impl DriftedItem {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn owner(&self) -> &str {
        &self.owner
    }

    pub fn status(&self) -> &str {
        &self.status
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ReminderItem {
    path: String,
    owner: String,
    status: String,
    message: String,
}

impl ReminderItem {
    pub fn path(&self) -> &str {
        &self.path
    }

    pub fn owner(&self) -> &str {
        &self.owner
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UpdatePromptGroup {
    prompt: String,
    status: String,
    prompt_changed: bool,
    prompt_sha256: Option<String>,
    owner_certain: bool,
    modules: Vec<String>,
    diff_stats: DiffStats,
    changed_symbols: Vec<ChangedSymbol>,
    instructions: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UpdateReport {
    schema_version: &'static str,
    ok: bool,
    mode: &'static str,
    scope: ChangedScope,
    prompts: Vec<UpdatePromptGroup>,
    modules: Vec<ChangedModuleRow>,
    unowned: Vec<UnownedRow>,
    drifted: Vec<DriftedItem>,
    reminders: Vec<ReminderItem>,
    updated: Vec<String>,
}

impl UpdateReport {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn mode(&self) -> &str {
        self.mode
    }

    pub fn scope(&self) -> &ChangedScope {
        &self.scope
    }

    pub fn modules(&self) -> &[ChangedModuleRow] {
        &self.modules
    }

    pub fn drifted(&self) -> &[DriftedItem] {
        &self.drifted
    }

    pub fn reminders(&self) -> &[ReminderItem] {
        &self.reminders
    }

    pub fn unowned(&self) -> &[UnownedRow] {
        &self.unowned
    }
}

#[derive(Debug, Clone)]
pub struct UpdateResult {
    ok: bool,
    exit_code: i32,
    error: Option<String>,
    root: Option<PathBuf>,
    report: Option<UpdateReport>,
    base_prompts: Vec<ChangedPromptGroup>,
}

impl UpdateResult {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }

    pub fn error(&self) -> Option<&str> {
        self.error.as_deref()
    }

    pub fn root(&self) -> Option<&Path> {
        self.root.as_deref()
    }

    pub fn report(&self) -> Option<&UpdateReport> {
        self.report.as_ref()
    }

    pub fn format_text(&self) -> String {
        let Some(ref rep) = self.report else {
            return String::new();
        };
        let heading = format!("pdd update ({})", rep.mode);
        format_changed_rows_text(&heading, &self.base_prompts, &rep.modules, &rep.unowned)
    }

    pub fn format_json(&self) -> String {
        let Some(ref rep) = self.report else {
            return "{}\n".to_string();
        };
        format!(
            "{}\n",
            serde_json::to_string(rep).unwrap_or_else(|_| "{}".to_string())
        )
    }
}

#[derive(Debug, Clone)]
pub struct UpdateRequest<'a> {
    pub cwd: &'a Path,
    pub files: &'a [String],
    pub from: Option<&'a str>,
    pub all: bool,
    pub branch: bool,
    pub check: bool,
    pub write: bool,
}

fn instructions_for(group: &ChangedPromptGroup, rows: &[&ChangedModuleRow]) -> Vec<String> {
    let mut out = Vec::new();
    let stale: Vec<&str> = rows
        .iter()
        .filter(|r| r.status() == "prompt-stale")
        .map(|r| r.path())
        .collect();
    if !stale.is_empty() {
        out.push(format!(
            "Legacy header hash disagrees with {} for {}; verify behavior and update or remove the legacy sha256 header.",
            group.prompt(),
            stale.join(", ")
        ));
    }
    let deleted: Vec<&str> = rows
        .iter()
        .filter(|r| r.status() == "deleted")
        .map(|r| r.path())
        .collect();
    if !deleted.is_empty() {
        out.push(format!(
            "Bound module(s) missing on disk ({}); remove stale entries from pdd-bindings.json or restore the file.",
            deleted.join(", ")
        ));
    }
    for m in rows {
        if let Some(reminder) = reminder_for_module(m) {
            out.push(reminder);
        }
    }
    if !out.is_empty() {
        return out;
    }
    if group.status() == "reconciled" {
        return vec![format!("Co-changed with {}; reconciled.", group.prompt())];
    }
    vec!["In sync; no action needed.".to_string()]
}

pub fn analyze_update(req: UpdateRequest<'_>) -> UpdateResult {
    if req.check && req.write {
        return UpdateResult {
            ok: false,
            exit_code: 2,
            error: Some("Cannot combine --check and --write.".to_string()),
            root: None,
            report: None,
            base_prompts: Vec::new(),
        };
    }
    if req.write {
        return UpdateResult {
            ok: false,
            exit_code: 2,
            error: Some(WRITE_RETIRED_MESSAGE.to_string()),
            root: None,
            report: None,
            base_prompts: Vec::new(),
        };
    }

    let mode = if req.check { "check" } else { "plan" };
    let is_default_scope = req.files.is_empty() && req.from.is_none() && !req.all && !req.branch;

    let mut analyzed = analyze_changed_map(ChangedMapRequest {
        cwd: req.cwd,
        files: req.files,
        from: req.from,
        all: req.all,
        branch: req.branch,
    });
    if let Some(err) = analyzed.error() {
        let message = if err == "This command works inside a Git repository." {
            "pdd update works inside a Git repository.".to_string()
        } else {
            err.to_string()
        };
        return UpdateResult {
            ok: false,
            exit_code: analyzed.exit_code(),
            error: Some(message),
            root: None,
            report: None,
            base_prompts: Vec::new(),
        };
    }

    let mut widened = false;
    if req.check
        && is_default_scope
        && analyzed
            .report()
            .is_some_and(|r| r.modules().is_empty() && r.prompts().is_empty())
    {
        let next = analyze_changed_map(ChangedMapRequest {
            cwd: req.cwd,
            files: &[],
            from: None,
            all: true,
            branch: false,
        });
        if let Some(err) = next.error() {
            return UpdateResult {
                ok: false,
                exit_code: next.exit_code(),
                error: Some(err.to_string()),
                root: None,
                report: None,
                base_prompts: Vec::new(),
            };
        }
        analyzed = next;
        widened = true;
    }

    let base = analyzed.report().expect("checked ok");
    let scope = if widened {
        base.scope().clone().with_widened_from("working-tree")
    } else {
        base.scope().clone()
    };

    let drifted: Vec<DriftedItem> = base
        .modules()
        .iter()
        .filter(|m| matches!(m.status(), "prompt-stale" | "deleted"))
        .map(|m| DriftedItem {
            path: m.path().to_string(),
            owner: m.owner().to_string(),
            status: m.status().to_string(),
        })
        .collect();
    let reminders: Vec<ReminderItem> = base
        .modules()
        .iter()
        .filter_map(|m| {
            reminder_for_module(m).map(|message| ReminderItem {
                path: m.path().to_string(),
                owner: m.owner().to_string(),
                status: m.status().to_string(),
                message,
            })
        })
        .collect();

    let ok = if mode == "check" {
        drifted.is_empty()
    } else {
        true
    };
    let exit_code = if mode == "check" && !drifted.is_empty() {
        1
    } else {
        0
    };

    let mut mods_by_prompt: HashMap<&str, Vec<&ChangedModuleRow>> = HashMap::new();
    for m in base.modules() {
        mods_by_prompt.entry(m.owner()).or_default().push(m);
    }
    let update_prompts: Vec<UpdatePromptGroup> = base
        .prompts()
        .iter()
        .map(|group| {
            let rows = mods_by_prompt
                .get(group.prompt())
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            UpdatePromptGroup {
                prompt: group.prompt().to_string(),
                status: group.status().to_string(),
                prompt_changed: group.prompt_changed(),
                prompt_sha256: group.prompt_sha256().map(String::from),
                owner_certain: group.owner_certain(),
                modules: group.modules().to_vec(),
                diff_stats: group.diff_stats().clone(),
                changed_symbols: group.changed_symbols().to_vec(),
                instructions: instructions_for(group, rows),
            }
        })
        .collect();

    let report = UpdateReport {
        schema_version: "pdd.update-sync.v1",
        ok,
        mode,
        scope,
        prompts: update_prompts,
        modules: base.modules().to_vec(),
        unowned: base.unowned().to_vec(),
        drifted,
        reminders,
        updated: Vec::new(),
    };

    UpdateResult {
        ok,
        exit_code,
        error: None,
        root: analyzed.root().map(Path::to_path_buf),
        report: Some(report),
        base_prompts: base.prompts().to_vec(),
    }
}

pub fn run_update(req: UpdateRequest<'_>, json: bool) -> i32 {
    let result = analyze_update(req);
    if let Some(err) = result.error() {
        write_stderr_safe(&format!("{err}\n"));
        return result.exit_code();
    }
    let output = if json {
        result.format_json()
    } else {
        result.format_text()
    };
    let _ = write_stdout_epipe_safe(&output);
    result.exit_code()
}
