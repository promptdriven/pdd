// Prompt: prompts/autopilot/rust-machine-config.prompt.md

use super::{
    ask, check_role_choice, choose_budget, detect, read_answer, read_choice, save, set_role,
    AutopilotCommandInput, ROLES,
};
use crate::redaction::redact_outbound;
use crate::workflow::{
    parse_yaml_frontmatter, read_bundled_playbook, replace_workflow_setting, repository_root,
    validate_workflow_config,
};
use pdd_infra::fs_safe::{read_bounded_utf8, write_atomic_private};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::Path;

const JOBS: [&str; 4] = [
    "Read and sort issues",
    "Write the fix",
    "Review the fix",
    "Quick small tasks",
];

pub(super) fn ai_summary(config: &Value, suffix: &str) -> String {
    let roles = &config["roles"];
    let command = roles["builder"]["command"].as_str().unwrap_or("");
    if command.is_empty() && ROLES.iter().all(|role| roles[role]["command"] == "") {
        "choose an AI".into()
    } else if ROLES.iter().all(|role| {
        roles[role]["command"] == command && roles[role]["cli"] == roles["builder"]["cli"]
    }) {
        format!("{command}{suffix}")
    } else {
        ROLES
            .iter()
            .map(|role| roles[role]["command"].as_str().unwrap_or(""))
            .collect::<Vec<_>>()
            .join(" / ")
    }
}

pub(super) fn limit_summary(config: &Value) -> String {
    if config["budget"]["mode"] == "api" {
        format!("API key, ${}/day", config["budget"]["daily_usd"])
    } else {
        "subscription".into()
    }
}

fn edit_number(config: &mut Value, key: &str, label: &str, integer: bool) -> Result<(), String> {
    let answer = ask(&format!("  {label} [{}]:", config[key]))?;
    if !answer.is_empty() {
        config[key] = if integer {
            json!(answer
                .parse::<u64>()
                .map_err(|_| format!("{label} must be an integer."))?)
        } else {
            json!(answer
                .parse::<f64>()
                .map_err(|_| format!("{label} must be a number."))?)
        };
    }
    Ok(())
}

pub(super) fn edit_machine(
    input: &AutopilotCommandInput<'_>,
    path: &Path,
    config: &mut Value,
) -> Result<(), String> {
    loop {
        let test = if config["test_mode"] == "full_local" {
            "full"
        } else {
            "quick"
        };
        let customized = ROLES.iter().any(|role| {
            config["roles"][role]["model"] != "" || config["roles"][role]["effort"] != ""
        });
        println!(
            "Advanced settings (this computer)\n  1) AI for each job                 {}\n  2) Model and effort for each job   {}\n  3) Issues at once                  {}\n  4) Check GitHub every              {} min\n  5) Keep free (RAM / disk / CPU)    {} GB / {} GB / {}%\n  6) Tests before a PR               {test}\n  7) Daily limit                     {}\n  8) Settings for this repo...\n  9) Stop a frozen job after N hours {}\n  0) Done",
            redact_outbound(&ai_summary(config, " for all"), &[]),
            if customized { "customized" } else { "AI default" },
            config["max_parallel_workers"], config["check_interval_minutes"],
            config["min_free_ram_gb"], config["min_free_disk_gb"], config["max_cpu_pct"],
            limit_summary(config),
            if config["stop_frozen_after_hours"].as_f64() == Some(0.0) { "off".into() } else { config["stop_frozen_after_hours"].to_string() },
        );
        let Some(choice) = read_answer("  Choice [0]:")? else {
            return Ok(());
        };
        let mut edited = config.clone();
        let result = match choice.as_str() {
            "" | "0" => return Ok(()),
            "1" => edit_job_ais(input, &mut edited),
            "2" => edit_job_models(&mut edited),
            "3" => edit_number(&mut edited, "max_parallel_workers", "Issues at once", true),
            "4" => edit_number(
                &mut edited,
                "check_interval_minutes",
                "Minutes between GitHub checks",
                true,
            ),
            "5" => [
                ("min_free_ram_gb", "Free RAM (GB)"),
                ("min_free_disk_gb", "Free disk (GB)"),
                ("max_cpu_pct", "CPU limit (%)"),
            ]
            .into_iter()
            .try_for_each(|(key, label)| edit_number(&mut edited, key, label, false)),
            "6" => {
                select_option("Tests before a PR", ["quick", "full"], test == "full").map(|full| {
                    edited["test_mode"] = json!(if full { "full_local" } else { "fast_local" })
                })
            }
            "7" => choose_budget(&mut edited, "Daily limit?"),
            "8" => match edit_repo(input.cwd) {
                Ok(()) => continue,
                Err(err) => Err(err),
            },
            "9" => edit_number(
                &mut edited,
                "stop_frozen_after_hours",
                "Idle hours before stopping (0 to disable)",
                false,
            ),
            _ => Err("Choose a listed menu number.".into()),
        };
        result?;
        if edited != *config {
            save(path, &edited)?;
            *config = edited;
            println!("Saved machine settings.");
        }
    }
}

fn edit_job_ais(input: &AutopilotCommandInput<'_>, config: &mut Value) -> Result<(), String> {
    let clis = detect(input.env, input.cwd, Some(5000), true);
    let mut checked = BTreeMap::new();
    println!("AI for each job (Enter keeps the current choice)\n  Use KIND[@COMMAND]. A different AI family reviews better.");
    for (role, label) in ROLES.into_iter().zip(JOBS) {
        let current = config["roles"][role]["command"].as_str().unwrap_or("");
        let value = ask(&format!("  {label:21} [{current}]:"))?;
        if !value.is_empty() {
            let value = check_role_choice(&value, &clis, input, &mut checked)?;
            set_role(config, role, &value);
        }
    }
    Ok(())
}

fn edit_job_models(config: &mut Value) -> Result<(), String> {
    println!("Model and effort for each job (Enter keeps the current choice, - uses AI default)");
    for (role, label) in ROLES.into_iter().zip(JOBS) {
        for key in ["model", "effort"] {
            let current = config["roles"][role][key].as_str().unwrap_or("");
            let current = if current.is_empty() {
                "AI default"
            } else {
                current
            };
            let answer = ask(&format!("  {label} {key} [{current}]:"))?;
            if !answer.is_empty() {
                config["roles"][role][key] = json!(if answer == "-" { "" } else { &answer });
            }
        }
    }
    Ok(())
}

fn select_option(label: &str, labels: [&str; 2], second: bool) -> Result<bool, String> {
    println!("  {label}\n     1) {}\n     2) {}", labels[0], labels[1]);
    let current = if second { 2 } else { 1 };
    match read_choice(&format!("     [{current}]:"), current)? {
        1 => Ok(false),
        2 => Ok(true),
        _ => Err("Choose option 1 or 2.".into()),
    }
}

enum RepoChoices {
    Options([(&'static str, &'static str); 2]),
    Limit {
        default: Option<u64>,
        min: u64,
        max: u64,
    },
}

struct RepoSetting {
    key: &'static str,
    label: &'static str,
    choices: RepoChoices,
}

const REPO_SETTINGS: [RepoSetting; 6] = [
    RepoSetting {
        key: "mode",
        label: "Mode",
        choices: RepoChoices::Options([
            ("observe", "observe (you merge)"),
            ("auto", "auto (Autopilot merges)"),
        ]),
    },
    RepoSetting {
        key: "prompt_space_handoff",
        label: "After Prompt Space",
        choices: RepoChoices::Options([
            ("auto-continue", "keep going to code"),
            ("pause-for-approval", "wait until I say go"),
        ]),
    },
    RepoSetting {
        key: "pr_style",
        label: "PR style",
        choices: RepoChoices::Options([("2-pr", "2 PRs (prompts, then code)"), ("1-pr", "1 PR")]),
    },
    RepoSetting {
        key: "max_open_prs",
        label: "Most open Autopilot PRs",
        choices: RepoChoices::Limit {
            default: None,
            min: 1,
            max: 500,
        },
    },
    RepoSetting {
        key: "appears_twice_action",
        label: "Same problem seen twice",
        choices: RepoChoices::Options([
            ("ask_human", "ask a person"),
            ("auto_pr", "open a root-cause PR"),
        ]),
    },
    RepoSetting {
        key: "max_repair_rounds",
        label: "Most review rounds",
        choices: RepoChoices::Limit {
            default: Some(3),
            min: 0,
            max: 5,
        },
    },
];

impl RepoSetting {
    fn summary(&self, current: &Value) -> String {
        match self.choices {
            RepoChoices::Options([first, second]) => if current == second.0 {
                second.1
            } else {
                first.1
            }
            .into(),
            RepoChoices::Limit { default, .. } => current
                .as_u64()
                .or(default)
                .map_or_else(|| "no limit".into(), |number| number.to_string()),
        }
    }

    fn edit(&self, current: &Value) -> Result<Option<Value>, String> {
        match self.choices {
            RepoChoices::Options([first, second]) => {
                let was_second = current == second.0;
                let selected = select_option(self.label, [first.1, second.1], was_second)?;
                Ok((selected != was_second)
                    .then(|| json!(if selected { second.0 } else { first.0 })))
            }
            RepoChoices::Limit { default, min, max } => {
                let hint = if default.is_none() { ", or 'none'" } else { "" };
                let answer = ask(&format!(
                    "  {} ({min}–{max}{hint}) [{}]:",
                    self.label,
                    self.summary(current)
                ))?;
                if answer.is_empty() {
                    return Ok(None);
                }
                if default.is_none() && answer.eq_ignore_ascii_case("none") {
                    return Ok(current.as_u64().map(|_| Value::Null));
                }
                let number = answer
                    .parse::<u64>()
                    .ok()
                    .filter(|value| (min..=max).contains(value))
                    .ok_or_else(|| format!("{} must be between {min} and {max}.", self.label))?;
                Ok((current.as_u64().or(default) != Some(number)).then(|| json!(number)))
            }
        }
    }
}

fn read_local_workflow(path: &Path) -> Result<Option<(String, u32)>, String> {
    let meta = match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_file() => meta,
        Ok(_) => return Err("WORKFLOW.md must be a regular file.".into()),
        Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(format!("Cannot inspect WORKFLOW.md: {err}")),
    };
    #[cfg(unix)]
    let mode = {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o777
    };
    #[cfg(not(unix))]
    let mode = {
        let _ = meta;
        0o644
    };
    let raw = read_bounded_utf8(path, 256 * 1024, true)
        .map_err(|err| format!("Cannot read WORKFLOW.md: {err}"))?;
    Ok(Some((raw, mode)))
}

fn edit_repo(cwd: &Path) -> Result<(), String> {
    let root = repository_root(cwd)?;
    let path = root.join("WORKFLOW.md");
    loop {
        let local = read_local_workflow(&path)?;
        let (raw, mode) = local.as_ref().map_or_else(
            || {
                (
                    read_bundled_playbook("WORKFLOW.md").expect("bundled workflow"),
                    0o644,
                )
            },
            |(raw, mode)| (raw.as_str(), *mode),
        );
        let (fields, _) = parse_yaml_frontmatter(raw).map_err(|err| err.message)?;
        validate_workflow_config(&fields).map_err(|err| err.message)?;
        println!("Settings for this repo");
        for (index, setting) in REPO_SETTINGS.iter().enumerate() {
            let value = fields.get(setting.key).unwrap_or(&Value::Null);
            println!(
                "  {}) {:26} {}",
                index + 1,
                setting.label,
                setting.summary(value)
            );
        }
        println!("  0) Done");
        let choice = read_choice("  Choice [0]:", 0)?;
        if choice == 0 {
            return Ok(());
        }
        let setting = REPO_SETTINGS
            .get(choice - 1)
            .ok_or("Choose a listed menu number.")?;
        let current = fields.get(setting.key).unwrap_or(&Value::Null);
        if let Some(value) = setting.edit(current)? {
            let updated =
                replace_workflow_setting(raw, setting.key, &value).map_err(|err| err.message)?;
            if read_local_workflow(&path)? != local {
                return Err("WORKFLOW.md changed during editing. Open the menu again.".into());
            }
            write_atomic_private(&path, updated.as_bytes(), 0o755, mode)
                .map_err(|err| format!("Cannot save WORKFLOW.md: {err}"))?;
            println!(
                "Saved {}. These settings take effect after merge to the base branch.",
                redact_outbound(&path.to_string_lossy(), &[])
            );
        }
    }
}
