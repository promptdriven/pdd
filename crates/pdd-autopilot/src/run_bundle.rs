// Prompt: prompts/autopilot/rust-run-bundle.prompt.md

use crate::redaction::{redact_json_line, redact_outbound, register_env_secrets};
use pdd_infra::fs_safe::{
    assert_safe_private_dir, open_options_mode, open_options_nofollow, read_safe_utf8,
    write_atomic_private,
};
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Component, Path, PathBuf};

pub(crate) const MAX_OUTPUT_BYTES: usize = 8 * 1024 * 1024;

pub struct RunBundle {
    dir: PathBuf,
    no_pr: bool,
}

impl RunBundle {
    pub fn create(env: &BTreeMap<String, String>, repo: &str, no_pr: bool) -> Result<Self, String> {
        register_env_secrets(env, &[]);
        let env_path = |name: &str| {
            env.get(name)
                .map(|s| s.trim())
                .filter(|s| !s.is_empty() && !s.chars().any(char::is_control))
                .map(PathBuf::from)
        };
        let cache = || {
            env_path("XDG_CACHE_HOME")
                .filter(|p| p.is_absolute())
                .unwrap_or_else(|| {
                    env_path("HOME")
                        .or_else(dirs::home_dir)
                        .unwrap_or_else(|| PathBuf::from("."))
                        .join(".cache")
                })
                .join("pdd/runs")
        };
        let slug: String = repo
            .to_ascii_lowercase()
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || matches!(c, '.' | '-' | '_') {
                    c
                } else {
                    '-'
                }
            })
            .collect();
        let slug = slug.trim_matches(|c| c == '.' || c == '-');
        let root = env_path("PDD_AUTOPILOT_RUNS_DIR").unwrap_or_else(cache);
        let dir = root
            .join(if slug.is_empty() { "local-repo" } else { slug })
            .join(uuid::Uuid::new_v4().simple().to_string());
        let dir = assert_safe_private_dir(&dir, true, None, "Autopilot run")?;
        Ok(Self { dir, no_pr })
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn no_pr(&self) -> bool {
        self.no_pr
    }

    fn target(&self, relative: &str) -> Result<PathBuf, String> {
        let path = Path::new(relative);
        if relative.is_empty()
            || path
                .components()
                .any(|part| !matches!(part, Component::Normal(_)))
            || relative.chars().any(char::is_control)
        {
            return Err("Invalid relative run artifact path".into());
        }
        let mut target = self.dir.clone();
        for part in path.components() {
            target.push(part);
            match fs::symlink_metadata(&target) {
                Ok(meta) if meta.file_type().is_symlink() => {
                    return Err("Run artifact path contains a symlink".into())
                }
                Ok(_) => {}
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
                Err(err) => return Err(err.to_string()),
            }
        }
        Ok(target)
    }

    pub fn stage_paths(&self, stage: &str) -> Result<PathBuf, String> {
        let relative = stage_relative(stage, "input.json")?;
        let target = self.target(&relative)?;
        assert_safe_private_dir(
            target.parent().ok_or("Stage path has no parent")?,
            true,
            None,
            "Autopilot stage",
        )
    }

    pub fn write_text(&self, relative: &str, text: &str) -> Result<(), String> {
        write_atomic_private(
            &self.target(relative)?,
            redact_outbound(text, &[]).as_bytes(),
            0o700,
            0o600,
        )
    }

    pub fn write_json(&self, relative: &str, value: &Value) -> Result<(), String> {
        let safe: Value =
            serde_json::from_str(&redact_json_line(value, &[])).map_err(|e| e.to_string())?;
        let content = serde_json::to_string_pretty(&safe).map_err(|e| e.to_string())?;
        write_atomic_private(
            &self.target(relative)?,
            format!("{content}\n").as_bytes(),
            0o700,
            0o600,
        )
    }

    pub fn read_stage_out(&self, stage: &str) -> Option<Value> {
        let relative = stage_relative(stage, "out.json").ok()?;
        let raw = read_safe_utf8(&self.dir, &relative, MAX_OUTPUT_BYTES)?;
        let value = parse_output_object(&raw)?;
        serde_json::from_str(&redact_json_line(&value, &[])).ok()
    }

    fn append(&self, file: &str, mut record: Map<String, Value>) -> Result<(), String> {
        record.insert("at".into(), Value::String(chrono::Utc::now().to_rfc3339()));
        let row = redact_json_line(&Value::Object(record), &[]);
        let path = self.target(file)?;
        if let Ok(meta) = fs::symlink_metadata(&path) {
            if !meta.is_file() {
                return Err("Run log must be a regular file".into());
            }
        }
        let mut options = OpenOptions::new();
        options.create(true).append(true);
        open_options_mode(&mut options, 0o600);
        open_options_nofollow(&mut options);
        let mut log = options.open(path).map_err(|e| e.to_string())?;
        log.write_all(format!("{row}\n").as_bytes())
            .map_err(|e| e.to_string())
    }

    pub fn append_event(&self, event: Map<String, Value>) -> Result<(), String> {
        self.append("events.jsonl", event)
    }

    pub fn record_would_be_write(&self, mut action: Map<String, Value>) -> Result<(), String> {
        if !self.no_pr {
            return Ok(());
        }
        action.insert("intercepted".into(), Value::Bool(true));
        self.append("would-be-github-writes.jsonl", action)
    }
}

pub(crate) fn stage_relative(stage: &str, file: &str) -> Result<String, String> {
    if stage.is_empty()
        || !stage
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'))
    {
        return Err("Invalid stage name for run bundle".into());
    }
    Ok(format!("stages/{stage}/{file}"))
}

pub(crate) fn parse_output_object(raw: &str) -> Option<Value> {
    serde_json::from_str::<Map<String, Value>>(raw)
        .ok()
        .map(Value::Object)
}
