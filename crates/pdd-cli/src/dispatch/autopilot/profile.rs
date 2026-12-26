// Prompt: prompts/cli/pdd-cli.prompt.md

use crate::dispatch::RunCliOptions;
use pdd_setup::skills::parse_abs_env_path;
use std::collections::BTreeMap;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};

pub(in crate::dispatch) const PROFILE_ENV: &str = "PDD_AUTOPILOT_PROFILE";
pub(in crate::dispatch) const LOCAL_ONLY_ENV: &str = "PDD_AUTOPILOT_LOCAL_ONLY";
pub(in crate::dispatch) const INVALID_PROFILE_MESSAGE: &str =
    "Read a valid Autopilot profile from PDD_AUTOPILOT_PROFILE or ~/.config/pdd-autopilot/profile.md.";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::dispatch) enum ProfileMode {
    Observe,
    Auto,
}

impl ProfileMode {
    pub(in crate::dispatch) fn as_str(self) -> &'static str {
        match self {
            Self::Observe => "observe",
            Self::Auto => "auto",
        }
    }
}

#[derive(Clone, Debug)]
pub(in crate::dispatch) struct Profile {
    pub mode: ProfileMode,
    pub state_root: PathBuf,
    pub reviewer_cli: String,
    pub runner: String,
    pub draft_pr_only: bool,
    pub repo_aliases: BTreeMap<String, String>,
}

impl Profile {
    pub(in crate::dispatch) fn load(opts: &RunCliOptions<'_>) -> Result<Self, ()> {
        let home = parse_abs_env_path(opts.env, "HOME")
            .or_else(|| parse_abs_env_path(opts.env, "USERPROFILE"))
            .or_else(dirs::home_dir);
        let explicit = opts.env.get(PROFILE_ENV).filter(|path| !path.is_empty());
        let path = explicit.map(|path| opts.cwd.join(path)).or_else(|| {
            home.as_ref()
                .map(|home| home.join(".config/pdd-autopilot/profile.md"))
        });
        let text = match path.map(fs::read_to_string) {
            Some(Ok(text)) => text,
            Some(Err(err)) if explicit.is_none() && err.kind() == ErrorKind::NotFound => {
                String::new()
            }
            Some(Err(_)) => return Err(()),
            None => String::new(),
        };
        let (settings, repo_aliases) = parse_profile(&text)?;

        let mode = match settings.get("mode").map(String::as_str) {
            None | Some("observe") => ProfileMode::Observe,
            Some("auto") => ProfileMode::Auto,
            _ => return Err(()),
        };
        let runner = settings.get("runner").map_or("auto", String::as_str);
        if !matches!(runner, "auto" | "subagents" | "exec" | "herdr") {
            return Err(());
        }
        let reviewer_cli = settings.get("reviewer_cli").map_or("none", String::as_str);
        if !reviewer_cli.starts_with(|c: char| c.is_ascii_alphanumeric())
            || !reviewer_cli
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"._-".contains(&c))
        {
            return Err(());
        }
        let draft_pr_only = match settings.get("draft_pr_only").map(String::as_str) {
            None | Some("false") => false,
            Some("true") => true,
            _ => return Err(()),
        };
        let state_root = match settings.get("state_root") {
            Some(value) if Path::new(value).is_absolute() => PathBuf::from(value),
            Some(value) => home
                .as_ref()
                .ok_or(())?
                .join(value.strip_prefix("~/").ok_or(())?.trim_start_matches('/')),
            None => parse_abs_env_path(opts.env, "XDG_STATE_HOME")
                .or_else(|| home.as_ref().map(|home| home.join(".local/state")))
                .ok_or(())?
                .join("pdd-autopilot"),
        };
        Ok(Self {
            mode,
            state_root,
            reviewer_cli: reviewer_cli.to_owned(),
            runner: runner.to_owned(),
            draft_pr_only,
            repo_aliases,
        })
    }
}

type ParsedProfileMaps = (BTreeMap<String, String>, BTreeMap<String, String>);

fn parse_profile(text: &str) -> Result<ParsedProfileMaps, ()> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let has_frontmatter = text.lines().next().is_some_and(|line| line.trim() == "---");
    let lines = if has_frontmatter {
        extract_frontmatter(text).ok_or(())?
    } else {
        text.lines().collect()
    };
    let mut settings = BTreeMap::new();
    let mut repo_aliases = BTreeMap::new();
    let mut in_aliases = false;
    let mut aliases_indent: Option<usize> = None;

    for raw_line in lines {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let is_top_level = !raw_line.starts_with(' ') && !raw_line.starts_with('\t');
        if in_aliases && !is_top_level {
            let indent = raw_line.len() - raw_line.trim_start().len();
            if *aliases_indent.get_or_insert(indent) != indent {
                return Err(());
            }
            let (alias_raw, target_raw) = trimmed.split_once(':').ok_or(())?;
            let alias = decode_scalar(alias_raw.trim())?;
            let target = decode_scalar(strip_inline_comment(target_raw.trim()).trim())?;
            if alias.trim().is_empty()
                || target.trim().is_empty()
                || alias.contains('\0')
                || target.contains('\0')
                || repo_aliases.insert(alias, target).is_some()
            {
                return Err(());
            }
            continue;
        }
        in_aliases = false;
        aliases_indent = None;

        // Outside frontmatter, allow plain Markdown headings/paragraphs that are not key: value lines
        let Some((key_raw, value_raw)) = trimmed.split_once(':') else {
            if has_frontmatter {
                return Err(());
            }
            continue;
        };
        let key = key_raw.trim();
        if !has_frontmatter && (key.starts_with('#') || key.starts_with('-') || key.contains(' ')) {
            continue;
        }
        if key == "repo_aliases" {
            let rest = strip_inline_comment(value_raw.trim()).trim();
            if !(rest.is_empty() || rest == "{}") {
                return Err(());
            }
            if settings
                .insert("repo_aliases".to_string(), "{}".to_string())
                .is_some()
            {
                return Err(());
            }
            in_aliases = rest.is_empty();
            continue;
        }
        if matches!(
            key,
            "mode" | "state_root" | "reviewer_cli" | "runner" | "draft_pr_only"
        ) {
            let value = decode_scalar(strip_inline_comment(value_raw.trim()).trim())?;
            if value.contains('\0') || settings.insert(key.to_string(), value).is_some() {
                return Err(());
            }
        } else {
            // Reject unknown keys in profile!
            return Err(());
        }
    }
    Ok((settings, repo_aliases))
}

pub(super) fn strip_inline_comment(raw: &str) -> &str {
    let bytes = raw.as_bytes();
    let mut quote = None;
    let mut i = 0;
    while i < bytes.len() {
        match (quote, bytes[i]) {
            (Some(b'"'), b'\\') => i += 1,
            (Some(current), byte) if current == byte => quote = None,
            (None, byte @ (b'\'' | b'"')) => quote = Some(byte),
            (None, b'#') if i == 0 || bytes[i - 1].is_ascii_whitespace() => {
                return raw[..i].trim_end();
            }
            _ => {}
        }
        i += 1;
    }
    raw.trim_end()
}

pub(super) fn decode_scalar(value: &str) -> Result<String, ()> {
    match value.as_bytes().first() {
        Some(b'"') => serde_json::from_str::<String>(value).map_err(|_| ()),
        Some(b'\'') => value
            .strip_prefix('\'')
            .and_then(|value| value.strip_suffix('\''))
            .filter(|value| !value.replace("''", "").contains('\''))
            .map(|value| value.replace("''", "'"))
            .ok_or(()),
        _ => Ok(value.to_owned()),
    }
}

pub(super) fn extract_frontmatter(raw: &str) -> Option<Vec<&str>> {
    let clean = raw.strip_prefix('\u{feff}').unwrap_or(raw);
    let mut lines = clean.lines();
    let first = lines.next()?.trim_end_matches('\r').trim();
    if first != "---" {
        return None;
    }
    let mut body = Vec::new();
    for line in lines {
        let trimmed = line.trim_end_matches('\r').trim();
        if trimmed == "---" || trimmed == "..." {
            return Some(body);
        }
        body.push(line.trim_end_matches('\r'));
    }
    None
}
