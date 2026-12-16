// Prompt: prompts/cli/agent-adapters.prompt.md

//! Pure read-only AI CLI invocation helpers (`pdd lint --ai`):
//! provider normalization, secret-scrubbed env construction, sandboxed CLI args,
//! and balanced JSON object extraction.

use regex::Regex;
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::OnceLock;

pub const READONLY_PROVIDERS: &[&str] = &["codex", "claude", "gemini", "agy"];
pub const CODEX_DISABLED_FEATURES: &[&str] = &[
    "hooks",
    "plugins",
    "apps",
    "browser_use",
    "browser_use_external",
    "browser_use_full_cdp_access",
    "computer_use",
    "multi_agent",
    "multi_agent_v2",
    "shell_tool",
    "unified_exec",
    "code_mode",
    "code_mode_host",
];

fn stripped_env_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:GH_.*|GITHUB_(?:.*TOKEN.*|PAT|APP_.*)|PDD_.*TOKEN.*|NPM_TOKEN|NODE_AUTH_TOKEN|HF_TOKEN|SLACK_.*TOKEN.*|AWS_SECRET.*|AWS_SESSION_TOKEN|AWS_ACCESS_KEY_ID|OPENAI_API_KEY|AZURE_OPENAI_API_KEY|CODEX_API_KEY|ANTHROPIC_API_KEY|ANTHROPIC_AUTH_TOKEN|GOOGLE_APPLICATION_CREDENTIALS|SSH_AUTH_SOCK|DATABASE_PASSWORD|PDD_AUTOPILOT_CONTEXT|PDD_AGENT_SESSION|HERDR_.*|CLAUDECODE|CLAUDE_CODE_.*|CLAUDE_PID|CODEX_THREAD_ID|CODEX_SANDBOX.*|GEMINI_CLI_SESSION.*|AGY_SESSION.*|BASH_ENV)$").expect("re")
    })
}

fn gemini_key_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^(?:GEMINI_API_KEY|GOOGLE_API_KEY)$").expect("re"))
}

pub fn normalize_readonly_provider(provider: &str) -> Result<&'static str, String> {
    let low = provider.trim().to_ascii_lowercase();
    match low.as_str() {
        "" | "codex" => Ok("codex"),
        "claude" => Ok("claude"),
        "gemini" => Ok("gemini"),
        "agy" => Ok("agy"),
        _ => Err(format!(
            "Unsupported read-only agent provider \"{provider}\". Choose one of: {}.",
            READONLY_PROVIDERS.join(", ")
        )),
    }
}

pub fn scrub_readonly_env(
    env: &BTreeMap<String, String>,
    provider: &str,
) -> BTreeMap<String, String> {
    let keep_gemini = provider.eq_ignore_ascii_case("gemini");
    let mut out = BTreeMap::new();
    for (k, v) in env {
        if stripped_env_re().is_match(k) {
            continue;
        }
        if !keep_gemini && gemini_key_re().is_match(k) {
            continue;
        }
        out.insert(k.clone(), v.clone());
    }
    out
}

pub fn build_readonly_agent_args(
    provider: &str,
    model: Option<&str>,
    disable_tools: bool,
    output_file: Option<&Path>,
    admin_policy: Option<&Path>,
) -> Result<(String, Vec<String>), String> {
    let kind = normalize_readonly_provider(provider)?;
    if let Some(m) = model.filter(|s| !s.is_empty()) {
        if m != m.trim()
            || m.starts_with('-')
            || m.chars().any(|c| (c as u32) <= 0x1f || (c as u32) == 0x7f)
        {
            return Err(
                "Invalid model name: must be nonblank without control characters or a leading dash."
                    .to_string(),
            );
        }
    }
    let clean_model = model.filter(|s| !s.is_empty());

    let args = match kind {
        "codex" => {
            let mut a = vec![
                "exec".to_string(),
                "--sandbox".to_string(),
                "read-only".to_string(),
                "--skip-git-repo-check".to_string(),
                "--ephemeral".to_string(),
                "--color".to_string(),
                "never".to_string(),
                "--ignore-rules".to_string(),
                "-c".to_string(),
                "approval_policy=\"never\"".to_string(),
                "-c".to_string(),
                "web_search=\"disabled\"".to_string(),
                "-c".to_string(),
                "mcp_servers={}".to_string(),
            ];
            for feat in CODEX_DISABLED_FEATURES {
                a.push("-c".to_string());
                a.push(format!("features.{feat}=false"));
            }
            if let Some(m) = clean_model {
                a.push("--model".to_string());
                a.push(m.to_string());
            }
            if let Some(of) = output_file {
                a.push("--output-last-message".to_string());
                a.push(of.to_string_lossy().into_owned());
            }
            a.push("--".to_string());
            a.push("-".to_string());
            a
        }
        "claude" => {
            let mut a = vec![
                "-p".to_string(),
                "--safe-mode".to_string(),
                "--permission-mode".to_string(),
                "plan".to_string(),
                "--tools".to_string(),
                if disable_tools {
                    String::new()
                } else {
                    "Read,Glob,Grep".to_string()
                },
                "--permission-prompts".to_string(),
                "none".to_string(),
                "--strict-mcp-config".to_string(),
                "--no-chrome".to_string(),
                "--no-session-persistence".to_string(),
                "--output-format".to_string(),
                "json".to_string(),
            ];
            if let Some(m) = clean_model {
                a.push("--model".to_string());
                a.push(m.to_string());
            }
            a
        }
        "gemini" => {
            let mut a = vec![
                "-p".to_string(),
                String::new(),
                "--output-format".to_string(),
                "json".to_string(),
                "--sandbox".to_string(),
                "--approval-mode".to_string(),
                "plan".to_string(),
                "--extensions".to_string(),
                "none".to_string(),
                "--allowed-mcp-server-names".to_string(),
                "pdd-disabled-none".to_string(),
            ];
            if let Some(pol) = admin_policy {
                a.push("--admin-policy".to_string());
                a.push(pol.to_string_lossy().into_owned());
            }
            if let Some(m) = clean_model {
                a.push("--model".to_string());
                a.push(m.to_string());
            }
            a
        }
        _ => {
            let mut a = vec![
                "--input-format".to_string(),
                "stream-json".to_string(),
                "--output-format".to_string(),
                "stream-json".to_string(),
                "--mode".to_string(),
                "plan".to_string(),
                "--sandbox".to_string(),
                "--disable-slash-commands".to_string(),
                "--settings".to_string(),
                r#"{"permissions":{"deny":["mcp(*)","write_file(*)","command(*)"]}}"#.to_string(),
            ];
            if let Some(m) = clean_model {
                a.push("--model".to_string());
                a.push(m.to_string());
            }
            // Print consumes its next argument. Send the only user event through stdin.
            a.extend(["--print".to_string(), String::new()]);
            a
        }
    };
    Ok((kind.to_string(), args))
}

fn collect_fenced_blocks(text: &str) -> Vec<String> {
    let mut blocks = Vec::new();
    let mut pos = 0usize;
    while pos < text.len() && blocks.len() < 16 {
        let Some(open_rel) = text[pos..].find("```") else {
            break;
        };
        let mut body_start = pos + open_rel + 3;
        if text[body_start..]
            .get(..4)
            .is_some_and(|s| s.eq_ignore_ascii_case("json"))
        {
            body_start += 4;
        }
        while body_start < text.len()
            && matches!(text.as_bytes()[body_start], b' ' | b'\t' | b'\r' | b'\n')
        {
            body_start += 1;
        }
        let Some(close_rel) = text[body_start..].find("```") else {
            break;
        };
        blocks.push(text[body_start..body_start + close_rel].trim().to_string());
        pos = body_start + close_rel + 3;
    }
    blocks
}

fn scan_balanced_json_objects(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start: Option<usize> = None;
    let mut in_str = false;
    let mut esc = false;
    for (i, ch) in text.char_indices() {
        if out.len() >= 16 {
            break;
        }
        if in_str {
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        if ch == '"' {
            if depth > 0 {
                in_str = true;
            }
            continue;
        }
        if ch == '{' {
            if depth == 0 {
                start = Some(i);
            }
            depth += 1;
        } else if ch == '}' && depth > 0 {
            depth -= 1;
            if depth == 0 {
                if let Some(s) = start.take() {
                    out.push(text[s..=i].to_string());
                }
            }
        }
    }
    out
}

pub fn extract_json_object<F>(raw_text: &str, accept: F) -> Option<Map<String, Value>>
where
    F: Fn(&Map<String, Value>) -> bool,
{
    let trimmed = raw_text.trim();
    if trimmed.is_empty() {
        return None;
    }
    let mut candidates = collect_fenced_blocks(trimmed);
    candidates.push(trimmed.to_string());
    candidates.extend(scan_balanced_json_objects(trimmed));
    if let (Some(f), Some(l)) = (trimmed.find('{'), trimmed.rfind('}')) {
        if l > f {
            candidates.push(trimmed[f..=l].to_string());
        }
    }

    for cand in candidates {
        let Ok(Value::Object(obj)) = serde_json::from_str::<Value>(&cand) else {
            continue;
        };
        if accept(&obj) {
            return Some(obj);
        }
        for key in [
            "structured_output",
            "output",
            "result",
            "response",
            "text",
            "message",
        ] {
            if let Some(val) = obj.get(key) {
                if let Some(inner) = val.as_object() {
                    if accept(inner) {
                        return Some(inner.clone());
                    }
                }
                if let Some(s) = val.as_str().filter(|s| !s.trim().is_empty()) {
                    if let Ok(Value::Object(inner)) = serde_json::from_str::<Value>(s.trim()) {
                        if accept(&inner) {
                            return Some(inner);
                        }
                    }
                    for sub in scan_balanced_json_objects(s) {
                        if let Ok(Value::Object(inner)) = serde_json::from_str::<Value>(&sub) {
                            if accept(&inner) {
                                return Some(inner);
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn audit_agy_print_mode() {
        let (bin, args) =
            build_readonly_agent_args("agy", Some("example"), false, None, None).unwrap();
        assert_eq!(bin, "agy");
        assert_eq!(
            args,
            [
                "--input-format",
                "stream-json",
                "--output-format",
                "stream-json",
                "--mode",
                "plan",
                "--sandbox",
                "--disable-slash-commands",
                "--settings",
                r#"{"permissions":{"deny":["mcp(*)","write_file(*)","command(*)"]}}"#,
                "--model",
                "example",
                "--print",
                ""
            ]
        );
    }

    #[test]
    #[ignore = "requires the installed Antigravity CLI"]
    fn agy_help_supports_review_flags() {
        let (bin, args) = build_readonly_agent_args("agy", None, false, None, None).unwrap();
        let output = std::process::Command::new(bin)
            .arg("--help")
            .output()
            .unwrap();
        assert!(output.status.success());
        let help = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        for flag in args.iter().filter(|arg| arg.starts_with("--")) {
            assert!(
                help.lines()
                    .any(|line| line.split_whitespace().next() == Some(flag.as_str())),
                "missing {flag}"
            );
        }
        assert!(help.contains("stream-json"));
    }
}
