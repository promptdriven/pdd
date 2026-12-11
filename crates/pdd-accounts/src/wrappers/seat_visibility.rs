// Prompt: prompts/cli/codex-seat-visibility.prompt.md

//! Pure, deterministic seat-visibility logic for `pdd-codex` and `pdd accounts status`
//! matching `src/accounts/codex-seat-visibility.mjs` (PR #3717).

use serde::Serialize;
use serde_json::Value;

const GLOBAL_VALUE_FLAGS: &[&str] = &[
    "-c",
    "--config",
    "--enable",
    "--disable",
    "--remote",
    "--remote-auth-token-env",
    "-i",
    "--image",
    "-m",
    "--model",
    "--local-provider",
    "-p",
    "--profile",
    "-s",
    "--sandbox",
    "-C",
    "--cd",
    "--add-dir",
    "-a",
    "--ask-for-approval",
    "--color",
];

const MACHINE_BOOL_FLAGS: &[&str] = &["--json", "--experimental-json", "--quiet", "-q"];

const MACHINE_VALUE_FLAGS: &[&str] = &["-o", "--output-last-message", "--output-schema"];

const FORMAT_VALUE_FLAGS: &[&str] = &["--format", "--output-format"];

const NON_INTERACTIVE_SUBCOMMANDS: &[&str] = &[
    "exec",
    "e",
    "review",
    "app-server",
    "mcp-server",
    "exec-server",
    "login",
    "logout",
    "mcp",
    "features",
    "apply",
    "a",
    "archive",
    "unarchive",
    "delete",
    "migrate-rollouts",
    "migrate-nfs-db",
    "completion",
    "help",
    "cloud",
    "doctor",
    "update",
    "sandbox",
    "debug",
    "queue",
];

/// Strip ANSI CSI escape sequences and ASCII control characters, collapsing whitespace into
/// single spaces so untrusted labels/logins can never inject terminal escapes or extra lines.
pub fn sanitize_inline_text(value: Option<&str>) -> String {
    let Some(raw) = value else {
        return String::new();
    };
    let chars: Vec<char> = raw.chars().collect();
    let mut out = String::with_capacity(raw.len());
    let mut i = 0;
    while i < chars.len() {
        let code = chars[i] as u32;
        if code == 0x1b && chars.get(i + 1).is_some_and(|&c| c as u32 == 0x5b) {
            i += 2;
            while i < chars.len() {
                let c = chars[i] as u32;
                i += 1;
                if (0x40..=0x7e).contains(&c) {
                    break;
                }
            }
            continue;
        }
        if code < 0x20 || code == 0x7f {
            out.push(' ');
        } else {
            out.push(chars[i]);
        }
        i += 1;
    }
    let mut collapsed = String::with_capacity(out.len());
    let mut in_space = false;
    for ch in out.trim().chars() {
        if ch.is_whitespace() {
            if !in_space {
                collapsed.push(' ');
                in_space = true;
            }
        } else {
            collapsed.push(ch);
            in_space = false;
        }
    }
    collapsed
}

fn trimmed_or_none(value: Option<&str>) -> Option<String> {
    value
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(String::from)
}

fn resolve_access_type_from_json(source: &Value) -> &'static str {
    let Some(obj) = source.as_object() else {
        return "unknown";
    };
    let explicit = obj
        .get("accessType")
        .or_else(|| obj.get("access_type"))
        .and_then(Value::as_str);
    if explicit == Some("owner") {
        return "owner";
    }
    if explicit == Some("shared") {
        return "shared";
    }
    let is_owner = obj
        .get("isOwner")
        .or_else(|| obj.get("is_owner"))
        .and_then(Value::as_bool);
    if let Some(owner) = is_owner {
        return if owner { "owner" } else { "shared" };
    }
    if let Some(shared) = obj.get("shared").and_then(Value::as_bool) {
        return if shared { "shared" } else { "owner" };
    }
    "unknown"
}

fn resolve_access_type_from_meta(meta: &CodexSeatMeta) -> &'static str {
    if let Some(explicit) = meta.access_type.as_deref() {
        if explicit == "owner" {
            return "owner";
        }
        if explicit == "shared" {
            return "shared";
        }
    }
    if let Some(owner) = meta.is_owner {
        return if owner { "owner" } else { "shared" };
    }
    if let Some(shared) = meta.shared {
        return if shared { "shared" } else { "owner" };
    }
    "unknown"
}

struct NoticeArgInspection<'a> {
    first_positional: Option<&'a str>,
    has_machine_flag: bool,
}

fn inspect_codex_notice_args(codex_args: &[String]) -> NoticeArgInspection<'_> {
    let mut first_positional: Option<&str> = None;
    let mut has_machine_flag = false;
    let mut i = 0;

    while i < codex_args.len() {
        let token = codex_args[i].as_str();
        if token == "--" {
            break;
        }
        if token.starts_with('-') {
            if let Some((flag, val)) = token.split_once('=') {
                if MACHINE_VALUE_FLAGS.contains(&flag)
                    || (FORMAT_VALUE_FLAGS.contains(&flag)
                        && val.trim().eq_ignore_ascii_case("json"))
                {
                    has_machine_flag = true;
                }
                i += 1;
                continue;
            }
        }
        if MACHINE_BOOL_FLAGS.contains(&token) {
            has_machine_flag = true;
            i += 1;
            continue;
        }
        if MACHINE_VALUE_FLAGS.contains(&token) {
            has_machine_flag = true;
            i += 2;
            continue;
        }
        if FORMAT_VALUE_FLAGS.contains(&token) {
            if let Some(next_val) = codex_args.get(i + 1) {
                if next_val.trim().eq_ignore_ascii_case("json") {
                    has_machine_flag = true;
                }
            }
            i += 2;
            continue;
        }
        if GLOBAL_VALUE_FLAGS.contains(&token) {
            i += 2;
            continue;
        }
        if token.starts_with('-') {
            i += 1;
            continue;
        }
        if first_positional.is_none() {
            first_positional = Some(token);
        }
        i += 1;
    }

    NoticeArgInspection {
        first_positional,
        has_machine_flag,
    }
}

/// Active seat metadata supplied to `resolve_codex_seat_notice`.
#[derive(Debug, Clone, Default)]
pub struct CodexSeatMeta {
    pub label: Option<String>,
    pub account_id: Option<String>,
    pub pinned: bool,
    pub auto_rotate: Option<bool>,
    pub is_owner: Option<bool>,
    pub shared: Option<bool>,
    pub access_type: Option<String>,
    pub owner_login: Option<String>,
}

/// Inputs to `resolve_codex_seat_notice`.
pub struct CodexSeatNoticeInput<'a> {
    pub codex_args: &'a [String],
    pub is_interactive_tty: bool,
    pub seat: Option<&'a CodexSeatMeta>,
}

/// Pure decision returned by `resolve_codex_seat_notice`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodexSeatNotice {
    should_print: bool,
    reason: &'static str,
    notice: Option<String>,
}

impl CodexSeatNotice {
    pub fn should_print(&self) -> bool {
        self.should_print
    }

    pub fn reason(&self) -> &'static str {
        self.reason
    }

    pub fn notice(&self) -> Option<&str> {
        self.notice.as_deref()
    }
}

fn format_seat_notice_line(seat: Option<&CodexSeatMeta>) -> String {
    let default_meta = CodexSeatMeta::default();
    let src = seat.unwrap_or(&default_meta);
    let clean_label = sanitize_inline_text(src.label.as_deref());
    let clean_account_id = sanitize_inline_text(src.account_id.as_deref());
    let seat_label = if !clean_label.is_empty() {
        clean_label
    } else if !clean_account_id.is_empty() {
        clean_account_id
    } else {
        "unknown".to_string()
    };

    let pinned = src.pinned;
    let auto_rotate = src.auto_rotate.unwrap_or(!pinned);
    let access_type = resolve_access_type_from_meta(src);
    let owner_login = {
        let s = sanitize_inline_text(src.owner_login.as_deref());
        if s.is_empty() {
            None
        } else {
            Some(s)
        }
    };

    let access_part = match access_type {
        "owner" => Some("owner".to_string()),
        "shared" => Some(match owner_login {
            Some(ref login) => format!("shared by {login}"),
            None => "shared".to_string(),
        }),
        _ => None,
    };
    let rotate_part = if auto_rotate {
        "auto-rotate on"
    } else {
        "auto-rotate off"
    };
    let details = match access_part {
        Some(ap) => format!("{ap}, {rotate_part}"),
        None => rotate_part.to_string(),
    };
    if pinned {
        format!("pdd-codex: pinned to \"{seat_label}\" ({details})")
    } else {
        format!("pdd-codex: using PDD Cloud seat \"{seat_label}\" ({details})")
    }
}

/// Decide whether `pdd-codex` should emit a single-line active-seat notice to `stderr`.
pub fn resolve_codex_seat_notice(input: &CodexSeatNoticeInput<'_>) -> CodexSeatNotice {
    if !input.is_interactive_tty {
        return CodexSeatNotice {
            should_print: false,
            reason: "non_interactive_tty",
            notice: None,
        };
    }
    let inspected = inspect_codex_notice_args(input.codex_args);
    if let Some(pos) = inspected.first_positional {
        if NON_INTERACTIVE_SUBCOMMANDS.contains(&pos) {
            return CodexSeatNotice {
                should_print: false,
                reason: "non_interactive_subcommand",
                notice: None,
            };
        }
    }
    if inspected.has_machine_flag {
        return CodexSeatNotice {
            should_print: false,
            reason: "machine_output_flag",
            notice: None,
        };
    }
    CodexSeatNotice {
        should_print: true,
        reason: "interactive",
        notice: Some(format_seat_notice_line(input.seat)),
    }
}

/// Strict 10-field whitelisted runtime lease entry in `codex_runtime.leases`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CodexRuntimeLease {
    mode: String,
    lease_id: Option<String>,
    account_id: Option<String>,
    label: String,
    access_type: String,
    owner_login: Option<String>,
    auto_rotate: bool,
    pinned: bool,
    live_sessions: u64,
    expires_at: Option<String>,
}

impl CodexRuntimeLease {
    pub fn mode(&self) -> &str {
        &self.mode
    }

    pub fn lease_id(&self) -> Option<&str> {
        self.lease_id.as_deref()
    }

    pub fn account_id(&self) -> Option<&str> {
        self.account_id.as_deref()
    }

    pub fn label(&self) -> &str {
        &self.label
    }

    pub fn access_type(&self) -> &str {
        &self.access_type
    }

    pub fn owner_login(&self) -> Option<&str> {
        self.owner_login.as_deref()
    }

    pub fn auto_rotate(&self) -> bool {
        self.auto_rotate
    }

    pub fn pinned(&self) -> bool {
        self.pinned
    }

    pub fn live_sessions(&self) -> u64 {
        self.live_sessions
    }

    pub fn expires_at(&self) -> Option<&str> {
        self.expires_at.as_deref()
    }
}

/// Exact 10-field `codex_runtime` object embedded in `pdd accounts status --json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CodexRuntimeSummary {
    active: bool,
    live_sessions: u64,
    label: Option<String>,
    account_id: Option<String>,
    access_type: Option<String>,
    owner_login: Option<String>,
    auto_rotate: Option<bool>,
    pinned: Option<bool>,
    expires_at: Option<String>,
    leases: Vec<CodexRuntimeLease>,
}

impl CodexRuntimeSummary {
    pub fn active(&self) -> bool {
        self.active
    }

    pub fn live_sessions(&self) -> u64 {
        self.live_sessions
    }

    pub fn label(&self) -> Option<&str> {
        self.label.as_deref()
    }

    pub fn account_id(&self) -> Option<&str> {
        self.account_id.as_deref()
    }

    pub fn access_type(&self) -> Option<&str> {
        self.access_type.as_deref()
    }

    pub fn owner_login(&self) -> Option<&str> {
        self.owner_login.as_deref()
    }

    pub fn auto_rotate(&self) -> Option<bool> {
        self.auto_rotate
    }

    pub fn pinned(&self) -> Option<bool> {
        self.pinned
    }

    pub fn expires_at(&self) -> Option<&str> {
        self.expires_at.as_deref()
    }

    pub fn leases(&self) -> &[CodexRuntimeLease] {
        &self.leases
    }
}

/// Output of `summarize_codex_runtime_status`: JSON summary plus aligned text lines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodexRuntimeStatusSummary {
    codex_runtime: CodexRuntimeSummary,
    lines: Vec<String>,
}

impl CodexRuntimeStatusSummary {
    pub fn codex_runtime(&self) -> &CodexRuntimeSummary {
        &self.codex_runtime
    }

    pub fn lines(&self) -> &[String] {
        &self.lines
    }
}

fn parse_positive_integer_sessions(val: Option<&Value>) -> Option<u64> {
    let v = val?;
    if let Some(u) = v.as_u64() {
        return (u >= 1).then_some(u);
    }
    if let Some(i) = v.as_i64() {
        return (i >= 1).then_some(i as u64);
    }
    if let Some(f) = v.as_f64() {
        if f.is_finite() && f >= 1.0 && f.fract() == 0.0 && f <= (u64::MAX as f64) {
            return Some(f as u64);
        }
    }
    None
}

fn find_matching_account<'a>(entry: &Value, codex_accounts: &[&'a Value]) -> Option<&'a Value> {
    let entry_account_id = trimmed_or_none(entry.get("account_id").and_then(Value::as_str));
    if let Some(ref eid) = entry_account_id {
        if let Some(by_id) = codex_accounts.iter().find(|acc| {
            trimmed_or_none(acc.get("account_id").and_then(Value::as_str)).as_deref()
                == Some(eid.as_str())
        }) {
            return Some(*by_id);
        }
    }
    let entry_label = trimmed_or_none(entry.get("label").and_then(Value::as_str));
    if let Some(ref elbl) = entry_label {
        if let Some(by_label) = codex_accounts.iter().find(|acc| {
            if trimmed_or_none(acc.get("label").and_then(Value::as_str)).as_deref()
                != Some(elbl.as_str())
            {
                return false;
            }
            let acc_id = trimmed_or_none(acc.get("account_id").and_then(Value::as_str));
            match (&entry_account_id, &acc_id) {
                (Some(e), Some(a)) => e == a,
                _ => true,
            }
        }) {
            return Some(*by_label);
        }
    }
    None
}

fn format_runtime_access_display(lease: &CodexRuntimeLease) -> String {
    match lease.access_type.as_str() {
        "owner" => match lease.owner_login.as_deref() {
            Some(login) => format!("owner ({login})"),
            None => "owner".to_string(),
        },
        "shared" => match lease.owner_login.as_deref() {
            Some(login) => format!("shared ({login})"),
            None => "shared".to_string(),
        },
        _ => "access: unknown".to_string(),
    }
}

fn format_runtime_status_lines(leases: &[CodexRuntimeLease]) -> Vec<String> {
    if leases.is_empty() {
        return Vec::new();
    }
    let rows: Vec<([String; 4], bool)> = leases
        .iter()
        .map(|lease| {
            let sess_col = if lease.live_sessions == 1 {
                "1 live session".to_string()
            } else {
                format!("{} live sessions", lease.live_sessions)
            };
            (
                [
                    lease.label.clone(),
                    format_runtime_access_display(lease),
                    if lease.auto_rotate {
                        "auto-rotate: on".to_string()
                    } else {
                        "auto-rotate: off".to_string()
                    },
                    sess_col,
                ],
                lease.pinned,
            )
        })
        .collect();

    let mut widths = [0usize; 4];
    for col in 0..4 {
        for (cols, _) in &rows {
            widths[col] = widths[col].max(cols[col].chars().count());
        }
    }

    rows.into_iter()
        .map(|(cols, pinned)| {
            let mut parts: Vec<String> = cols
                .iter()
                .enumerate()
                .map(|(idx, val)| format!("{val:<w$}", w = widths[idx]))
                .collect();
            if pinned {
                parts.push("[pinned]".to_string());
            }
            format!("  {}", parts.join("  ")).trim_end().to_string()
        })
        .collect()
}

/// Summarize live `pdd-codex` runtime lease snapshots into the exact `codex_runtime` JSON
/// schema and aligned text lines for `pdd accounts status`.
pub fn summarize_codex_runtime_status(
    runtime_leases: &[Value],
    accounts: &[Value],
    cached_active_codex: Option<&Value>,
) -> CodexRuntimeStatusSummary {
    let codex_accounts: Vec<&Value> = accounts
        .iter()
        .filter(|acc| {
            acc.is_object()
                && match acc.get("provider") {
                    None | Some(Value::Null) => true,
                    Some(v) => v.as_str() == Some("codex"),
                }
        })
        .collect();

    let cached = cached_active_codex.filter(|v| v.is_object());
    let cached_account_id =
        cached.and_then(|c| trimmed_or_none(c.get("account_id").and_then(Value::as_str)));

    let mut normalized: Vec<CodexRuntimeLease> = Vec::new();
    for entry in runtime_leases {
        if !entry.is_object() {
            continue;
        }
        let Some(live_sessions) = parse_positive_integer_sessions(entry.get("live_sessions"))
        else {
            continue;
        };

        let raw_lease_id = trimmed_or_none(entry.get("lease_id").and_then(Value::as_str));
        let raw_account_id = trimmed_or_none(entry.get("account_id").and_then(Value::as_str));
        let raw_label = sanitize_inline_text(entry.get("label").and_then(Value::as_str));
        if raw_lease_id.is_none() && raw_account_id.is_none() && raw_label.is_empty() {
            continue;
        }

        let matched_account = find_matching_account(entry, &codex_accounts);
        let account_id = raw_account_id.or_else(|| {
            matched_account
                .and_then(|m| trimmed_or_none(m.get("account_id").and_then(Value::as_str)))
        });
        let cached_match = match (&account_id, &cached_account_id) {
            (Some(a), Some(c)) if a == c => cached,
            _ => None,
        };

        let pinned = entry.get("pinned").and_then(Value::as_bool) == Some(true)
            || entry.get("mode").and_then(Value::as_str) == Some("pinned");
        let mode = if pinned { "pinned" } else { "shared" }.to_string();
        let auto_rotate = entry
            .get("auto_rotate")
            .and_then(Value::as_bool)
            .unwrap_or(!pinned);

        let label = if !raw_label.is_empty() {
            raw_label
        } else {
            let from_matched = matched_account
                .map(|m| sanitize_inline_text(m.get("label").and_then(Value::as_str)))
                .unwrap_or_default();
            if !from_matched.is_empty() {
                from_matched
            } else {
                let from_cached = cached_match
                    .map(|c| sanitize_inline_text(c.get("label").and_then(Value::as_str)))
                    .unwrap_or_default();
                if !from_cached.is_empty() {
                    from_cached
                } else {
                    let from_id = sanitize_inline_text(account_id.as_deref());
                    if !from_id.is_empty() {
                        from_id
                    } else {
                        "unknown".to_string()
                    }
                }
            }
        };

        let mut access_type = resolve_access_type_from_json(entry);
        if access_type == "unknown" {
            if let Some(m) = matched_account {
                access_type = resolve_access_type_from_json(m);
            }
        }
        if access_type == "unknown" {
            if let Some(c) = cached_match {
                access_type = resolve_access_type_from_json(c);
            }
        }

        let owner_login = {
            let from_entry = sanitize_inline_text(entry.get("owner_login").and_then(Value::as_str));
            if !from_entry.is_empty() {
                Some(from_entry)
            } else {
                let from_matched = matched_account
                    .map(|m| sanitize_inline_text(m.get("owner_login").and_then(Value::as_str)))
                    .unwrap_or_default();
                if !from_matched.is_empty() {
                    Some(from_matched)
                } else {
                    let from_cached = cached_match
                        .map(|c| sanitize_inline_text(c.get("owner_login").and_then(Value::as_str)))
                        .unwrap_or_default();
                    if !from_cached.is_empty() {
                        Some(from_cached)
                    } else {
                        None
                    }
                }
            }
        };

        let expires_at = trimmed_or_none(entry.get("expires_at").and_then(Value::as_str));

        normalized.push(CodexRuntimeLease {
            mode,
            lease_id: raw_lease_id,
            account_id,
            label,
            access_type: access_type.to_string(),
            owner_login,
            auto_rotate,
            pinned,
            live_sessions,
            expires_at,
        });
    }

    normalized.sort_by(|a, b| {
        let mode_ord = (a.mode != "shared").cmp(&(b.mode != "shared"));
        if mode_ord != std::cmp::Ordering::Equal {
            return mode_ord;
        }
        let label_ord = a.label.to_lowercase().cmp(&b.label.to_lowercase());
        if label_ord != std::cmp::Ordering::Equal {
            return label_ord;
        }
        let acc_ord = a
            .account_id
            .as_deref()
            .unwrap_or("")
            .cmp(b.account_id.as_deref().unwrap_or(""));
        if acc_ord != std::cmp::Ordering::Equal {
            return acc_ord;
        }
        a.lease_id
            .as_deref()
            .unwrap_or("")
            .cmp(b.lease_id.as_deref().unwrap_or(""))
    });

    if normalized.is_empty() {
        return CodexRuntimeStatusSummary {
            codex_runtime: CodexRuntimeSummary {
                active: false,
                live_sessions: 0,
                label: None,
                account_id: None,
                access_type: None,
                owner_login: None,
                auto_rotate: None,
                pinned: None,
                expires_at: None,
                leases: Vec::new(),
            },
            lines: Vec::new(),
        };
    }

    let total_sessions: u64 = normalized
        .iter()
        .fold(0u64, |acc, item| acc.saturating_add(item.live_sessions));
    let lines = format_runtime_status_lines(&normalized);
    let primary = &normalized[0];
    CodexRuntimeStatusSummary {
        codex_runtime: CodexRuntimeSummary {
            active: true,
            live_sessions: total_sessions,
            label: Some(primary.label.clone()),
            account_id: primary.account_id.clone(),
            access_type: Some(primary.access_type.clone()),
            owner_login: primary.owner_login.clone(),
            auto_rotate: Some(primary.auto_rotate),
            pinned: Some(primary.pinned),
            expires_at: primary.expires_at.clone(),
            leases: normalized,
        },
        lines,
    }
}
