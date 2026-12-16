// Prompt: prompts/cli/prove.prompt.md

use crate::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use crate::git::git_root;
use serde::Serialize;
use serde_json::{json, Value};
use std::cmp::Ordering;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

/// Returns the running `pdd` binary's Cargo package version.
pub fn current_cli_version() -> &'static str {
    env!("CARGO_PKG_VERSION")
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PreIdent {
    Numeric(u64),
    AlphaNum(String),
}

impl Ord for PreIdent {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (PreIdent::Numeric(a), PreIdent::Numeric(b)) => a.cmp(b),
            (PreIdent::Numeric(_), PreIdent::AlphaNum(_)) => Ordering::Less,
            (PreIdent::AlphaNum(_), PreIdent::Numeric(_)) => Ordering::Greater,
            (PreIdent::AlphaNum(a), PreIdent::AlphaNum(b)) => a.cmp(b),
        }
    }
}

impl PartialOrd for PreIdent {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for PreIdent {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PreIdent::Numeric(n) => write!(f, "{n}"),
            PreIdent::AlphaNum(s) => f.write_str(s),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemVer {
    pub major: u64,
    pub minor: u64,
    pub patch: u64,
    pub pre: Vec<PreIdent>,
}

impl Ord for SemVer {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.major, self.minor, self.patch)
            .cmp(&(other.major, other.minor, other.patch))
            .then_with(|| match (self.pre.is_empty(), other.pre.is_empty()) {
                (true, true) => Ordering::Equal,
                (true, false) => Ordering::Greater,
                (false, true) => Ordering::Less,
                (false, false) => self.pre.cmp(&other.pre),
            })
    }
}

impl PartialOrd for SemVer {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for SemVer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.major, self.minor, self.patch)?;
        if !self.pre.is_empty() {
            f.write_str("-")?;
            for (idx, part) in self.pre.iter().enumerate() {
                if idx > 0 {
                    f.write_str(".")?;
                }
                write!(f, "{part}")?;
            }
        }
        Ok(())
    }
}

fn parse_numeric_part(part: &str, label: &str, raw: &str) -> Result<u64, String> {
    if part.is_empty() || !part.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("invalid {label} component in semver \"{raw}\""));
    }
    if part.len() > 1 && part.starts_with('0') {
        return Err(format!(
            "leading zero in {label} component of semver \"{raw}\""
        ));
    }
    part.parse::<u64>()
        .map_err(|_| format!("{label} component overflows in semver \"{raw}\""))
}

fn valid_ident_chars(seg: &str) -> bool {
    !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
}

/// Parses a strict SemVer 2.0.0 string (`MAJOR.MINOR.PATCH[-PRERELEASE][+BUILD]`),
/// accepting an optional single leading `v`/`V` before a digit.
pub fn parse_semver(raw: &str) -> Result<SemVer, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("empty semver string".to_string());
    }
    let body = if (trimmed.starts_with('v') || trimmed.starts_with('V'))
        && trimmed.as_bytes().get(1).is_some_and(u8::is_ascii_digit)
    {
        &trimmed[1..]
    } else {
        trimmed
    };

    let (without_build, build) = match body.split_once('+') {
        Some((before, after)) => (before, Some(after)),
        None => (body, None),
    };
    if let Some(build_str) = build {
        if build_str.is_empty() || !build_str.split('.').all(valid_ident_chars) {
            return Err(format!("invalid build metadata in semver \"{trimmed}\""));
        }
    }

    let (core, pre_str) = match without_build.split_once('-') {
        Some((c, p)) => (c, Some(p)),
        None => (without_build, None),
    };

    let parts: Vec<&str> = core.split('.').collect();
    if parts.len() != 3 {
        return Err(format!(
            "expected MAJOR.MINOR.PATCH in semver \"{trimmed}\""
        ));
    }
    let major = parse_numeric_part(parts[0], "major", trimmed)?;
    let minor = parse_numeric_part(parts[1], "minor", trimmed)?;
    let patch = parse_numeric_part(parts[2], "patch", trimmed)?;

    let mut pre = Vec::new();
    if let Some(p) = pre_str {
        if p.is_empty() {
            return Err(format!("empty prerelease suffix in semver \"{trimmed}\""));
        }
        for seg in p.split('.') {
            if !valid_ident_chars(seg) {
                return Err(format!(
                    "invalid prerelease identifier \"{seg}\" in semver \"{trimmed}\""
                ));
            }
            if seg.bytes().all(|b| b.is_ascii_digit()) {
                if seg.len() > 1 && seg.starts_with('0') {
                    return Err(format!(
                        "leading zero in numeric prerelease identifier \"{seg}\" in semver \"{trimmed}\""
                    ));
                }
                let n = seg.parse::<u64>().map_err(|_| {
                    format!(
                        "numeric prerelease identifier \"{seg}\" overflows in semver \"{trimmed}\""
                    )
                })?;
                pre.push(PreIdent::Numeric(n));
            } else {
                pre.push(PreIdent::AlphaNum(seg.to_string()));
            }
        }
    }

    Ok(SemVer {
        major,
        minor,
        patch,
        pre,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ComparatorOp {
    Exact,
    Eq,
    Gt,
    Ge,
    Lt,
    Le,
    Caret,
    Tilde,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Comparator {
    pub op: ComparatorOp,
    pub version: SemVer,
}

impl Comparator {
    pub fn matches(&self, v: &SemVer) -> bool {
        match self.op {
            ComparatorOp::Exact | ComparatorOp::Eq => v == &self.version,
            ComparatorOp::Gt => v > &self.version,
            ComparatorOp::Ge => v >= &self.version,
            ComparatorOp::Lt => v < &self.version,
            ComparatorOp::Le => v <= &self.version,
            ComparatorOp::Caret => {
                if v < &self.version {
                    return false;
                }
                if self.version.major > 0 {
                    v.major == self.version.major
                } else if self.version.minor > 0 {
                    v.major == 0 && v.minor == self.version.minor
                } else {
                    v.major == 0 && v.minor == 0 && v.patch == self.version.patch
                }
            }
            ComparatorOp::Tilde => {
                v >= &self.version && v.major == self.version.major && v.minor == self.version.minor
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VersionConstraint {
    pub raw: String,
    pub comparators: Vec<Comparator>,
}

impl VersionConstraint {
    pub fn matches(&self, version: &SemVer) -> bool {
        self.comparators.iter().all(|c| c.matches(version))
    }

    pub fn exact_target(&self) -> Option<&SemVer> {
        if self.comparators.len() == 1
            && matches!(
                self.comparators[0].op,
                ComparatorOp::Exact | ComparatorOp::Eq
            )
        {
            Some(&self.comparators[0].version)
        } else {
            None
        }
    }
}

fn split_operator(token: &str) -> (ComparatorOp, &str) {
    if let Some(rest) = token.strip_prefix(">=") {
        (ComparatorOp::Ge, rest)
    } else if let Some(rest) = token.strip_prefix("<=") {
        (ComparatorOp::Le, rest)
    } else if let Some(rest) = token.strip_prefix('>') {
        (ComparatorOp::Gt, rest)
    } else if let Some(rest) = token.strip_prefix('<') {
        (ComparatorOp::Lt, rest)
    } else if let Some(rest) = token.strip_prefix('=') {
        (ComparatorOp::Eq, rest)
    } else if let Some(rest) = token.strip_prefix('^') {
        (ComparatorOp::Caret, rest)
    } else if let Some(rest) = token.strip_prefix('~') {
        (ComparatorOp::Tilde, rest)
    } else {
        (ComparatorOp::Exact, token)
    }
}

fn is_bare_operator(token: &str) -> bool {
    matches!(token, ">=" | "<=" | ">" | "<" | "=" | "^" | "~")
}

/// Parses a semver version constraint: exact (`"0.1.67"`, `"=0.1.67"`),
/// comparators (`>=`, `<=`, `>`, `<`), caret (`^`), tilde (`~`), and
/// space- or comma-separated compound ranges (`">=0.1.65 <0.2.0"`).
pub fn parse_version_constraint(raw: &str) -> Result<VersionConstraint, String> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err("version constraint must not be empty".to_string());
    }

    let mut comparators = Vec::new();
    for comma_part in trimmed.split(',') {
        let seg = comma_part.trim();
        if seg.is_empty() {
            return Err(format!(
                "malformed version constraint \"{trimmed}\" (empty clause around comma)"
            ));
        }
        let tokens: Vec<&str> = seg.split_whitespace().collect();
        let mut idx = 0;
        while idx < tokens.len() {
            let tok = tokens[idx];
            let (op, ver_str) = if is_bare_operator(tok) {
                if idx + 1 >= tokens.len() {
                    return Err(format!(
                        "malformed version constraint \"{trimmed}\" (operator \"{tok}\" missing version)"
                    ));
                }
                idx += 1;
                let (parsed_op, _) = split_operator(tok);
                (parsed_op, tokens[idx])
            } else {
                split_operator(tok)
            };
            if ver_str.is_empty() {
                return Err(format!(
                    "malformed version constraint \"{trimmed}\" (missing version after operator)"
                ));
            }
            let version = parse_semver(ver_str)
                .map_err(|err| format!("malformed version constraint \"{trimmed}\": {err}"))?;
            comparators.push(Comparator { op, version });
            idx += 1;
        }
    }

    if comparators.is_empty() {
        return Err(format!("malformed version constraint \"{trimmed}\""));
    }

    Ok(VersionConstraint {
        raw: trimmed.to_string(),
        comparators,
    })
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CliVersionCheck {
    /// One of: `"unconstrained"`, `"ok"`, `"drift"`, `"invalid"`.
    pub status: String,
    pub running_version: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cli_version: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub min_cli_version: Option<String>,
    pub drifted: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub config_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub remediation: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub errors: Vec<String>,
}

impl CliVersionCheck {
    pub fn unconstrained(running_version: &str) -> Self {
        Self {
            status: "unconstrained".to_string(),
            running_version: running_version.to_string(),
            cli_version: None,
            min_cli_version: None,
            drifted: false,
            config_path: None,
            message: None,
            remediation: None,
            errors: Vec::new(),
        }
    }

    pub fn is_drift(&self) -> bool {
        self.status == "drift"
    }

    pub fn is_invalid(&self) -> bool {
        self.status == "invalid"
    }

    pub fn has_constraint(&self) -> bool {
        self.cli_version.is_some() || self.min_cli_version.is_some() || !self.errors.is_empty()
    }

    /// Formats warning lines for human output on version drift or malformed constraints.
    pub fn warning_lines(&self, msg_prefix: &str, fix_prefix: &str) -> Vec<String> {
        let mut lines = Vec::new();
        if self.is_drift() || self.is_invalid() {
            if let Some(ref msg) = self.message {
                lines.push(format!("{msg_prefix}{msg}"));
            }
            if let Some(ref rem) = self.remediation {
                lines.push(format!("{fix_prefix}{rem}"));
            }
        }
        lines
    }

    /// Formats this check for `pdd.prove.v1` JSON receipts using camelCase keys.
    pub fn to_prove_json(&self) -> Value {
        let mut map = serde_json::Map::new();
        map.insert("status".into(), json!(self.status));
        map.insert("runningVersion".into(), json!(self.running_version));
        if let Some(ref cv) = self.cli_version {
            map.insert("cliVersion".into(), json!(cv));
        }
        if let Some(ref mcv) = self.min_cli_version {
            map.insert("minCliVersion".into(), json!(mcv));
        }
        map.insert("drifted".into(), json!(self.drifted));
        if let Some(ref msg) = self.message {
            map.insert("message".into(), json!(msg));
        }
        if let Some(ref rem) = self.remediation {
            map.insert("remediation".into(), json!(rem));
        }
        if !self.errors.is_empty() {
            map.insert("errors".into(), json!(self.errors));
        }
        Value::Object(map)
    }
}

fn build_drift_remediation(
    parsed_cli_constraint: Option<&VersionConstraint>,
    parsed_min: Option<&SemVer>,
) -> String {
    if let Some(target) = parsed_cli_constraint.and_then(VersionConstraint::exact_target) {
        if parsed_min.is_none_or(|min_v| target >= min_v) {
            return format!(
                "npm install -g @promptdriven/pdd@{target} (or run with: npx -y @promptdriven/pdd@{target})"
            );
        }
    }
    "pdd update (or: npm install -g @promptdriven/pdd@latest)".to_string()
}

/// Evaluates top-level `"cli_version"` and `"min_cli_version"` fields from a parsed
/// `pdd.json` JSON value against `running_version`.
pub fn evaluate_cli_version_from_value(doc: &Value, running_version: &str) -> CliVersionCheck {
    let Some(obj) = doc.as_object() else {
        return CliVersionCheck::unconstrained(running_version);
    };

    let mut errors = Vec::new();
    let mut cli_version_raw: Option<String> = None;
    let mut min_cli_version_raw: Option<String> = None;
    let mut parsed_cli_constraint: Option<VersionConstraint> = None;
    let mut parsed_min: Option<SemVer> = None;

    if let Some(val) = obj.get("cli_version").filter(|v| !v.is_null()) {
        match val.as_str() {
            Some(s) => {
                let trimmed = s.trim();
                cli_version_raw = Some(trimmed.to_string());
                match parse_version_constraint(trimmed) {
                    Ok(c) => parsed_cli_constraint = Some(c),
                    Err(e) => errors.push(format!("pdd.json \"cli_version\": {e}")),
                }
            }
            None => errors.push(
                "pdd.json \"cli_version\" must be a string (for example \"0.1.67\", \">=0.1.67\", or \"^0.1.67\")."
                    .to_string(),
            ),
        }
    }

    if let Some(val) = obj.get("min_cli_version").filter(|v| !v.is_null()) {
        match val.as_str() {
            Some(s) => {
                let trimmed = s.trim();
                min_cli_version_raw = Some(trimmed.to_string());
                match parse_semver(trimmed) {
                    Ok(v) => parsed_min = Some(v),
                    Err(e) => errors.push(format!(
                        "pdd.json \"min_cli_version\": {e} (use a plain semver such as \"0.1.67\", or use \"cli_version\" for ranges)"
                    )),
                }
            }
            None => errors.push(
                "pdd.json \"min_cli_version\" must be a semver string (for example \"0.1.67\")."
                    .to_string(),
            ),
        }
    }

    if !errors.is_empty() {
        let message = errors.join("; ");
        return CliVersionCheck {
            status: "invalid".to_string(),
            running_version: running_version.to_string(),
            cli_version: cli_version_raw,
            min_cli_version: min_cli_version_raw,
            drifted: false,
            config_path: Some("pdd.json".to_string()),
            message: Some(message),
            remediation: Some(
                "Use a valid semver or range for \"cli_version\" / \"min_cli_version\" in pdd.json (for example \"0.1.67\", \">=0.1.67\", or \"^0.1.67\")"
                    .to_string(),
            ),
            errors,
        };
    }

    if parsed_cli_constraint.is_none() && parsed_min.is_none() {
        return CliVersionCheck::unconstrained(running_version);
    }

    let Ok(running) = parse_semver(running_version) else {
        return CliVersionCheck {
            status: "drift".to_string(),
            running_version: running_version.to_string(),
            cli_version: cli_version_raw,
            min_cli_version: min_cli_version_raw,
            drifted: true,
            config_path: Some("pdd.json".to_string()),
            message: Some(format!(
                "Running pdd version \"{running_version}\" is not valid semver and cannot satisfy pdd.json version pin."
            )),
            remediation: Some(build_drift_remediation(
                parsed_cli_constraint.as_ref(),
                parsed_min.as_ref(),
            )),
            errors: Vec::new(),
        };
    };

    let mut failed_clauses = Vec::new();
    if let Some(ref constraint) = parsed_cli_constraint {
        if !constraint.matches(&running) {
            failed_clauses.push(format!("\"cli_version\": \"{}\"", constraint.raw));
        }
    }
    if let Some(ref min_ver) = parsed_min {
        if &running < min_ver {
            failed_clauses.push(format!("\"min_cli_version\": \"{min_ver}\""));
        }
    }

    if failed_clauses.is_empty() {
        CliVersionCheck {
            status: "ok".to_string(),
            running_version: running.to_string(),
            cli_version: cli_version_raw,
            min_cli_version: min_cli_version_raw,
            drifted: false,
            config_path: Some("pdd.json".to_string()),
            message: None,
            remediation: None,
            errors: Vec::new(),
        }
    } else {
        let message = format!(
            "Running pdd {running} does not satisfy pdd.json {}",
            failed_clauses.join(" and ")
        );
        CliVersionCheck {
            status: "drift".to_string(),
            running_version: running.to_string(),
            cli_version: cli_version_raw,
            min_cli_version: min_cli_version_raw,
            drifted: true,
            config_path: Some("pdd.json".to_string()),
            message: Some(message),
            remediation: Some(build_drift_remediation(
                parsed_cli_constraint.as_ref(),
                parsed_min.as_ref(),
            )),
            errors: Vec::new(),
        }
    }
}

fn find_pdd_json_root(cwd_or_root: &Path) -> Option<PathBuf> {
    if let Ok(real_cwd) = fs::canonicalize(cwd_or_root) {
        if fs::symlink_metadata(real_cwd.join("pdd.json")).is_ok() {
            return Some(real_cwd);
        }
    }
    if let Some(gr) = git_root(cwd_or_root) {
        if let Ok(real_gr) = fs::canonicalize(&gr) {
            if fs::symlink_metadata(real_gr.join("pdd.json")).is_ok() {
                return Some(real_gr);
            }
        }
    }
    None
}

/// Safely reads the nearest repository `pdd.json` (read-only, refusing symlinks)
/// and evaluates `"cli_version"` / `"min_cli_version"` against `running_version`.
pub fn check_repo_cli_version(cwd_or_root: &Path, running_version: &str) -> CliVersionCheck {
    let Some(root) = find_pdd_json_root(cwd_or_root) else {
        return CliVersionCheck::unconstrained(running_version);
    };
    let pdd_path = root.join("pdd.json");
    let Ok(meta) = fs::symlink_metadata(&pdd_path) else {
        return CliVersionCheck::unconstrained(running_version);
    };
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return CliVersionCheck::unconstrained(running_version);
    }
    let Some(raw_text) = read_safe_utf8(&root, "pdd.json", DEFAULT_MAX_FILE_BYTES) else {
        return CliVersionCheck::unconstrained(running_version);
    };
    let Ok(parsed) = serde_json::from_str::<Value>(&raw_text) else {
        return CliVersionCheck::unconstrained(running_version);
    };
    let mut check = evaluate_cli_version_from_value(&parsed, running_version);
    if check.has_constraint() {
        check.config_path = Some(pdd_path.to_string_lossy().into_owned());
    }
    check
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn semver_ordering_and_prereleases() {
        let alpha1 = parse_semver("0.1.67-alpha.1").unwrap();
        let alpha2 = parse_semver("0.1.67-alpha.2").unwrap();
        let alpha10 = parse_semver("0.1.67-alpha.10").unwrap();
        let beta = parse_semver("0.1.67-beta.1").unwrap();
        let release = parse_semver("0.1.67").unwrap();
        let with_build = parse_semver("0.1.67+20261209").unwrap();
        let with_v = parse_semver("v0.1.67").unwrap();
        let next = parse_semver("0.1.68").unwrap();

        assert!(alpha1 < alpha2);
        assert!(alpha2 < alpha10);
        assert!(alpha10 < beta);
        assert!(beta < release);
        assert_eq!(release, with_build);
        assert_eq!(release, with_v);
        assert!(release < next);
    }

    #[test]
    fn semver_rejects_malformed_versions() {
        for bad in [
            "",
            "   ",
            "0.1",
            "0.1.67.1",
            "01.1.67",
            "0.01.67",
            "0.1.67-",
            "0.1.67-alpha..1",
            "0.1.67-01",
            "0.1.67+",
            "vv0.1.67",
            "not-a-version",
        ] {
            assert!(parse_semver(bad).is_err(), "should reject {bad:?}");
        }
    }

    #[test]
    fn constraints_exact_comparators_caret_tilde_and_compound() {
        let v66 = parse_semver("0.1.66").unwrap();
        let v67_pre = parse_semver("0.1.67-alpha.1").unwrap();
        let v67 = parse_semver("0.1.67").unwrap();
        let v68 = parse_semver("0.1.68").unwrap();
        let v020_pre = parse_semver("0.2.0-alpha.1").unwrap();
        let v020 = parse_semver("0.2.0").unwrap();

        // Exact
        let exact = parse_version_constraint("0.1.67").unwrap();
        assert!(exact.matches(&v67));
        assert!(!exact.matches(&v67_pre));
        assert!(!exact.matches(&v68));
        assert_eq!(exact.exact_target(), Some(&v67));

        let eq = parse_version_constraint("=0.1.67").unwrap();
        assert!(eq.matches(&v67));
        assert!(!eq.matches(&v66));
        assert_eq!(eq.exact_target(), Some(&v67));

        // Comparators
        let ge = parse_version_constraint(">=0.1.67").unwrap();
        assert!(!ge.matches(&v66));
        assert!(!ge.matches(&v67_pre));
        assert!(ge.matches(&v67));
        assert!(ge.matches(&v68));

        // Compound space & comma ranges
        for spec in [">=0.1.65 <0.2.0", ">=0.1.65, <0.2.0", ">= 0.1.65, < 0.2.0"] {
            let range = parse_version_constraint(spec).unwrap();
            assert!(range.matches(&v67));
            assert!(range.matches(&v68));
            assert!(!range.matches(&v020));
            assert!(!range.matches(&parse_semver("0.1.64").unwrap()));
        }

        // Caret on 0.y.z
        let caret = parse_version_constraint("^0.1.67").unwrap();
        assert!(!caret.matches(&v66));
        assert!(!caret.matches(&v67_pre));
        assert!(caret.matches(&v67));
        assert!(caret.matches(&v68));
        assert!(!caret.matches(&v020_pre));
        assert!(!caret.matches(&v020));

        // Caret on >=1.0.0 and 0.0.z
        let caret_major = parse_version_constraint("^1.2.3").unwrap();
        assert!(caret_major.matches(&parse_semver("1.9.0").unwrap()));
        assert!(!caret_major.matches(&parse_semver("2.0.0-alpha.1").unwrap()));
        assert!(!caret_major.matches(&parse_semver("2.0.0").unwrap()));

        let caret_patch = parse_version_constraint("^0.0.3").unwrap();
        assert!(caret_patch.matches(&parse_semver("0.0.3").unwrap()));
        assert!(!caret_patch.matches(&parse_semver("0.0.4").unwrap()));

        // Tilde
        let tilde = parse_version_constraint("~0.1.67").unwrap();
        assert!(!tilde.matches(&v66));
        assert!(tilde.matches(&v67));
        assert!(tilde.matches(&v68));
        assert!(!tilde.matches(&v020_pre));
        assert!(!tilde.matches(&v020));
    }

    #[test]
    fn constraint_parser_rejects_malformed_inputs() {
        for bad in [
            "",
            "   ",
            ">=",
            ">=0.1.65,",
            ", >=0.1.65",
            ">=0.1.65 <",
            "==0.1.67",
            "^^0.1.67",
            "~1.2",
            ">=abc",
            ">=0.1.65 || <0.2.0",
        ] {
            assert!(
                parse_version_constraint(bad).is_err(),
                "should reject constraint {bad:?}"
            );
        }
    }

    #[test]
    fn evaluate_cli_version_handles_unconstrained_ok_drift_and_invalid() {
        let empty = evaluate_cli_version_from_value(&json!({}), "0.1.67");
        assert_eq!(empty.status, "unconstrained");
        assert!(!empty.drifted);

        let ok = evaluate_cli_version_from_value(
            &json!({ "cli_version": ">=0.1.65 <0.2.0", "min_cli_version": "0.1.65" }),
            "0.1.67",
        );
        assert_eq!(ok.status, "ok");
        assert!(!ok.drifted);

        let drift_min =
            evaluate_cli_version_from_value(&json!({ "min_cli_version": "99.0.0" }), "0.1.67");
        assert_eq!(drift_min.status, "drift");
        assert!(drift_min.drifted);
        assert!(drift_min.message.as_deref().unwrap().contains("0.1.67"));
        assert!(drift_min.message.as_deref().unwrap().contains("99.0.0"));

        let drift_exact =
            evaluate_cli_version_from_value(&json!({ "cli_version": "0.1.65" }), "0.1.67");
        assert_eq!(drift_exact.status, "drift");
        assert!(drift_exact.drifted);
        assert!(drift_exact
            .remediation
            .as_deref()
            .unwrap()
            .contains("@promptdriven/pdd@0.1.65"));

        let invalid_type =
            evaluate_cli_version_from_value(&json!({ "cli_version": 167 }), "0.1.67");
        assert_eq!(invalid_type.status, "invalid");
        assert!(!invalid_type.drifted);
        assert!(!invalid_type.errors.is_empty());

        let invalid_min_range =
            evaluate_cli_version_from_value(&json!({ "min_cli_version": ">=0.1.65" }), "0.1.67");
        assert_eq!(invalid_min_range.status, "invalid");
    }
}
