//! Git install spec detector for npm 12+ `--allow-git=root` handling (PR #3786 / #3734).

use regex::Regex;
use std::net::Ipv6Addr;
use std::sync::OnceLock;

const NON_GIT_PREFIXES: &[&str] = &["file:", "npm:", "workspace:", "link:", "portal:", "patch:"];
const HOSTED_SHORTCUTS: &[&str] = &["github", "gitlab", "bitbucket", "gist", "sourcehut"];
const GIT_TRANSPORT_PREFIXES: &[&str] = &[
    "git+https://",
    "git+http://",
    "git+ssh://",
    "git+file://",
    "git+ftp://",
    "git+rsync://",
    "git://",
    "ssh://",
];

fn archive_ext_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)\.(?:tgz|tar\.gz|tar|zip|tbz2|tar\.bz2|txz|tar\.xz)$").expect("valid re")
    })
}

pub(crate) fn is_safe_unquoted_spec(spec: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    let re = RE
        .get_or_init(|| Regex::new(r"^[A-Za-z0-9@._:/+][A-Za-z0-9@._:/+#=-]*$").expect("valid re"));
    re.is_match(spec)
}

fn has_forbidden_spec_char(text: &str) -> bool {
    for ch in text.chars() {
        let code = ch as u32;
        if code <= 0x20 || (0x7f..=0x9f).contains(&code) || code == 0xfeff {
            return true;
        }
        if matches!(
            ch,
            ';' | '|' | '&' | '`' | '$' | '\'' | '"' | '\\' | '(' | ')'
        ) {
            return true;
        }
        if ch.is_whitespace() {
            return true;
        }
    }
    false
}

fn has_clean_segments(segments: &[&str]) -> bool {
    !segments.is_empty()
        && segments
            .iter()
            .all(|seg| !seg.is_empty() && *seg != "." && *seg != "..")
}

fn is_ascii_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

fn is_valid_domain_or_ipv4(host: &str) -> bool {
    static HOST_RE: OnceLock<Regex> = OnceLock::new();
    static OCTET_RE: OnceLock<Regex> = OnceLock::new();
    let host_re = HOST_RE.get_or_init(|| {
        Regex::new(r"^[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?)*$")
            .expect("valid re")
    });
    if host.is_empty() || !host_re.is_match(host) {
        return false;
    }
    let labels: Vec<&str> = host.split('.').collect();
    if labels.last().is_some_and(|l| is_ascii_digits(l)) {
        let octet_re =
            OCTET_RE.get_or_init(|| Regex::new(r"^(?:0|[1-9][0-9]{0,2})$").expect("valid re"));
        return labels.len() == 4
            && labels.iter().all(|part| {
                octet_re.is_match(part) && part.parse::<u16>().is_ok_and(|n| n <= 255)
            });
    }
    true
}

fn is_valid_ipv6(ipv6: &str) -> bool {
    if ipv6.is_empty()
        || !ipv6
            .bytes()
            .all(|b| b.is_ascii_hexdigit() || b == b':' || b == b'.')
    {
        return false;
    }
    ipv6.parse::<Ipv6Addr>().is_ok()
}

fn is_valid_port_str(port_str: &str) -> bool {
    if port_str.is_empty() {
        return true;
    }
    if !is_ascii_digits(port_str) {
        return false;
    }
    let trimmed = port_str.trim_start_matches('0');
    let trimmed = if trimmed.is_empty() { "0" } else { trimmed };
    trimmed.len() <= 5 && trimmed.parse::<u32>().is_ok_and(|n| n <= 65535)
}

fn parse_url_host(authority: &str) -> Option<String> {
    if authority.is_empty() {
        return None;
    }
    let hostport = if let Some(at_idx) = authority.find('@') {
        if authority[at_idx + 1..].contains('@') {
            return None;
        }
        let userinfo = &authority[..at_idx];
        if userinfo.contains('[') || userinfo.contains(']') {
            return None;
        }
        &authority[at_idx + 1..]
    } else {
        authority
    };
    if hostport.is_empty() {
        return None;
    }
    if let Some(rest) = hostport.strip_prefix('[') {
        let close_idx = rest.find(']')?;
        let ipv6 = &rest[..close_idx];
        if !is_valid_ipv6(ipv6) {
            return None;
        }
        let port_part = &rest[close_idx + 1..];
        if !port_part.is_empty() && !port_part.strip_prefix(':').is_some_and(is_valid_port_str) {
            return None;
        }
        return Some(format!("[{ipv6}]"));
    }
    if hostport.contains('[') || hostport.contains(']') {
        return None;
    }
    let host = if let Some(colon_idx) = hostport.find(':') {
        if hostport[colon_idx + 1..].contains(':') {
            return None;
        }
        if !is_valid_port_str(&hostport[colon_idx + 1..]) {
            return None;
        }
        &hostport[..colon_idx]
    } else {
        hostport
    };
    is_valid_domain_or_ipv4(host).then(|| host.to_string())
}

fn is_direct_git_install_spec(spec: &str) -> bool {
    static DRIVE_RE: OnceLock<Regex> = OnceLock::new();
    static PORT_PREFIX_RE: OnceLock<Regex> = OnceLock::new();
    static SCP_RE: OnceLock<Regex> = OnceLock::new();
    static OWNER_RE: OnceLock<Regex> = OnceLock::new();
    static REPO_RE: OnceLock<Regex> = OnceLock::new();

    if spec.is_empty() || spec.starts_with('-') {
        return false;
    }
    let lower = spec.to_ascii_lowercase();
    if NON_GIT_PREFIXES.iter().any(|p| lower.starts_with(p)) {
        return false;
    }
    if matches!(spec, "." | ".." | "~")
        || spec.starts_with('/')
        || spec.starts_with("./")
        || spec.starts_with("../")
        || spec.starts_with("~/")
    {
        return false;
    }
    let drive_re = DRIVE_RE.get_or_init(|| Regex::new(r"^[A-Za-z]:(?:/|$)").expect("valid re"));
    if drive_re.is_match(spec) {
        return false;
    }

    let base = if let Some(hash_idx) = spec.find('#') {
        if spec[hash_idx + 1..].is_empty() {
            return false;
        }
        &spec[..hash_idx]
    } else {
        spec
    };
    if base.is_empty() {
        return false;
    }
    let base_lower = base.to_ascii_lowercase();

    // 1. Hosted Git shortcuts: github:, gitlab:, bitbucket:, gist:, sourcehut:
    let colon_idx = base.find(':');
    if let Some(ci) = colon_idx {
        if ci > 0 && !base.contains("://") {
            let scheme = &base_lower[..ci];
            if HOSTED_SHORTCUTS.contains(&scheme) {
                let rest = &base[ci + 1..];
                if rest.is_empty()
                    || rest.starts_with('/')
                    || rest.ends_with('/')
                    || rest.contains(':')
                    || rest.contains('@')
                    || rest.contains('?')
                    || archive_ext_re().is_match(rest)
                {
                    return false;
                }
                let segments: Vec<&str> = rest.split('/').collect();
                if !has_clean_segments(&segments) {
                    return false;
                }
                if scheme == "gist" {
                    return segments.len() == 1 || segments.len() == 2;
                }
                if scheme == "gitlab" {
                    return segments.len() >= 2 && !segments.contains(&"-");
                }
                return segments.len() == 2;
            }
        }
    }

    // 2. Explicit Git transport URLs
    let port_prefix_re =
        PORT_PREFIX_RE.get_or_init(|| Regex::new(r"^[0-9]+(?:/|$)").expect("valid re"));
    for prefix in GIT_TRANSPORT_PREFIXES {
        if !base_lower.starts_with(prefix) {
            continue;
        }
        let rest = &base[prefix.len()..];
        if rest.is_empty() || rest.contains('?') {
            return false;
        }
        if *prefix == "git+file://" {
            if archive_ext_re().is_match(rest) {
                return false;
            }
            let trimmed = rest.trim_start_matches('/').trim_end_matches('/');
            if trimmed.is_empty() {
                return false;
            }
            let segs: Vec<&str> = trimmed.split('/').collect();
            return has_clean_segments(&segs);
        }
        if *prefix == "git+ssh://" || *prefix == "ssh://" {
            let head = rest.split('/').next().unwrap_or(rest);
            let at_in_auth = head.find('@');
            if let Some(at) = at_in_auth {
                if head[at + 1..].contains('@') {
                    return false;
                }
                let userinfo = &head[..at];
                if userinfo.contains('[') || userinfo.contains(']') {
                    return false;
                }
            }
            let host_and_path = match at_in_auth {
                Some(at) => &rest[at + 1..],
                None => rest,
            };
            if !host_and_path.starts_with('[') {
                let colon_in_host = host_and_path.find(':');
                let slash_in_host = host_and_path.find('/');
                if let Some(ch) = colon_in_host {
                    if ch > 0 && slash_in_host.is_none_or(|sh| ch < sh) {
                        let host = &host_and_path[..ch];
                        let after_colon = &host_and_path[ch + 1..];
                        if !port_prefix_re.is_match(after_colon) {
                            if !is_valid_domain_or_ipv4(host)
                                || after_colon.is_empty()
                                || after_colon.contains(':')
                                || after_colon.starts_with("//")
                                || archive_ext_re().is_match(after_colon)
                            {
                                return false;
                            }
                            let trimmed = after_colon.trim_start_matches('/').trim_end_matches('/');
                            if trimmed.is_empty() {
                                return false;
                            }
                            let segs: Vec<&str> = trimmed.split('/').collect();
                            return has_clean_segments(&segs);
                        }
                    }
                }
            }
        }
        let Some(path_start) = rest.find('/') else {
            return false;
        };
        if parse_url_host(&rest[..path_start]).is_none() {
            return false;
        }
        let raw_path = rest[path_start..].trim_end_matches('/');
        if raw_path.is_empty() || raw_path == "/" || archive_ext_re().is_match(raw_path) {
            return false;
        }
        let segs: Vec<&str> = raw_path[1..].split('/').collect();
        return has_clean_segments(&segs);
    }

    // 3. HTTP / HTTPS URLs
    if base_lower.starts_with("https://") || base_lower.starts_with("http://") {
        if base.contains('?') {
            return false;
        }
        let scheme_end = base.find("://").unwrap_or(0) + 3;
        let Some(rel_slash) = base[scheme_end..].find('/') else {
            return false;
        };
        let path_start = scheme_end + rel_slash;
        let Some(parsed_host) = parse_url_host(&base[scheme_end..path_start]) else {
            return false;
        };
        let raw_path = base[path_start..].trim_end_matches('/');
        if raw_path.is_empty() || raw_path == "/" || archive_ext_re().is_match(raw_path) {
            return false;
        }
        let segments: Vec<&str> = raw_path[1..].split('/').collect();
        if !has_clean_segments(&segments) {
            return false;
        }
        if let Some(last) = segments.last() {
            if last.to_ascii_lowercase().ends_with(".git") && last.len() > 4 {
                return true;
            }
        }
        let host_lower = parsed_host.to_ascii_lowercase();
        let host = host_lower.strip_prefix("www.").unwrap_or(&host_lower);
        return match host {
            "github.com" | "git.sr.ht" => {
                segments.len() == 2 || (segments.len() >= 4 && segments[2] == "tree")
            }
            "gitlab.com" => {
                if let Some(dash_idx) = segments.iter().position(|s| *s == "-") {
                    dash_idx >= 2
                        && segments.get(dash_idx + 1) == Some(&"tree")
                        && segments.len() > dash_idx + 2
                } else {
                    segments.len() >= 2
                }
            }
            "bitbucket.org" => segments.len() == 2 || (segments.len() >= 4 && segments[2] == "src"),
            "gist.github.com" => segments.len() == 1 || segments.len() == 2,
            _ => false,
        };
    }

    // 4. SCP-style Git specs: user@host.tld:org/repo(.git)
    if let Some(ci) = colon_idx {
        if ci > 0 && !base.contains("://") {
            let scp_re = SCP_RE.get_or_init(|| {
                Regex::new(r"^([A-Za-z0-9._-]+)@([^/:@#]+):(.+)$").expect("valid re")
            });
            if let Some(caps) = scp_re.captures(base) {
                let host = caps.get(2).map(|m| m.as_str()).unwrap_or("");
                let scp_path = caps.get(3).map(|m| m.as_str()).unwrap_or("");
                if !host.contains('.') || !is_valid_domain_or_ipv4(host) {
                    return false;
                }
                if scp_path.is_empty()
                    || scp_path.starts_with(':')
                    || scp_path.starts_with("//")
                    || is_ascii_digits(scp_path)
                    || scp_path.contains('?')
                    || archive_ext_re().is_match(scp_path)
                {
                    return false;
                }
                let trimmed = scp_path.trim_start_matches('/').trim_end_matches('/');
                if trimmed.is_empty() {
                    return false;
                }
                let segs: Vec<&str> = trimmed.split('/').collect();
                if !has_clean_segments(&segs) {
                    return false;
                }
                let last_git = segs
                    .last()
                    .is_some_and(|l| l.to_ascii_lowercase().ends_with(".git") && l.len() > 4);
                return segs.len() >= 2 || last_git;
            }
            return false;
        }
    }

    // 5. Bare GitHub shorthand: owner/repo
    if !base.starts_with('@') && !base.contains('@') && !base.contains(':') && !base.contains('?') {
        if archive_ext_re().is_match(base) {
            return false;
        }
        let segments: Vec<&str> = base.split('/').collect();
        if segments.len() != 2 {
            return false;
        }
        let owner_re =
            OWNER_RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9][A-Za-z0-9._-]*$").expect("valid re"));
        let repo_re = REPO_RE.get_or_init(|| Regex::new(r"^[A-Za-z0-9._-]+$").expect("valid re"));
        let (owner, repo) = (segments[0], segments[1]);
        if !owner_re.is_match(owner) {
            return false;
        }
        if !repo_re.is_match(repo) || repo == "." || repo == ".." || repo.starts_with('-') {
            return false;
        }
        return true;
    }

    false
}

/// npm 12+ defaults allow-git to "none"; root-only keeps transitive Git dependencies blocked.
pub fn is_git_install_spec(spec: &str) -> bool {
    static PKG_RE: OnceLock<Regex> = OnceLock::new();
    if spec.is_empty() || has_forbidden_spec_char(spec) {
        return false;
    }
    if is_direct_git_install_spec(spec) {
        return true;
    }
    if let Some(rel_at) = spec[1..].find('@') {
        let at_idx = rel_at + 1;
        let pkg_name = &spec[..at_idx];
        let inner_spec = &spec[at_idx + 1..];
        let pkg_re = PKG_RE.get_or_init(|| {
            Regex::new(r"^(?:@[a-z0-9][a-z0-9._-]*/)?[a-z0-9][a-z0-9._-]*$").expect("valid re")
        });
        if pkg_re.is_match(pkg_name) && !inner_spec.is_empty() {
            return is_direct_git_install_spec(inner_spec);
        }
    }
    false
}
