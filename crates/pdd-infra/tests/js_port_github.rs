//! Tests for shared GitHub repository and HTTP reply helpers in `pdd_infra::github`.

use pdd_infra::github::{
    github_origin_repository, github_reply, is_valid_repo_name, same_repo, validate_repo_name,
    GithubRate,
};

#[test]
fn repo_name_validation_and_comparison() {
    assert!(same_repo("Owner/Repo", "owner/repo"));
    assert!(!same_repo("owner/a", "owner/b"));

    assert!(is_valid_repo_name("promptdriven/pdd"));
    assert!(is_valid_repo_name("owner_1/repo-2.js"));
    assert!(!is_valid_repo_name(".owner/repo"));
    assert!(!is_valid_repo_name("owner/repo/extra"));
    assert!(!is_valid_repo_name("not-a-repo"));

    assert_eq!(
        validate_repo_name("  promptdriven/pdd  ").unwrap(),
        "promptdriven/pdd"
    );
    assert!(validate_repo_name("../repo").is_err());
    assert!(validate_repo_name("owner/..").is_err());
    assert!(validate_repo_name("owner").is_err());
}

#[test]
fn origin_remote_parsing_handles_https_and_ssh_and_rejects_foreign_hosts() {
    assert_eq!(
        github_origin_repository("https://github.com/promptdriven/pdd.git").as_deref(),
        Some("promptdriven/pdd")
    );
    assert_eq!(
        github_origin_repository("git@github.com:promptdriven/pdd.git").as_deref(),
        Some("promptdriven/pdd")
    );
    assert_eq!(
        github_origin_repository("ssh://git@github.com/promptdriven/pdd").as_deref(),
        Some("promptdriven/pdd")
    );
    assert_eq!(
        github_origin_repository("https://gitlab.com/promptdriven/pdd.git"),
        None
    );
    assert_eq!(
        github_origin_repository("https://user:pass@github.com/promptdriven/pdd.git"),
        None
    );
    assert_eq!(
        github_origin_repository("https://github.com/promptdriven/pdd?foo=bar"),
        None
    );
}

#[test]
fn github_reply_parses_status_headers_rate_limit_and_body() {
    let raw = [
        "HTTP/2.0 200 OK",
        "Etag: \"0a1b2c3d4e5f\"",
        "Link: <https://api.github.com/repos/o/r/issues?page=2>; rel=\"next\"",
        "X-Ratelimit-Limit: 5000",
        "X-Ratelimit-Remaining: 4123",
        "X-Ratelimit-Reset: 1793970000",
        "X-Ratelimit-Resource: core",
        "",
        "{\"ok\":true}",
    ]
    .join("\r\n");

    let parsed = github_reply(&raw).expect("valid HTTP reply");
    assert_eq!(parsed.status, 200);
    assert_eq!(parsed.etag.as_deref(), Some("\"0a1b2c3d4e5f\""));
    assert_eq!(
        parsed.link.as_deref(),
        Some("<https://api.github.com/repos/o/r/issues?page=2>; rel=\"next\"")
    );
    assert_eq!(
        parsed.rate,
        Some(GithubRate {
            resource: "core".to_string(),
            remaining: 4123,
            limit: Some(5000),
            reset_at: Some(1_793_970_000_000),
        })
    );
    assert_eq!(parsed.body, "{\"ok\":true}");

    let not_modified = github_reply("HTTP/2.0 304 Not Modified\r\n\r\n").expect("304 reply");
    assert_eq!(not_modified.status, 304);
    assert_eq!(not_modified.body, "");
    assert_eq!(not_modified.rate, None);
    assert!(github_reply("not an http response").is_none());
}
