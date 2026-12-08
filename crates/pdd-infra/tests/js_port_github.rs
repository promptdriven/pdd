//! Rust ports of `test/github-calls.test.mjs`: the gh reply parser, call
//! purposes, the per-repository call ledger, the ETag cache with 304 reuse,
//! the rate-limit floor, the budget and its status line.

use pdd_infra::github::{
    github_budget, github_call, github_full_last_page, github_machine_entries, github_purpose,
    github_reply, github_repository, github_state_root, github_status_line, GithubEtagCache,
    GithubFloorGuard, GithubLedger, GithubLedgerEntry, GithubRate, GithubReply, GithubUsage,
    RateObserved,
};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

const REPO: &str = "owner/repo";
const MINUTE: i64 = 60 * 1000;
/// 2026-11-06T12:00:00.000Z
const NOW: i64 = 1_793_966_400_000;

fn reply(status: u16, body: &str, etag: Option<&str>, remaining: u64, resource: &str) -> String {
    let mut lines = vec![format!(
        "HTTP/2.0 {status} {}",
        if status == 304 { "Not Modified" } else { "OK" }
    )];
    if let Some(tag) = etag {
        lines.push(format!("Etag: {tag}"));
    }
    lines.push("X-Ratelimit-Limit: 5000".to_string());
    lines.push(format!("X-Ratelimit-Remaining: {remaining}"));
    lines.push(format!("X-Ratelimit-Reset: {}", NOW / 1000 + 3600));
    lines.push(format!("X-Ratelimit-Resource: {resource}"));
    lines.push(String::new());
    lines.push(if status == 304 {
        String::new()
    } else {
        body.to_string()
    });
    lines.join("\r\n")
}

fn words(args: &[&str]) -> Vec<String> {
    args.iter().map(|s| s.to_string()).collect()
}

#[test]
fn etag_cache_saves_etags_and_reuses_the_saved_body_on_a_304_reply() {
    let dir = tempfile::tempdir().unwrap();
    let endpoint = format!("repos/{REPO}/issues?state=open&per_page=100");
    let payload = r#"[{"id":1007,"number":7,"title":"Issue 7"}]"#;
    let tag = "\"0a1b2c3d4e5f\"";
    let mut first = GithubEtagCache::new(dir.path(), REPO);
    assert!(first.get(&endpoint, NOW).is_none());
    let parsed = github_reply(&reply(200, payload, Some(tag), 4000, "core")).unwrap();
    assert_eq!((parsed.status, parsed.etag.as_deref()), (200, Some(tag)));
    first.set(
        &endpoint,
        parsed.etag.unwrap(),
        parsed.body,
        String::new(),
        NOW,
    );
    first.save(NOW);
    let file = dir.path().join("github").join(format!(
        "{}.etags.json",
        &hex::encode(Sha256::digest(REPO.as_bytes()))[..20]
    ));
    let saved: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&file).unwrap()).unwrap();
    assert!(
        saved.get(&endpoint).is_some(),
        "the ETag is saved under its endpoint"
    );

    let mut second = GithubEtagCache::new(dir.path(), "Owner/Repo");
    let entry = second.get(&endpoint, NOW + MINUTE).expect("saved ETag");
    assert_eq!((entry.etag.as_str(), entry.body.as_str()), (tag, payload));
    let not_modified = github_reply(&reply(304, "", None, 4000, "core")).unwrap();
    assert_eq!((not_modified.status, not_modified.body.as_str()), (304, ""));
    let call = github_call(&words(&[
        "api",
        "--include",
        "--method",
        "GET",
        &endpoint,
        "-H",
        &format!("If-None-Match: {}", entry.etag),
    ]));
    assert!(call.conditional && call.api == "rest");
}

#[test]
fn full_last_page_and_floor_guard_bypass_full_pages_and_stop_below_the_floor() {
    let ep = format!("repos/{REPO}/issues/7/comments?per_page=100");
    assert!(github_full_last_page(&ep, 100, ""));
    assert!(!github_full_last_page(&ep, 100, "page=2"));
    assert!(!github_full_last_page(&ep, 99, ""));
    assert!(github_full_last_page(
        &format!("repos/{REPO}/issues/7/comments"),
        30,
        ""
    ));

    let mut guard = GithubFloorGuard::new(500, &[], NOW);
    assert!(!guard.blocked("core", NOW));
    guard.observe(github_reply(&reply(200, "[]", None, 250, "core")).as_ref());
    assert!(guard.blocked("core", NOW));
    assert!(guard.stopped());
    assert!(
        !guard.blocked("graphql", NOW),
        "each rate resource has its own floor check"
    );
}

#[test]
fn call_purposes_and_a_real_304_reply_parse_as_expected() {
    let api = |method: &str, endpoint: &str| {
        words(&[
            "api",
            "--include",
            "--method",
            method,
            endpoint,
            "-H",
            "Accept: application/vnd.github+json",
        ])
    };
    for (args, purpose) in [
        (
            api("GET", "repos/owner/repo/issues/7/timeline?per_page=100"),
            "dependencies",
        ),
        (
            api(
                "GET",
                "repos/owner/repo/issues/7/dependencies/blocked_by?per_page=100",
            ),
            "dependencies",
        ),
        (
            api("PATCH", "repos/owner/repo/issues/comments/901"),
            "writes",
        ),
        (api("GET", "repos/owner/repo/issues/comments/901"), "claims"),
        (
            api("GET", "repos/owner/repo/pulls/9/reviews?per_page=100"),
            "pulls",
        ),
        (
            words(&[
                "pr",
                "view",
                "https://github.com/owner/repo/pull/9",
                "--json",
                "state",
            ]),
            "pulls",
        ),
        (words(&["pr", "create", "--repo", REPO]), "writes"),
        (
            api("GET", "repos/owner/repo/issues?state=open&per_page=100"),
            "issues",
        ),
        (
            words(&["api", "repos/owner/repo/issues/7/comments", "-f", "body=hi"]),
            "writes",
        ),
        (words(&["auth", "status"]), "setup"),
    ] {
        assert_eq!(github_purpose(&args), purpose, "{args:?}");
    }
    let real = "HTTP/2.0 304 Not Modified\r\nCache-Control: private, max-age=60, s-maxage=60\r\nEtag: \"29f5400c\"\r\nX-Ratelimit-Limit: 5000\r\nX-Ratelimit-Remaining: 4993\r\nX-Ratelimit-Reset: 1794036132\r\nX-Ratelimit-Resource: core\r\nX-Ratelimit-Used: 7\r\n\r\n";
    assert_eq!(
        github_reply(real),
        Some(GithubReply {
            status: 304,
            etag: Some("\"29f5400c\"".to_string()),
            link: None,
            rate: Some(GithubRate {
                resource: "core".into(),
                remaining: 4993,
                limit: Some(5000),
                reset_at: Some(1_794_036_132_000)
            }),
            body: String::new(),
        })
    );
    assert!(github_reply("not an HTTP reply").is_none());
}

fn usage(counted: usize, rates: &[(&str, u64, i64)]) -> GithubUsage {
    let mut by_purpose = BTreeMap::new();
    for p in ["issues", "claims", "dependencies"] {
        by_purpose.insert(p.to_string(), 1);
    }
    GithubUsage {
        calls: 3,
        rest: 2,
        graphql: 1,
        counted,
        conditional: 1,
        not_modified: 1,
        by_purpose,
        rate: rates
            .iter()
            .map(|(r, remaining, reset)| {
                (
                    r.to_string(),
                    RateObserved {
                        remaining: *remaining,
                        limit: Some(5000),
                        reset_at: *reset,
                        at: NOW - MINUTE,
                    },
                )
            })
            .collect(),
    }
}

#[test]
fn budget_states_and_the_status_line_report_share_floor_and_reserve() {
    let u = usage(
        1,
        &[
            ("core", 4993, NOW + 20 * MINUTE),
            ("graphql", 4800, NOW + 30 * MINUTE),
        ],
    );
    let normal = github_budget(&u, 30, 500);
    assert_eq!(
        (normal.state, normal.allowed, normal.used),
        ("normal", 1500, 1)
    );
    assert_eq!(
        github_budget(&usage(1500, &[("core", 4993, NOW + 20 * MINUTE)]), 30, 500).state,
        "low"
    );
    let graphql = github_budget(&u, 30, 4900);
    assert_eq!(
        (
            graphql.state,
            graphql.resource.as_deref(),
            graphql.remaining
        ),
        ("reserve", Some("graphql"), Some(4800))
    );
    assert_eq!(
        github_budget(&u, 30, 4995).resource.as_deref(),
        Some("core"),
        "the REST limit comes first"
    );
    let line = github_status_line(&u, &u, Some(&normal));
    for part in [
        "GitHub calls in the last hour: 3 (dependencies 1, claims 1, issues 1)",
        "1 of 1 conditional reads were 304 (100%)",
        "REST limit 4993 of 5000 left until 12:20Z",
        "budget normal",
        "used 1 of 1500 (30%)",
    ] {
        assert!(line.contains(part), "{part}: {line}");
    }
    let low = usage(1, &[("core", 120, NOW + 20 * MINUTE)]);
    let reserve = github_budget(&low, 30, 1000);
    let line = github_status_line(&low, &low, Some(&reserve));
    assert!(
        line.contains("budget reserve (120 REST calls left, below the floor of 1000)"),
        "{line}"
    );
}

#[test]
fn the_call_ledger_is_one_file_per_repository_and_names_the_repository() {
    let dir = tempfile::tempdir().unwrap();
    let ledger = GithubLedger::new(dir.path(), "Owner/Repo");
    let name = format!(
        "{}.jsonl",
        &hex::encode(Sha256::digest(b"owner/repo"))[..20]
    );
    assert_eq!(ledger.file(), dir.path().join("github").join(&name));
    for (api, status) in [("rest", 200), ("graphql", 200), ("rest", 404)] {
        ledger.record(GithubLedgerEntry {
            at: NOW,
            api: api.into(),
            purpose: "dependencies".into(),
            status: Some(status),
            conditional: None,
            resource: None,
            remaining: None,
            limit: None,
            reset_at: None,
            repo: None,
        });
    }
    let rows: Vec<(String, Option<u16>, Option<String>)> = ledger
        .read()
        .into_iter()
        .map(|e| (e.api, e.status, e.repo))
        .collect();
    let repo = Some("owner/repo".to_string());
    assert_eq!(
        rows,
        [
            ("rest".into(), Some(200), repo.clone()),
            ("graphql".into(), Some(200), repo.clone()),
            ("rest".into(), Some(404), repo)
        ]
    );
    assert_eq!(github_machine_entries(dir.path()).len(), 3);
    let names: Vec<String> = fs::read_dir(dir.path().join("github"))
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    assert_eq!(names, [name]);
    // Which repository a gh call names: endpoints, --repo and PR URLs; `gh api user` names none.
    assert_eq!(
        github_repository(&words(&["api", "--include", "repos/Owner/Repo/issues/7"])).as_deref(),
        Some("owner/repo")
    );
    assert_eq!(
        github_repository(&words(&[
            "pr",
            "view",
            "https://github.com/Owner/Repo/pull/9"
        ]))
        .as_deref(),
        Some("owner/repo")
    );
    assert_eq!(
        github_repository(&words(&["issue", "create", "--repo", "Owner/Repo"])).as_deref(),
        Some("owner/repo")
    );
    assert_eq!(github_repository(&words(&["api", "user"])), None);
    assert_eq!(
        github_call(&words(&[
            "api",
            "--include",
            "--method",
            "POST",
            "graphql",
            "--input",
            "-"
        ]))
        .api,
        "graphql"
    );
}

#[test]
fn the_state_root_honors_pdd_state_dir_xdg_home_and_an_explicit_root() {
    let env = |pairs: &[(&str, &str)]| -> BTreeMap<String, String> {
        pairs
            .iter()
            .map(|(k, v)| (k.to_string(), v.to_string()))
            .collect()
    };
    assert_eq!(
        github_state_root(
            &env(&[
                ("HOME", "/u/a"),
                ("PDD_STATE_DIR", "/custom/pdd-state"),
                ("XDG_STATE_HOME", "/xdg/state")
            ]),
            None
        ),
        PathBuf::from("/custom/pdd-state/autopilot")
    );
    assert_eq!(
        github_state_root(
            &env(&[("HOME", "/u/a"), ("XDG_STATE_HOME", "/xdg/state")]),
            None
        ),
        PathBuf::from("/xdg/state/pdd/autopilot")
    );
    assert_eq!(
        github_state_root(&env(&[("HOME", "/u/a")]), None),
        PathBuf::from("/u/a/.local/state/pdd/autopilot")
    );
    assert_eq!(
        github_state_root(
            &env(&[("HOME", "/u/a"), ("PDD_STATE_DIR", "/custom/pdd-state")]),
            Some(Path::new("/override/root"))
        ),
        PathBuf::from("/override/root")
    );
}
