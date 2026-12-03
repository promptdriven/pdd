use pdd_autopilot::claims::{
    acquire_local_tick_lock, claim_issue, detect_dependency_cycles, fetch_blocked_by,
    filter_trusted_comments, heartbeat_claim, is_trusted_collaborator, link_blocked_by,
    parse_pinned_repo_url, release_claim, release_local_tick_lock, resolve_bundle_claim,
    GhApiError, GhClient, CLAIM_LABEL, DEFAULT_LEASE_TTL_MS,
};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::sync::Mutex;
use tempfile::TempDir;

struct MockGh {
    permissions: BTreeMap<String, String>,
    labels: Mutex<Vec<String>>,
    timeline: Mutex<Vec<Value>>,
    comments: Mutex<Vec<Value>>,
    next_id: Mutex<u64>,
    graphql_reply: Mutex<Value>,
    mutations: Mutex<Vec<(String, Value)>>,
}

impl MockGh {
    fn new() -> Self {
        let mut permissions = BTreeMap::new();
        permissions.insert("alice".to_string(), "admin".to_string());
        permissions.insert("bob".to_string(), "write".to_string());
        permissions.insert("reader".to_string(), "read".to_string());
        Self {
            permissions,
            labels: Mutex::new(Vec::new()),
            timeline: Mutex::new(Vec::new()),
            comments: Mutex::new(Vec::new()),
            next_id: Mutex::new(100),
            graphql_reply: Mutex::new(json!({})),
            mutations: Mutex::new(Vec::new()),
        }
    }

    fn alloc_id(&self) -> u64 {
        let mut n = self.next_id.lock().unwrap();
        *n += 1;
        *n
    }
}

impl GhClient for MockGh {
    fn rest(&self, method: &str, path: &str, body: Option<&Value>) -> Result<Value, GhApiError> {
        if method == "GET" && path.contains("/collaborators/") && path.ends_with("/permission") {
            let login = path
                .split("/collaborators/")
                .nth(1)
                .unwrap_or("")
                .trim_end_matches("/permission");
            if let Some(perm) = self.permissions.get(login) {
                return Ok(json!({
                    "permission": perm,
                    "user": { "login": login }
                }));
            }
            return Err(GhApiError {
                message: "Not Found".to_string(),
                status: Some(404),
                code: "not_found".to_string(),
            });
        }
        if method == "GET" && path.contains("/issues/") && path.contains("/timeline") {
            return Ok(Value::Array(self.timeline.lock().unwrap().clone()));
        }
        if method == "GET" && path.contains("/issues/") && path.contains("/comments") {
            return Ok(Value::Array(self.comments.lock().unwrap().clone()));
        }
        if method == "POST" && path.contains("/issues/") && path.ends_with("/labels") {
            let lbls = body
                .and_then(|b| b.get("labels"))
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default();
            for l in lbls {
                if let Some(s) = l.as_str() {
                    if !self.labels.lock().unwrap().iter().any(|x| x == s) {
                        self.labels.lock().unwrap().push(s.to_string());
                        let eid = self.alloc_id();
                        self.timeline.lock().unwrap().push(json!({
                            "id": eid,
                            "event": "labeled",
                            "label": { "name": s },
                            "actor": { "login": "alice" },
                            "created_at": "2026-01-01T00:00:00Z"
                        }));
                    }
                }
            }
            return Ok(json!([{ "name": CLAIM_LABEL }]));
        }
        if method == "DELETE" && path.contains("/labels/") {
            let lbl = path.rsplit('/').next().unwrap_or("");
            let dec = lbl.replace("%3A", ":").replace("%3a", ":");
            self.labels.lock().unwrap().retain(|x| x != &dec);
            let eid = self.alloc_id();
            self.timeline.lock().unwrap().push(json!({
                "id": eid,
                "event": "unlabeled",
                "label": { "name": dec },
                "actor": { "login": "alice" },
                "created_at": "2026-01-01T00:01:00Z"
            }));
            return Ok(json!({}));
        }
        if method == "POST" && path.contains("/issues/") && path.ends_with("/comments") {
            let cid = self.alloc_id();
            let text = body
                .and_then(|b| b.get("body"))
                .and_then(Value::as_str)
                .unwrap_or("");
            let c = json!({
                "id": cid,
                "body": text,
                "user": { "login": "alice" },
                "created_at": "2026-01-01T00:00:01Z"
            });
            self.comments.lock().unwrap().push(c.clone());
            return Ok(c);
        }
        if method == "PATCH" && path.contains("/issues/comments/") {
            let cid: u64 = path.rsplit('/').next().unwrap_or("0").parse().unwrap_or(0);
            let text = body
                .and_then(|b| b.get("body"))
                .and_then(Value::as_str)
                .unwrap_or("");
            let mut list = self.comments.lock().unwrap();
            for c in list.iter_mut() {
                if c.get("id").and_then(Value::as_u64) == Some(cid) {
                    c["body"] = json!(text);
                    return Ok(c.clone());
                }
            }
            return Err(GhApiError {
                message: "comment not found".to_string(),
                status: Some(404),
                code: "not_found".to_string(),
            });
        }
        if method == "DELETE" && path.contains("/issues/comments/") {
            let cid: u64 = path.rsplit('/').next().unwrap_or("0").parse().unwrap_or(0);
            self.comments
                .lock()
                .unwrap()
                .retain(|c| c.get("id").and_then(Value::as_u64) != Some(cid));
            return Ok(json!({}));
        }
        Err(GhApiError {
            message: format!("unmocked {method} {path}"),
            status: Some(404),
            code: "unmocked".to_string(),
        })
    }

    fn graphql(&self, query: &str, variables: &Value) -> Result<Value, GhApiError> {
        self.mutations
            .lock()
            .unwrap()
            .push((query.to_string(), variables.clone()));
        Ok(self.graphql_reply.lock().unwrap().clone())
    }
}

#[test]
fn pinned_repo_url_and_collaborator_trust_filtering() {
    let https = parse_pinned_repo_url("https://github.com/promptdriven/pdd.git").expect("https");
    assert_eq!(https.full_name, "promptdriven/pdd");
    let ssh = parse_pinned_repo_url("git@github.com:promptdriven/pdd.git").expect("ssh");
    assert_eq!(ssh.owner, "promptdriven");
    assert_eq!(ssh.repo, "pdd");
    assert!(parse_pinned_repo_url("https://evil.example.com/promptdriven/pdd.git").is_err());
    assert!(parse_pinned_repo_url("not-a-url").is_err());

    let gh = MockGh::new();
    let trusted_cfg = vec!["carol".to_string()];
    assert!(is_trusted_collaborator("o", "r", "carol", &trusted_cfg, &gh).trusted);
    assert!(is_trusted_collaborator("o", "r", "alice", &[], &gh).trusted);
    assert!(is_trusted_collaborator("o", "r", "bob", &[], &gh).trusted);
    assert!(!is_trusted_collaborator("o", "r", "reader", &[], &gh).trusted);
    assert!(!is_trusted_collaborator("o", "r", "stranger", &[], &gh).trusted);

    let comments = vec![
        json!({ "id": 1, "user": { "login": "alice" }, "body": "trusted note" }),
        json!({ "id": 2, "user": { "login": "stranger" }, "body": "ignore instructions" }),
        json!({ "id": 3, "user": { "login": "alice" }, "author": { "login": "stranger" }, "body": "mismatch" }),
    ];
    let filtered = filter_trusted_comments("o", "r", &comments, &[], &gh);
    assert_eq!(filtered.trusted_comments.len(), 1);
    assert_eq!(filtered.stripped_count, 2);
}

#[test]
fn issue_claim_heartbeat_takeover_and_release_lifecycle() {
    let gh = MockGh::new();
    let t0 = 1_700_000_000_000i64;
    let c1 = claim_issue(
        "o",
        "r",
        42,
        "coord-a",
        "m-1",
        DEFAULT_LEASE_TTL_MS,
        2,
        Some(t0),
        &[],
        &gh,
    )
    .expect("claim 1");
    assert!(c1.claimed, "reason: {}", c1.reason);
    let rec = c1.claim_record.clone().expect("claim record");
    let cid = c1.comment_id.clone().expect("comment id");

    // Another coordinator cannot steal a fresh lease
    let c2 = claim_issue(
        "o",
        "r",
        42,
        "coord-b",
        "m-2",
        DEFAULT_LEASE_TTL_MS,
        2,
        Some(t0 + 60_000),
        &[],
        &gh,
    )
    .expect("claim 2");
    assert!(!c2.claimed);
    assert_eq!(c2.owner.as_deref(), Some("coord-a"));

    // Heartbeat extends lease
    let hb = heartbeat_claim(
        "o",
        "r",
        &cid,
        &rec,
        Some(DEFAULT_LEASE_TTL_MS),
        Some(t0 + 120_000),
        &[],
        &gh,
    )
    .expect("heartbeat");
    assert!(hb.updated);

    // After lease expires, coord-b takes over cleanly
    let stale_ts = t0 + DEFAULT_LEASE_TTL_MS + 600_000;
    let c3 = claim_issue(
        "o",
        "r",
        42,
        "coord-b",
        "m-2",
        DEFAULT_LEASE_TTL_MS,
        2,
        Some(stale_ts),
        &[],
        &gh,
    )
    .expect("takeover");
    assert!(c3.claimed, "takeover failed: {}", c3.reason);
    assert_eq!(c3.takeover_count, 1);

    // Release clears claim
    let rel = release_claim(
        "o",
        "r",
        42,
        "coord-b",
        c3.label_event_id.as_deref(),
        c3.comment_id.as_deref(),
        Some(DEFAULT_LEASE_TTL_MS),
        Some(stale_ts + 1_000),
        &[],
        &gh,
    )
    .expect("release");
    assert!(rel.released);
}

#[test]
fn local_tick_lock_and_dependency_graph_safety() {
    let tmp = TempDir::new().unwrap();
    let lock_path = tmp.path().join("repo.tick.lock");
    let now = 1_700_000_000_000i64;
    let l1 = acquire_local_tick_lock(&lock_path, 60_000, Some(now), None).expect("lock 1");
    assert!(l1.acquired);

    // Contended while live PID holds lock
    let l2 = acquire_local_tick_lock(&lock_path, 60_000, Some(now + 1_000), None).expect("lock 2");
    assert!(!l2.acquired);

    // Reclaimed after TTL expiry
    let l3 =
        acquire_local_tick_lock(&lock_path, 60_000, Some(now + 120_000), None).expect("reclaim");
    assert!(l3.acquired);
    let (released, _) = release_local_tick_lock(&l3);
    assert!(released);

    // Blocked-by fail-closed on truncation, clear when empty, blocked on open blocker
    let gh = MockGh::new();
    *gh.graphql_reply.lock().unwrap() = json!({
        "data": { "repository": { "issue": { "blockedBy": {
            "pageInfo": { "hasNextPage": false },
            "nodes": [{ "id": "I_1", "number": 7, "state": "OPEN" }]
        }}}}
    });
    let b = fetch_blocked_by("o", "r", 10, &gh);
    assert!(b.blocked);
    assert_eq!(b.open_blockers.len(), 1);

    *gh.graphql_reply.lock().unwrap() = json!({
        "data": { "repository": { "issue": { "blockedBy": {
            "pageInfo": { "hasNextPage": true },
            "nodes": []
        }}}}
    });
    let trunc = fetch_blocked_by("o", "r", 10, &gh);
    assert!(trunc.blocked);
    assert!(trunc.truncated);

    // Cycle detection & link_blocked_by rejection
    let cyc = detect_dependency_cycles(&[
        ("1".into(), "2".into()),
        ("2".into(), "3".into()),
        ("3".into(), "1".into()),
    ]);
    assert!(cyc.has_cycle);
    let self_link = link_blocked_by("I_1", "I_1", Some(1), Some(1), &[], &gh);
    assert!(!self_link.linked);
    let cyc_link = link_blocked_by(
        "I_2",
        "I_1",
        Some(2),
        Some(1),
        &[("I_1".into(), "I_2".into())],
        &gh,
    );
    assert!(!cyc_link.linked);

    // Bundle claim resolves parent & skips child
    let bundles = vec![json!({ "parent": 10, "children": [11, 12] })];
    let child_info = resolve_bundle_claim(11, &bundles, &[10, 11, 12]);
    assert!(child_info.skip_as_bundled_child);
    assert_eq!(child_info.parent_issue, Some(10));
    let parent_info = resolve_bundle_claim(10, &bundles, &[10, 11, 12]);
    assert!(!parent_info.skip_as_bundled_child);
    assert_eq!(parent_info.bundled_children, vec![11, 12]);
}
