//! Native tests for `pdd-graph`: issue dependency DAG, cycle detection,
//! topological waves, projection, and HTML/view rendering.

use pdd_graph::dag::{
    issue_key, project_issue_graph, topological_waves, would_create_cycle, DependencySnapshot,
    SnapshotEdge, SnapshotIssue,
};
use pdd_graph::view::{render_issue_graph, RenderGraphInput};

fn make_issue(repo: &str, number: u64, title: &str) -> SnapshotIssue {
    SnapshotIssue {
        key: format!("https://github.com/{repo}/issues/{number}"),
        node_id: format!("I_{number}"),
        title: title.to_string(),
        revision: "rev1".to_string(),
        state: "open".to_string(),
        authority: "trusted".to_string(),
        conditions: vec![],
        execution: "idle".to_string(),
        holds: vec![],
        assignees: Some(vec![]),
        condition_sources: None,
    }
}

#[test]
fn issue_key_cycle_detection_and_topological_waves() {
    assert_eq!(
        issue_key("https://github.com/Acme/Repo/issues/42").as_deref(),
        Some("https://github.com/acme/repo/issues/42")
    );
    assert!(issue_key("Acme/Repo#42").is_none());
    assert!(issue_key("not-an-issue").is_none());

    let k1 = "https://github.com/acme/app/issues/1";
    let k2 = "https://github.com/acme/app/issues/2";
    let k3 = "https://github.com/acme/app/issues/3";
    let k4 = "https://github.com/acme/app/issues/4";
    let edges = vec![
        SnapshotEdge {
            dependent: k2.to_string(),
            blocker: k1.to_string(),
        },
        SnapshotEdge {
            dependent: k3.to_string(),
            blocker: k2.to_string(),
        },
    ];
    assert!(would_create_cycle(&edges, k1, k3));
    assert!(!would_create_cycle(&edges, k4, k3));

    let keys = vec![k1.to_string(), k2.to_string(), k3.to_string()];
    let waves = topological_waves(&keys, &edges);
    assert!(waves.cyclic.is_empty());
    assert_eq!(waves.waves.len(), 3);
    assert_eq!(waves.waves[0], vec![k1]);
    assert_eq!(waves.waves[1], vec![k2]);
    assert_eq!(waves.waves[2], vec![k3]);
}

#[test]
fn project_and_render_issue_graph_view() {
    let k1 = "https://github.com/acme/app/issues/1";
    let k2 = "https://github.com/acme/app/issues/2";
    let snapshot = DependencySnapshot {
        repository: "acme/app".to_string(),
        captured_at: "2026-11-18T10:00:00Z".to_string(),
        complete: true,
        issues: vec![
            make_issue("acme/app", 1, "Foundation API"),
            make_issue("acme/app", 2, "CLI Wiring"),
        ],
        edges: vec![SnapshotEdge {
            dependent: k2.to_string(),
            blocker: k1.to_string(),
        }],
        reviews: vec![],
        impacts: vec![],
        inputs: vec![],
        coverage: None,
        warnings: vec![],
    };

    let projected = project_issue_graph(&snapshot).expect("project graph");
    assert_eq!(projected.nodes.len(), 2);
    assert_eq!(projected.edges.len(), 1);

    let view = render_issue_graph(&RenderGraphInput {
        graph: Some(&projected),
        repository: "acme/app",
        query: "",
        filter: "all",
        selected: k1,
        sync: "live",
        last_sync: "2026-11-18T10:00:00Z",
        warnings: &[],
    });
    assert!(view.html.contains("Foundation API"));
    assert_eq!(view.visible.len(), 2);

    // Non-canonical issue key fails closed with invalid-snapshot.
    let mut bad = snapshot;
    bad.issues[0].key = "acme/app#1".to_string();
    assert_eq!(project_issue_graph(&bad).unwrap_err(), "invalid-snapshot");
}

#[test]
fn cached_graph_json_loads_minimal_0154_fixture_and_matches_issue() {
    use pdd_graph::cli::{run_issue_graph, NativeGraphCliPorts, RunGraphInput};
    use std::collections::BTreeMap;
    use std::fs;
    use tempfile::tempdir;

    let tmp = tempdir().unwrap();
    let home = tmp.path().join("home");
    let cache_path = home
        .join(".cache")
        .join("pdd")
        .join("graph")
        .join("example")
        .join("cli-fixture.json");
    fs::create_dir_all(cache_path.parent().unwrap()).unwrap();
    fs::write(
        &cache_path,
        r#"{
  "lastSync": "2026-11-18T12:00:00Z",
  "graph": {
    "repository": "example/cli-fixture",
    "capturedAt": "2026-11-18T12:00:00Z",
    "nodes": [
      {
        "key": "https://github.com/example/cli-fixture/issues/1",
        "title": "Root E2E issue",
        "dependencyState": "ready",
        "reviewState": "current",
        "executionState": "idle",
        "eligible": true,
        "reasons": [],
        "blockers": [],
        "facts": []
      }
    ],
    "edges": []
  }
}"#,
    )
    .unwrap();

    let mut env = BTreeMap::new();
    env.insert("HOME".to_string(), home.to_string_lossy().into_owned());
    let ports = NativeGraphCliPorts::new(env);
    let res = run_issue_graph(
        &RunGraphInput {
            cwd: tmp.path(),
            repository: Some("example/cli-fixture"),
            issue: Some("1"),
            open: false,
        },
        &ports,
    );
    assert_eq!(res.exit_code, 0, "msg={}", res.message);
    assert!(
        res.message.contains("Root E2E issue"),
        "expected title in output: {}",
        res.message
    );
    assert!(
        res.message.contains("no recorded open blocker"),
        "expected eligible note in output: {}",
        res.message
    );
    assert!(
        !res.message.contains("Selected issue is absent or unknown"),
        "unexpected absent message: {}",
        res.message
    );
}

#[test]
fn empty_graph_view_points_to_autopilot_cluster_0157() {
    let view = render_issue_graph(&RenderGraphInput {
        graph: None,
        repository: "acme/app",
        query: "",
        filter: "all",
        selected: "",
        sync: "offline",
        last_sync: "",
        warnings: &[],
    });
    assert!(view.html.contains("Autopilot cluster"));
    assert!(view.html.contains("pdd autopilot cluster"));
    assert!(!view.html.contains("pdd autopilot intake"));
}
