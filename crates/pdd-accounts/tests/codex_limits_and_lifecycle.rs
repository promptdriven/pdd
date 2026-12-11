//! Native Rust tests for `cloud::codex_limits` and `core::process_lifecycle`
//! porting `test/codex-limits.test.mjs` and `test/process-lifecycle.test.mjs`.

use pdd_accounts::cloud::codex_limits::{
    parse_codex_limits, parse_codex_usage_windows, read_codex_limits, read_codex_usage_windows,
};
use pdd_accounts::core::process_lifecycle::{
    descendants, parse_process_table, same_process, terminate_captured, ProcessLifecyclePorts,
    ProcessList, ProcessRow,
};
use serde_json::json;
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::time::Instant;
use tempfile::tempdir;

fn write_executable_script(dir: &std::path::Path, name: &str, body: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, body).unwrap();
    fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
    p
}

#[test]
fn parse_codex_limits_handles_healthy_5h_weekly_pro_and_spend_control() {
    let healthy = json!({
        "rateLimitsByLimitId": {
            "codex": {
                "primary": { "usedPercent": 42, "windowDurationMins": 300, "resetsAt": 1_800_000_000 },
                "secondary": { "usedPercent": 60, "windowDurationMins": 10_080, "resetsAt": 1_800_500_000 }
            }
        }
    });
    let res = parse_codex_limits(&healthy, None);
    assert_eq!(res.state(), "healthy");
    assert_eq!(res.reset_at(), None);
    assert_eq!(res.used_percent(), Some(60.0));

    let win = parse_codex_usage_windows(&healthy, None);
    assert_eq!(win.state(), "healthy");
    assert_eq!(win.five_hour_used_percent(), Some(42.0));
    assert_eq!(win.weekly_used_percent(), Some(60.0));
    assert!(win.five_hour_reset_at().is_some());
    assert!(win.weekly_reset_at().is_some());
    assert!(!win.limit_reached());

    // Default weekly stop at 97% marks limited
    let weekly_97 = json!({
        "rateLimits": {
            "primary": { "usedPercent": 15, "windowDurationMins": 300, "resetsAt": 1_800_000_100 },
            "secondary": { "usedPercent": 97, "windowDurationMins": 10_080, "resetsAt": 1_800_600_000 }
        }
    });
    let lim = parse_codex_limits(&weekly_97, None);
    assert_eq!(lim.state(), "limited");
    assert_eq!(lim.reset_at(), Some(1_800_600_000_000));
    assert_eq!(
        parse_codex_limits(&weekly_97, Some(99.0)).state(),
        "healthy"
    );

    // 5-hour 100% triggers limited even if weekly is low
    let five_full = json!({
        "rateLimits": {
            "primary": { "usedPercent": 100, "windowDurationMins": 300, "resetsAt": 1_800_001_000 },
            "secondary": { "usedPercent": 10, "windowDurationMins": 10_080, "resetsAt": 1_800_900_000 }
        }
    });
    let lim5 = parse_codex_limits(&five_full, None);
    assert_eq!(lim5.state(), "limited");
    assert_eq!(lim5.reset_at(), Some(1_800_001_000_000));

    // Pro account with single primary window (no windowDurationMins, no secondary) treated as weekly
    let pro_single = json!({
        "planType": "pro",
        "rateLimits": {
            "primary": { "usedPercent": 97, "resetsAt": 1_800_700_000 }
        }
    });
    let pro_res = parse_codex_limits(&pro_single, None);
    assert_eq!(pro_res.state(), "limited");
    let pro_win = parse_codex_usage_windows(&pro_single, Some(97.0));
    assert_eq!(pro_win.five_hour_used_percent(), None);
    assert_eq!(pro_win.weekly_used_percent(), Some(97.0));

    // spendControlReached with empty windows still reports limited
    let spend = json!({
        "spendControlReached": true,
        "rateLimits": {}
    });
    assert_eq!(parse_codex_limits(&spend, None).state(), "limited");

    // Invalid negative usedPercent or missing bucket -> unknown
    let bad = json!({
        "rateLimits": {
            "primary": { "usedPercent": -5, "resetsAt": 1_800_000_000 }
        }
    });
    assert_eq!(parse_codex_limits(&bad, None).state(), "unknown");
    assert_eq!(parse_codex_limits(&json!({}), None).state(), "unknown");
}

#[test]
fn read_codex_limits_performs_stdio_jsonrpc_handshake_and_bounded_cleanup() {
    let tmp = tempdir().unwrap();
    let fake_codex = write_executable_script(
        tmp.path(),
        "fake-codex",
        r#"#!/bin/sh
if [ "$1" = "app-server" ]; then
  # Spawn a background sleeper inheriting stdout to verify bounded cleanup never hangs
  (sleep 30) &
  while IFS= read -r line; do
    case "$line" in
      *'"initialize"'*)
        printf '%s\n' '{"id":1,"result":{"serverInfo":{"name":"fake-codex"}}}'
        ;;
      *'"account/rateLimits/read"'*)
        printf '%s\n' '{"id":2,"result":{"rateLimitsByLimitId":{"codex":{"primary":{"usedPercent":25,"windowDurationMins":300,"resetsAt":1800000100},"secondary":{"usedPercent":98,"windowDurationMins":10080,"resetsAt":1800600000}}}}}'
        ;;
    esac
  done
  exit 0
fi
exit 1
"#,
    );

    let mut env = BTreeMap::new();
    env.insert(
        "PATH".to_string(),
        std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".to_string()),
    );

    let started = Instant::now();
    let res = read_codex_limits(
        fake_codex.to_str().unwrap(),
        tmp.path(),
        &env,
        Some(97.0),
        5000,
    );
    let elapsed = started.elapsed();
    assert_eq!(res.state(), "limited");
    assert_eq!(res.reset_at(), Some(1_800_600_000_000));
    assert!(
        elapsed.as_secs() < 4,
        "cleanup hung on inherited-pipe descendant: {elapsed:?}"
    );

    let win = read_codex_usage_windows(
        fake_codex.to_str().unwrap(),
        tmp.path(),
        &env,
        Some(100.0),
        5000,
    );
    assert_eq!(win.state(), "healthy");
    assert_eq!(win.five_hour_used_percent(), Some(25.0));
    assert_eq!(win.weekly_used_percent(), Some(98.0));

    // Malformed output returns unknown quickly
    let bad_codex =
        write_executable_script(tmp.path(), "bad-codex", "#!/bin/sh\necho 'not-json'\n");
    let bad_res = read_codex_limits(bad_codex.to_str().unwrap(), tmp.path(), &env, None, 2000);
    assert_eq!(bad_res.state(), "unknown");
}

#[test]
fn process_lifecycle_parses_table_finds_descendants_and_guards_pid_reuse() {
    let raw = "\
  100    1  100  1024 Mon Jan  1 10:00:00 2026 /usr/bin/node server.js
  101  100  100   512 Mon Jan  1 10:00:01 2026 /bin/sh -c worker
  102  101  100   256 Mon Jan  1 10:00:02 2026 /usr/bin/python worker.py
  200    1  200  2048 Mon Jan  1 10:00:00 2026 /usr/bin/unrelated
";
    let rows = parse_process_table(raw).expect("valid ps table");
    assert_eq!(rows.len(), 4);
    assert_eq!(rows[0].pid(), 100);
    assert_eq!(rows[0].pgid(), 100);
    assert_eq!(rows[0].args(), "/usr/bin/node server.js");

    let tree = descendants(&rows, &[rows[0].clone()]);
    assert!(!tree.incomplete());
    let pids: Vec<u32> = tree.rows().iter().map(ProcessRow::pid).collect();
    assert_eq!(pids, vec![100, 101, 102]);

    let same = ProcessRow::new(
        100,
        1,
        100,
        1024,
        "Mon Jan  1 10:00:00 2026",
        "/usr/bin/node server.js",
    );
    let reused = ProcessRow::new(
        100,
        1,
        100,
        1024,
        "Mon Jan  1 10:05:00 2026",
        "/usr/bin/other",
    );
    assert!(same_process(&rows[0], &same));
    assert!(!same_process(&rows[0], &reused));

    // Mock ports testing PID reuse protection & escalation
    struct MockPorts {
        snapshots: Vec<Vec<ProcessRow>>,
        idx: usize,
        signals: Vec<(i32, String)>,
    }
    impl ProcessLifecyclePorts for MockPorts {
        fn list(&mut self) -> Option<ProcessList> {
            let snap = if self.idx < self.snapshots.len() {
                let s = self.snapshots[self.idx].clone();
                self.idx += 1;
                s
            } else {
                self.snapshots.last().cloned().unwrap_or_default()
            };
            Some(ProcessList::new(snap, false))
        }
        fn signal(&mut self, target: i32, sig: &str) -> Result<(), String> {
            self.signals.push((target, sig.to_string()));
            Ok(())
        }
        fn sleep(&mut self, _ms: u64) {}
        fn grace_ms(&self) -> u64 {
            200
        }
        fn poll_ms(&self) -> u64 {
            100
        }
    }

    // Case 1: PID 100 was already reused before SIGTERM -> must NOT signal PID 100!
    let mut ports_reused = MockPorts {
        snapshots: vec![vec![reused.clone()]],
        idx: 0,
        signals: Vec::new(),
    };
    let cap1 = ProcessList::new(vec![rows[0].clone()], false);
    let res1 = terminate_captured(&cap1, &mut ports_reused);
    assert!(res1.confirmed());
    assert!(ports_reused.signals.is_empty());

    // Case 2: Stubborn process ignores SIGTERM -> escalates to SIGKILL, then exits
    let mut ports_kill = MockPorts {
        snapshots: vec![
            vec![rows[0].clone()],
            vec![rows[0].clone()],
            vec![rows[0].clone()],
            vec![rows[0].clone()],
            vec![rows[0].clone()],
            vec![],
        ],
        idx: 0,
        signals: Vec::new(),
    };
    let cap2 = ProcessList::new(vec![rows[0].clone()], false);
    let res2 = terminate_captured(&cap2, &mut ports_kill);
    assert!(res2.confirmed());
    assert!(ports_kill
        .signals
        .iter()
        .any(|(t, s)| *t == 100 && s == "SIGTERM"));
    assert!(ports_kill
        .signals
        .iter()
        .any(|(t, s)| *t == 100 && s == "SIGKILL"));

    // Case 3: live process-group leader with extra group member signals negative pgid (-100)
    let leader = ProcessRow::new(
        100,
        1,
        100,
        1024,
        "Mon Jan  1 10:00:00 2026",
        "/usr/bin/node server.js",
    );
    let member = ProcessRow::new(
        105,
        1,
        100,
        512,
        "Mon Jan  1 10:00:01 2026",
        "/usr/bin/node child.js",
    );
    let mut ports_group = MockPorts {
        snapshots: vec![
            vec![leader.clone(), member.clone()],
            vec![leader.clone(), member.clone()],
            vec![leader.clone(), member],
            vec![],
        ],
        idx: 0,
        signals: Vec::new(),
    };
    let cap3 = ProcessList::new(vec![leader], false);
    let res3 = terminate_captured(&cap3, &mut ports_group);
    assert!(res3.confirmed());
    assert!(ports_group
        .signals
        .iter()
        .any(|(t, s)| *t == -100 && s == "SIGTERM"));
}

#[path = "support/codex_exec_failover.rs"]
mod codex_exec_failover;
