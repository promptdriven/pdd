//! Regression test for P1-17: `pdd graph --open` keeps the loopback HTTP viewer server alive
//! serving `/`, `/view.mjs`, and `/data` instead of dropping the thread handle and exiting immediately.

use pdd_graph::cli::{
    start_loopback_viewer_server_with_options, GraphCliPorts, NativeGraphCliPorts,
    ViewerServerOptions,
};
use std::collections::BTreeMap;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::sync::atomic::Ordering;
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

fn http_get(host_port: &str, path: &str, host_header: &str) -> String {
    let mut stream = TcpStream::connect(host_port).expect("connect loopback viewer");
    stream
        .set_read_timeout(Some(Duration::from_secs(3)))
        .unwrap();
    let req = format!("GET {path} HTTP/1.1\r\nHost: {host_header}\r\nConnection: close\r\n\r\n");
    stream.write_all(req.as_bytes()).unwrap();
    stream.flush().unwrap();
    let mut out = String::new();
    let _ = stream.read_to_string(&mut out);
    out
}

#[test]
fn p1_17_loopback_viewer_stays_alive_serves_assets_and_stops_cleanly() {
    let tmp = tempdir().unwrap();
    let env = BTreeMap::new();
    let (url, handle, stop) = start_loopback_viewer_server_with_options(
        tmp.path().to_path_buf(),
        "owner/repo".to_string(),
        "42".to_string(),
        env,
        ViewerServerOptions {
            idle_timeout: Duration::from_secs(5),
            initial_timeout: Duration::from_secs(5),
            max_requests: Some(4),
            stop_signal: None,
        },
    )
    .expect("start loopback viewer");

    let host_port = url
        .trim_start_matches("http://")
        .trim_end_matches('/')
        .to_string();

    // Sleep briefly to prove the server remains alive after startup.
    thread::sleep(Duration::from_millis(60));

    // 1. Wrong Host header is rejected with 403 Forbidden.
    let bad = http_get(&host_port, "/", "evil.example.com");
    assert!(bad.starts_with("HTTP/1.1 403"), "expected 403, got: {bad}");

    // 2. GET / serves HTML page with embedded graph-state JSON & /view.mjs script tag.
    let root = http_get(&host_port, "/", &host_port);
    assert!(root.starts_with("HTTP/1.1 200"), "expected 200: {root}");
    assert!(root.contains("text/html; charset=utf-8"));
    assert!(root.contains("id=\"graph-state\""));
    assert!(root.contains("/view.mjs"));

    // 3. GET /view.mjs serves JavaScript module.
    let js = http_get(&host_port, "/view.mjs", &host_port);
    assert!(js.starts_with("HTTP/1.1 200"));
    assert!(js.contains("text/javascript"));

    // 4. GET /data serves JSON view state (reaches max_requests = 4 and shuts down cleanly).
    let data = http_get(&host_port, "/data", &host_port);
    assert!(data.starts_with("HTTP/1.1 200"));
    assert!(data.contains("application/json"));

    stop.store(true, Ordering::SeqCst);
    handle.join().expect("server thread exited cleanly");
}

#[test]
fn p1_17_native_open_viewer_blocks_until_idle_timeout_instead_of_exiting_immediately() {
    let tmp = tempdir().unwrap();
    let mut env = BTreeMap::new();
    env.insert("PDD_GRAPH_VIEWER_NO_LAUNCH".to_string(), "1".to_string());
    env.insert("PDD_GRAPH_VIEWER_INITIAL_MS".to_string(), "250".to_string());
    env.insert("PDD_GRAPH_VIEWER_IDLE_MS".to_string(), "150".to_string());

    let ports = NativeGraphCliPorts::new(env);
    let started = Instant::now();
    let res = ports
        .open_viewer(tmp.path(), "owner/repo", "", "null")
        .expect("open_viewer ok");
    let elapsed = started.elapsed();

    assert!(res.url.starts_with("http://127.0.0.1:"));
    assert!(
        elapsed >= Duration::from_millis(200),
        "open_viewer must stay alive serving until idle timeout instead of exiting immediately (elapsed={elapsed:?})"
    );
}
