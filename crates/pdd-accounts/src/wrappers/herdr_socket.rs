// Prompt: prompts/cli/herdr-resume-socket.prompt.md

use super::herdr::Pane;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{self, Read};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

const HOOK: &str = "--pdd-herdr-session-start";
const DELAY: Duration = Duration::from_millis(500);

pub(super) fn report_resume(env: &BTreeMap<String, String>, agent: &str, id: &str) {
    let Some(pane) = Pane::from_env(env) else {
        return;
    };
    let Some(line) = request(&pane, agent, id) else {
        return;
    };
    let socket = pane.socket.to_owned();
    let _ = std::thread::Builder::new().spawn(move || send(&socket, &line));
}

fn request(pane: &Pane<'_>, agent: &str, id: &str) -> Option<String> {
    let argv = pane.resume_argv(agent, id)?;
    let seq = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .ok()?
        .as_nanos() as u64;
    let source = format!("pdd:{agent}");
    let message = json!({
        "id": format!("{source}:{seq}"), "method": "pane.report_agent_session",
        "params": {"pane_id": pane.id, "agent":agent, "source":source, "seq":seq, "resume_argv":argv}
    });
    Some(format!("{message}\n"))
}

#[cfg(unix)]
fn send(socket: &str, line: &str) {
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::net::UnixStream;

    fn attempt(socket: &str, line: &str) -> io::Result<bool> {
        let mut stream = UnixStream::connect(socket)?;
        stream.set_read_timeout(Some(DELAY))?;
        stream.set_write_timeout(Some(DELAY))?;
        stream.write_all(line.as_bytes())?;
        let mut reply = String::new();
        BufReader::new(stream.take(64 * 1024)).read_line(&mut reply)?;
        let value: Value = serde_json::from_str(&reply)?;
        Ok(value.pointer("/error/code").and_then(Value::as_str) == Some("resume_not_accepted"))
    }

    for n in 0..6 {
        if !matches!(attempt(socket, line), Ok(true)) || n == 5 {
            break;
        }
        std::thread::sleep(DELAY);
    }
}

#[cfg(not(unix))]
fn send(_: &str, _: &str) {}

// The provider runs this private command with the event on stdin. Keep stdin
// open on fd 3 because a background shell command otherwise reads /dev/null.
pub(super) fn append_hook(settings: &mut Value, agent: &str) -> Option<()> {
    let exe = std::env::current_exe().ok()?;
    let path = exe.to_str()?.replace('\'', "'\\''");
    let subcommand = if exe.file_stem()?.to_str()? == format!("pdd-{agent}") {
        String::new()
    } else {
        format!(" {agent}")
    };
    let command = format!("exec 3<&0; '{path}'{subcommand} {HOOK} <&3 >/dev/null 2>&1 &");
    let hooks = settings
        .as_object_mut()?
        .entry("hooks")
        .or_insert_with(|| json!({}));
    let starts = hooks
        .as_object_mut()?
        .entry("SessionStart")
        .or_insert_with(|| json!([]));
    starts
        .as_array_mut()?
        .push(json!({"hooks":[{"type":"command","command":command}]}));
    Some(())
}

pub(super) fn handle_hook(args: &[String], env: &BTreeMap<String, String>, agent: &str) -> bool {
    if args != [HOOK] {
        return false;
    }
    if env.get("HERDR_PDD_WRAPPER").map(String::as_str) != Some(agent) {
        return true;
    }
    if let Some(pane) = Pane::from_env(env) {
        if let Ok(event) = serde_json::from_reader::<_, Value>(io::stdin().take(1024 * 1024)) {
            if let Some(line) = event["session_id"]
                .as_str()
                .and_then(|id| request(&pane, agent, id))
            {
                send(pane.socket, &line);
            }
        }
    }
    true
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::net::UnixListener;
    use std::time::Instant;

    const PENDING: &str = r#"{"error":{"code":"resume_not_accepted"}}"#;

    fn exchanges(replies: &[&str]) -> Vec<String> {
        let dir = tempfile::tempdir().unwrap();
        let socket = dir.path().join("pane.sock");
        let listener = UnixListener::bind(&socket).unwrap();
        listener.set_nonblocking(true).unwrap();
        let pane = Pane {
            socket: socket.to_str().unwrap(),
            id: "pane-1",
        };
        let line = request(&pane, "claude", "claude-42").unwrap();
        let start = Instant::now();
        let client = std::thread::spawn(move || send(socket.to_str().unwrap(), &line));
        let mut lines = Vec::new();
        while !client.is_finished() {
            assert!(start.elapsed() < Duration::from_secs(8));
            match listener.accept() {
                Ok((mut stream, _)) => {
                    stream
                        .set_read_timeout(Some(Duration::from_secs(1)))
                        .unwrap();
                    let mut line = String::new();
                    BufReader::new(&stream).read_line(&mut line).unwrap();
                    assert!(line.ends_with('\n'));
                    assert!(start.elapsed() >= Duration::from_millis(500) * lines.len() as u32);
                    writeln!(stream, "{}", replies[lines.len()]).unwrap();
                    lines.push(line);
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    std::thread::sleep(Duration::from_millis(5))
                }
                Err(e) => panic!("{e}"),
            }
        }
        client.join().unwrap();
        assert_eq!(lines.len(), replies.len());
        lines
    }

    #[test]
    fn wire_format_and_detection_retry_keep_one_sequence() {
        let lines = exchanges(&[PENDING, r#"{"result":{}}"#]);
        assert_eq!(lines[0], lines[1]);
        let message: Value = serde_json::from_str(&lines[0]).unwrap();
        let seq = message["params"]["seq"].as_u64().unwrap();
        assert!(seq > 1_000_000_000_000_000_000);
        assert_eq!(
            message,
            json!({
                "id": format!("pdd:claude:{seq}"), "method":"pane.report_agent_session",
                "params":{"pane_id":"pane-1","source":"pdd:claude","agent":"claude","seq":seq,
                    "resume_argv":["pdd","claude","--resume","claude-42"]}
            })
        );
    }

    #[test]
    fn stops_after_six_rejections() {
        exchanges(&[PENDING; 6]);
    }

    #[test]
    fn missing_socket_invalid_reply_and_other_errors_end_silently() {
        let dir = tempfile::tempdir().unwrap();
        send(dir.path().join("absent").to_str().unwrap(), "{}\n");
        for reply in [
            "invalid",
            r#"{"error":{"code":"other","message":"resume_not_accepted"}}"#,
            r#"{"result":"resume_not_accepted"}"#,
        ] {
            exchanges(&[reply]);
        }
    }
}
