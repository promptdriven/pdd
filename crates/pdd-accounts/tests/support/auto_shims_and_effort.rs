#![cfg(unix)]

use pdd_accounts::cli::auto_switch::run_auto_command;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::os::unix::process::CommandExt;
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};
use tempfile::tempdir;

fn script(dir: &std::path::Path, name: &str, body: &str) {
    let path = dir.join(name);
    fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
}

fn expect(output: Output, code: i32, stdout: &str) {
    assert_eq!(output.status.code(), Some(code), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(output.stdout, stdout.as_bytes());
}

#[test]
fn auto_shims_route_subshells_and_remove_only_managed_files() {
    let home = tempdir().unwrap();
    let root = home.path();
    let stock = root.join("stock tools");
    fs::create_dir(&stock).unwrap();
    for provider in ["codex", "claude"] {
        script(&stock, provider, "printf 'stock:%s\\n' \"$@\"; exit 19");
        let fail_open = format!("PDD_{}_AUTO_FAIL_OPEN", provider.to_uppercase());
        script(
            &stock,
            &format!("pdd-{provider}"),
            &format!(
                "test \"${{WRAPPER_SEEN:-}}\" != 1 || exit 99; export WRAPPER_SEEN=1; \
                 printf 'wrapper:%s\\n' \"${{{fail_open}:-missing}}\"; exec {provider} \"$@\""
            ),
        );
    }
    let env = BTreeMap::from([("HOME".to_owned(), root.to_str().unwrap().to_owned())]);
    let (code, message) = run_auto_command(Some("on"), &env);
    assert_eq!(code, 0, "{message}");
    assert!(message.contains("export PATH="));
    let shims = root.join(".pdd/shims");
    let alias = root.join("shim alias");
    symlink(&shims, &alias).unwrap();
    let path = std::env::join_paths([&shims, &alias, &shims, &stock]).unwrap();
    fs::write(shims.join("keep"), "user file").unwrap();
    assert_eq!(run_auto_command(Some("on"), &env).0, 0);
    assert!(run_auto_command(Some("status"), &env)
        .1
        .contains("PATH shims: on"));

    let run_with = |shell: &str, command: &str, cwd: &std::path::Path, path: &std::ffi::OsStr| {
        let mut child = Command::new(shell)
            .args(["-c", command])
            .env_clear()
            .env("HOME", root)
            .env("PATH", path)
            .current_dir(cwd)
            .process_group(0)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(5);
        while child.try_wait().unwrap().is_none() {
            if Instant::now() >= deadline {
                // A broken shim can leave nested shell processes in the group.
                unsafe { libc::kill(-(child.id() as libc::pid_t), libc::SIGKILL) };
                let _ = child.wait();
                panic!("shim invocation timed out: {command}");
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        child.wait_with_output().unwrap()
    };
    let run = |shell: &str, command: &str| run_with(shell, command, root, &path);
    for shell in ["/bin/sh", "/bin/bash"] {
        for provider in ["codex", "claude"] {
            assert_ne!(
                fs::metadata(shims.join(provider))
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o100,
                0
            );
            expect(
                run(shell, &format!("{provider} 'two words' ''")),
                19,
                "wrapper:1\nstock:two words\nstock:\n",
            );
            expect(
                run(
                    shell,
                    &format!("PDD_ACCOUNTS_DIRECT=1 {provider} 'two words'"),
                ),
                19,
                "stock:two words\n",
            );
        }
    }

    let empty_entry = std::env::join_paths([std::path::Path::new(""), &stock]).unwrap();
    expect(
        run_with(
            "/bin/sh",
            "PDD_ACCOUNTS_DIRECT=1 codex from-cwd",
            &shims,
            &empty_entry,
        ),
        19,
        "stock:from-cwd\n",
    );

    assert_eq!(run_auto_command(Some("off"), &env).0, 0);
    assert_eq!(run_auto_command(Some("off"), &env).0, 0);
    assert!(run_auto_command(Some("status"), &env)
        .1
        .contains("PATH shims: off"));
    assert!(!shims.join("codex").exists());
    assert!(!shims.join("claude").exists());
    assert_eq!(fs::read_to_string(shims.join("keep")).unwrap(), "user file");
    expect(run("/bin/bash", "codex after"), 19, "stock:after\n");

    // Conflicting shim symlinks are preserved and do not install profile blocks.
    symlink(stock.join("codex"), shims.join("codex")).unwrap();
    assert_eq!(run_auto_command(Some("on"), &env).0, 1);
    assert!(fs::read_to_string(root.join(".bashrc")).unwrap().is_empty());
    assert!(!shims.join("claude").exists());
    assert_eq!(run_auto_command(Some("off"), &env).0, 0);
    assert_eq!(
        fs::read_link(shims.join("codex")).unwrap(),
        stock.join("codex")
    );
}

#[test]
fn claude_json_reports_effort_provenance_and_preserves_other_output() {
    let home = tempdir().unwrap();
    script(
        home.path(),
        "claude",
        "printf '%s' \"$STUB_STDOUT\"; printf 'diagnostic\\n' >&2; exit 17",
    );
    let run = |args: &[&str], overrides: &[(&str, &str)], body: &str| {
        let output = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
            .args(args)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", home.path())
            .env("PDD_CLAUDE_AUTO_FAIL_OPEN", "1")
            .env("STUB_STDOUT", body)
            .envs(overrides.iter().copied())
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(17), "{output:?}");
        assert_eq!(output.stderr, b"diagnostic\n");
        output.stdout
    };

    let input = "{ \"result\":\"ok\", \"count\":9007199254740993 }\n";
    let args = ["-p", "hi", "--effort", "max", "--output-format", "json"];
    let output = run(&args, &[], input);
    let mut data: Value = serde_json::from_slice(&output).unwrap();
    assert_eq!(
        data.as_object_mut().unwrap().remove("pdd_effort"),
        Some(json!({ "requested_effort": "max", "source": "flag" }))
    );
    assert_eq!(data, serde_json::from_str::<Value>(input).unwrap());
    assert!(output.starts_with(input.trim_end().trim_end_matches('}').as_bytes()));

    for (args, env, expected) in [
        (
            vec!["--output-format=json", "--effort=low", "--effort=max"],
            vec![("CLAUDE_CODE_EFFORT_LEVEL", "high")],
            Some(("max", "flag")),
        ),
        (
            vec!["--output-format=json", "--", "--effort", "max"],
            vec![("CLAUDE_CODE_EFFORT_LEVEL", "high")],
            Some(("high", "environment")),
        ),
        (
            vec![
                "--output-format=json",
                "--settings",
                r#"{"effortLevel":"medium"}"#,
            ],
            vec![],
            Some(("medium", "settings")),
        ),
        (
            vec!["--output-format=json", "--system-prompt", "--effort=max"],
            vec![],
            None,
        ),
        (
            vec!["--output-format=stream-json", "--effort=max"],
            vec![],
            None,
        ),
        (args.to_vec(), vec![("PDD_CLAUDE_PRESERVE_JSON", "1")], None),
    ] {
        let out = run(&args, &env, input);
        if let Some((level, source)) = expected {
            let value: Value = serde_json::from_slice(&out).unwrap();
            assert_eq!(
                value["pdd_effort"],
                json!({"requested_effort": level, "source": source})
            );
        } else {
            assert_eq!(out, input.as_bytes());
        }
    }
    for body in [
        "[1,2]\n",
        "plain error\n",
        "{\"pdd_effort\":null}\n",
        "{} {}\n",
    ] {
        assert_eq!(run(&args, &[], body), body.as_bytes());
    }
}

#[test]
fn leased_claude_forwards_effort_and_releases_the_lease() {
    let home = tempdir().unwrap();
    let root = home.path();
    let server = super::MockWrapperServer::start(vec![json!({
        "account_id": "fixture",
        "label": "fixture",
        "provider": "claude",
        "state": "ready"
    })]);
    script(
        root,
        "claude",
        r#"test "$1" = --settings && test -f "$2" || exit 20
shift 2
test "$*" = '--effort max --output-format json -p hi' || exit 21
printf '{"result":"ok"}\n'"#,
    );
    let mut env = super::base_wrapper_env(root, &root.join("state"), &server.origin);
    env.insert("PATH".into(), root.display().to_string());
    let output = Command::new(env!("CARGO_BIN_EXE_pdd-claude"))
        .args(["--effort", "max", "--output-format", "json", "-p", "hi"])
        .current_dir(root)
        .env_clear()
        .envs(env)
        .output()
        .unwrap();
    expect(
        output,
        0,
        "{\"result\":\"ok\",\"pdd_effort\":{\"requested_effort\":\"max\",\"source\":\"flag\"}}\n",
    );
    assert_eq!(server.state.lock().unwrap().released_leases, ["lse_1"]);
}
