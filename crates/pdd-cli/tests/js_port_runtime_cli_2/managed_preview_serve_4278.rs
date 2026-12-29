//! Integration and full compiled-binary E2E tests for #4278 Increment A:
//! `--host-mode <mcp-app|web|embed>` and `--surfaces <CSV>` on canonical
//! `pdd <PROMPT.md|STORY|.> --serve [PORT]`.

use pdd_cli::completion::render_completion;
use pdd_cli::parser::parse_argv;
use pdd_cli::{run_cli, RunCliOptions};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::tempdir;

fn words(slice: &[&str]) -> Vec<String> {
    slice.iter().map(|s| (*s).to_string()).collect()
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn write_fake_runtime_client(
    dir: &Path,
    version: &str,
    supports_preview: bool,
    supports_interactive: bool,
    supports_embed: bool,
    capture_path: &Path,
) {
    fs::create_dir_all(dir.join("src/runtime")).unwrap();
    fs::write(
        dir.join("package.json"),
        json!({
            "name": "@promptdriven/runtime-client",
            "version": version,
            "type": "module",
            "main": "./src/index.mjs"
        })
        .to_string(),
    )
    .unwrap();
    let capture_lit = serde_json::to_string(&capture_path.to_string_lossy().into_owned()).unwrap();
    let preview_prop = if supports_preview {
        "Object.defineProperty(runTry, 'supportsMcpAppPreview', { value: true });"
    } else {
        ""
    };
    let interactive_prop = if supports_interactive {
        "Object.defineProperty(runTry, 'supportsInteractiveMcpApp', { value: true });"
    } else {
        ""
    };
    let embed_prop = if supports_embed {
        "Object.defineProperty(runTry, 'supportsEmbedHostMode', { value: true });"
    } else {
        ""
    };
    let index_js = format!(
        r#"import {{ writeFileSync }} from 'node:fs';
export function runtimeClientVersion() {{ return {version:?}; }}
export async function runTry(request, ports) {{
  const record = {{
    words: request.words,
    options: request.options,
    mcpApp: ports?.mcpApp ?? null,
    client: request.client ?? null,
  }};
  writeFileSync({capture_lit}, JSON.stringify(record, null, 2));
  return 0;
}}
{preview_prop}
{interactive_prop}
{embed_prop}
"#
    );
    fs::write(dir.join("src/runtime/index.mjs"), index_js).unwrap();
    fs::write(
        dir.join("src/index.mjs"),
        "export * from './runtime/index.mjs';\n",
    )
    .unwrap();
}

#[test]
fn managed_serve_flags_parse_help_and_completion_without_retired_forms() {
    for argv in [
        &[
            ".",
            "--serve",
            "--host-mode",
            "mcp-app",
            "--surfaces",
            "player",
        ][..],
        &[
            ".",
            "--serve",
            "4317",
            "--host-mode",
            "web",
            "--surfaces",
            "player,viewer",
        ],
        &[
            ".",
            "--serve",
            "0",
            "--host-mode=embed",
            "--surfaces=player, viewer",
        ],
        &[
            "prompts/ui.prompt.md",
            "--serve",
            "4317",
            "--host-mode",
            "mcp-app",
            "--surfaces",
            "player",
        ],
    ] {
        let parsed = parse_argv(&words(argv), |_| None)
            .unwrap_or_else(|e| panic!("expected {argv:?} to parse, got {}", e.message));
        assert_eq!(parsed.local, "runtime-try");
        assert!(parsed.options.contains_key("--serve"));
        assert!(parsed.options.contains_key("--host-mode"));
        assert!(parsed.options.contains_key("--surfaces"));
    }

    // Invalid --host-mode, malformed/option-shaped --surfaces CSV, duplicates, and negative ports
    // fail closed with exit 2.
    for bad in [
        &[".", "--serve", "--host-mode", "foo"][..],
        &[".", "--serve", "--host-mode="],
        &["prompts/ui.prompt.md", "--serve", "--host-mode", "foo"],
        &[
            "prompts/ui.prompt.md",
            "--serve",
            "--host-mode",
            "web",
            "--host-mode",
            "embed",
        ],
        &[
            "prompts/ui.prompt.md",
            "--serve",
            "--surfaces",
            "player",
            "--surfaces",
            "viewer",
        ],
        &[
            "prompts/ui.prompt.md",
            "--serve",
            "--surfaces",
            "--host-mode",
            "web",
        ],
        &["prompts/ui.prompt.md", "--serve", "-1"],
        &[".", "--serve", "--surfaces", ""],
        &[".", "--serve", "--surfaces", "   "],
        &[".", "--serve", "--surfaces", "player,"],
        &[".", "--serve", "--surfaces", ",player"],
        &[".", "--serve", "--surfaces", "player, ,viewer"],
        &[".", "--serve", "--surfaces=--flag"],
        &[".", "--serve", "--surfaces=player,--admin"],
        &["prompts/ui.prompt.md", "--serve", "--surfaces", "player,"],
        // Strictly out-of-scope forms must remain rejected with exit 2.
        &["run", "--serve", "4317"],
        &["run", "--help"],
        &[".", "--serve", "--dev-oauth"],
        &[".", "--serve", "--endpoints", "/mcp/player"],
    ] {
        let err = parse_argv(&words(bad), |_| None)
            .expect_err(&format!("expected {bad:?} to fail with exit 2"));
        assert_eq!(err.exit_code, 2, "{bad:?}");
    }

    // Missing managed option value followed by --serve-token=SECRET must never echo the secret.
    for leak_probe in [
        &[
            ".",
            "--serve",
            "--host-mode",
            "--serve-token=TOPSECRET_4278_TOKEN",
        ][..],
        &[
            "prompts/ui.prompt.md",
            "--serve",
            "--host-mode",
            "--serve-token=TOPSECRET_4278_TOKEN",
        ],
        &[
            ".",
            "--serve",
            "--surfaces",
            "--serve-token=TOPSECRET_4278_TOKEN",
        ],
        &[
            "prompts/ui.prompt.md",
            "--serve",
            "--surfaces",
            "--serve-token=TOPSECRET_4278_TOKEN",
        ],
    ] {
        let err = parse_argv(&words(leak_probe), |_| None)
            .expect_err(&format!("expected {leak_probe:?} to fail with exit 2"));
        assert_eq!(err.exit_code, 2, "{leak_probe:?}");
        assert!(
            !err.message.contains("TOPSECRET_4278_TOKEN"),
            "secret leaked in parser error for {leak_probe:?}: {}",
            err.message
        );
    }

    // Program operands after a prompt file remain verbatim when non-option words or `--` appear.
    let prog = parse_argv(
        &words(&["prompts/calc.prompt.md", "add", "--host-mode", "foo"]),
        |_| None,
    )
    .expect("program args after non-option word should stay verbatim");
    assert_eq!(
        prog.operands,
        vec!["prompts/calc.prompt.md", "add", "--host-mode", "foo"]
    );
    let passthrough = parse_argv(
        &words(&["prompts/calc.prompt.md", "--", "--host-mode", "foo"]),
        |_| None,
    )
    .expect("explicit -- passthrough should stay verbatim");
    assert_eq!(
        passthrough.operands,
        vec!["prompts/calc.prompt.md", "--host-mode", "foo"]
    );

    // Completions expose BOTH --host-mode / --surfaces flag names AND --host-mode value choices.
    for shell in ["bash", "zsh"] {
        let script = render_completion(shell).expect("completion should render");
        assert!(
            script.contains("*:--host-mode") && script.contains("embed mcp-app web"),
            "{shell} completion missing --host-mode choices:\n{script}"
        );
        assert!(
            script.contains("--host-mode --surfaces"),
            "{shell} completion missing --host-mode / --surfaces flag names:\n{script}"
        );
    }

    // `pdd . --help --all` documents --host-mode, --surfaces, and trusted host env vars
    // with zero retired/out-of-scope forms.
    let tmp = tempdir().unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args([".", "--help", "--all"])
        .current_dir(tmp.path())
        .env("HOME", tmp.path())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let help = String::from_utf8_lossy(&out.stdout);
    assert!(help.contains("--host-mode"), "{help}");
    assert!(help.contains("--surfaces"), "{help}");
    assert!(help.contains("PDD_TRUSTED_HOST_CONFIG"), "{help}");
    assert!(!help.contains("pdd run"), "{help}");
    assert!(!help.contains("--dev-oauth"), "{help}");
    assert!(!help.contains("--endpoints"), "{help}");
}

#[test]
fn managed_serve_flags_require_serve_and_reject_incompatible_modes_locally() {
    let dir = tempdir().unwrap();
    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        dir.path().to_string_lossy().into_owned(),
    );
    let opts = RunCliOptions {
        cwd: dir.path(),
        env: &env,
        package_root: None,
        current_bin: None,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stderr_is_tty: false,
    };

    for bad in [
        &[".", "--host-mode", "mcp-app"][..],
        &[".", "--host-mode", "web"],
        &[".", "--surfaces", "player"],
        &[".", "--serve", "--host-mode", "mcp-app", "--trust-proxy"],
        &[
            ".",
            "--serve",
            "--host-mode",
            "mcp-app",
            "--allow-origins",
            "https://host.example.com",
        ],
        &[
            ".",
            "--serve",
            "--host-mode",
            "mcp-app",
            "--serve-token",
            "secret_tok",
        ],
        &[".", "--serve", "--host-mode", "web", "--page"],
        &[".", "--serve", "--live-local", "--host-mode", "web"],
        &[".", "--serve", "--host-mode", "web", "--sandbox", "os"],
        &[
            "prompts/ui.prompt.md",
            "--call",
            "render",
            "--host-mode",
            "web",
        ],
        &[
            "prompts/ui.prompt.md",
            "--call",
            "render",
            "--surfaces",
            "player",
            "--json",
        ],
    ] {
        let code = run_cli(&words(bad), &opts);
        assert_eq!(code, 2, "expected exit 2 for {bad:?}");
    }
}

#[test]
fn compiled_pdd_binary_end_to_end_managed_serve_and_fail_closed_matrix() {
    let tmp = tempdir().unwrap();
    let repo = tmp.path().join("repo");
    let home = tmp.path().join("home");
    let bin = tmp.path().join("bin");
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&bin).unwrap();

    // Plain-prose UI prompt that WOULD normally activate plain-UI serve unless bypassed.
    fs::write(
        repo.join("prompts/app.prompt.md"),
        "# Player App\n\n## Controls\n- Play\n\n### `render`\nReturns HTML.\n\n### `handle_event`\nHandles events.\n",
    )
    .unwrap();
    let git_ok = Command::new("git")
        .args(["init", "-q"])
        .current_dir(&repo)
        .status()
        .unwrap()
        .success();
    assert!(git_ok);

    let gh = bin.join("gh");
    fs::write(
        &gh,
        "#!/bin/sh\nif [ \"$1\" = auth ] && [ \"$2\" = token ]; then echo ghp_fake_4278_token; exit 0; fi\nexit 0\n",
    )
    .unwrap();
    fs::set_permissions(&gh, fs::Permissions::from_mode(0o755)).unwrap();

    let runner_path = repo_root().join("runtime-jit/runtime-runner.mjs");
    let capture_path = tmp.path().join("captured-run-try.json");
    let client_ok = tmp.path().join("rc-ok");
    write_fake_runtime_client(&client_ok, "2.6.2", true, true, false, &capture_path);
    let client_embed = tmp.path().join("rc-embed");
    write_fake_runtime_client(&client_embed, "2.6.2", true, true, true, &capture_path);

    let trusted_host_config = json!({
        "hostOrigin": "https://host.example.com",
        "audience": "player",
        "principal_session_id": "sess_player_4278",
        "frameAncestors": ["https://embed.example.com"],
        "views": [
            {
                "surfaceId": "player",
                "endpoint": "player-mcp",
                "audience": "player",
                "hostModes": ["mcp-app", "web", "embed"],
                "frameAncestors": ["https://host.example.com", "https://embed.example.com"],
                "actions": ["play_move"],
                "admitted": true
            },
            {
                "surfaceId": "viewer",
                "endpoint": "viewer-web",
                "audience": "player",
                "hostModes": ["web", "embed"],
                "frameAncestors": ["https://embed.example.com"],
                "admitted": true
            },
            {
                "surfaceId": "admin",
                "endpoint": "admin-mcp",
                "audience": "admin",
                "hostModes": ["web", "mcp-app"],
                "admitted": false
            }
        ]
    })
    .to_string();

    let run_pdd_with_runner = |client_dir: &Path,
                               runner: &Path,
                               host_cfg: Option<&str>,
                               args: &[&str]|
     -> (i32, String, String) {
        let _ = fs::remove_file(&capture_path);
        let path_env = format!(
            "{}:{}",
            bin.display(),
            std::env::var("PATH").unwrap_or_default()
        );
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_pdd"));
        cmd.args(args)
            .current_dir(&repo)
            .env("HOME", &home)
            .env("PDD_STATE_DIR", tmp.path().join("state"))
            .env("PDD_RUNTIME_CLIENT_PATH", client_dir)
            .env("PDD_RUNTIME_RUNNER_PATH", runner)
            .env("PDD_RUNTIME_CLIENT_NO_BG_REFRESH", "1")
            .env("PDD_NO_BROWSER", "1")
            .env("PATH", path_env)
            .env_remove("PDD_TRUSTED_HOST_CONFIG")
            .env_remove("PDD_TRUSTED_HOST_CONFIG_FILE");
        if let Some(cfg) = host_cfg {
            cmd.env("PDD_TRUSTED_HOST_CONFIG", cfg);
        }
        let out = cmd.output().unwrap();
        (
            out.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    let run_pdd = |client_dir: &Path, host_cfg: Option<&str>, args: &[&str]| {
        run_pdd_with_runner(client_dir, &runner_path, host_cfg, args)
    };

    // 1. Valid mcp-app preview: bypasses plain-UI, forwards exact mcpApp pins, excludes admin.
    let (code, _, stderr) = run_pdd(
        &client_ok,
        Some(&trusted_host_config),
        &[
            ".",
            "--serve",
            "4317",
            "--host-mode",
            "mcp-app",
            "--surfaces",
            "player",
        ],
    );
    assert_eq!(code, 0, "stderr: {stderr}");
    let captured: Value =
        serde_json::from_str(&fs::read_to_string(&capture_path).unwrap()).unwrap();
    assert_eq!(captured["options"]["--host-mode"], json!("mcp-app"));
    assert_eq!(captured["options"]["--serve"], json!("4317"));
    assert!(captured["options"].get("--surfaces").is_none());
    assert_eq!(
        captured["mcpApp"]["hostOrigin"],
        json!("https://host.example.com")
    );
    assert_eq!(captured["mcpApp"]["endpoint"], json!("player-mcp"));
    assert_eq!(captured["mcpApp"]["surfaceId"], json!("player"));
    assert_eq!(captured["mcpApp"]["audience"], json!("player"));
    assert_eq!(
        captured["mcpApp"]["principal_session_id"],
        json!("sess_player_4278")
    );

    // 2. Valid web multi-surface CSV: bypasses plain-UI, strips mcpApp pin, excludes admin.
    let (code, _, stderr) = run_pdd(
        &client_ok,
        Some(&trusted_host_config),
        &[
            "prompts/app.prompt.md",
            "--serve",
            "4318",
            "--host-mode",
            "web",
            "--surfaces",
            "player, viewer",
        ],
    );
    assert_eq!(code, 0, "stderr: {stderr}");
    let captured: Value =
        serde_json::from_str(&fs::read_to_string(&capture_path).unwrap()).unwrap();
    assert_eq!(captured["options"]["--host-mode"], json!("web"));
    assert!(captured["options"].get("--surfaces").is_none());
    assert_eq!(captured["mcpApp"], Value::Null);

    // 3a. Fail-closed: embed on 2.6.x lacking supportsEmbedHostMode -> exit 5, 0 runTry calls.
    let (code, _, stderr) = run_pdd(
        &client_ok,
        Some(&trusted_host_config),
        &[
            ".",
            "--serve",
            "4319",
            "--host-mode",
            "embed",
            "--surfaces",
            "player,viewer",
        ],
    );
    assert_eq!(code, 5, "stderr: {stderr}");
    assert!(stderr.contains("supportsEmbedHostMode"), "{stderr}");
    assert!(
        !capture_path.exists(),
        "runTry must not be called when supportsEmbedHostMode is absent"
    );

    // 3b. Valid embed when client advertises supportsEmbedHostMode === true: keeps --host-mode=embed.
    let (code, _, stderr) = run_pdd(
        &client_embed,
        Some(&trusted_host_config),
        &[
            ".",
            "--serve",
            "4319",
            "--host-mode",
            "embed",
            "--surfaces",
            "player,viewer",
        ],
    );
    assert_eq!(code, 0, "stderr: {stderr}");
    let captured: Value =
        serde_json::from_str(&fs::read_to_string(&capture_path).unwrap()).unwrap();
    assert_eq!(captured["options"]["--host-mode"], json!("embed"));
    assert_eq!(
        captured["options"]["surfaceProfile"]["mode"],
        json!("embed")
    );
    assert_eq!(
        captured["options"]["surfaceProfile"]["frameAncestors"],
        json!(["https://embed.example.com"])
    );
    assert_eq!(captured["mcpApp"], Value::Null);

    // 4. Fail-closed: missing pin (no trusted host config) -> exit 2, runTry NOT called.
    let (code, _, stderr) = run_pdd(
        &client_ok,
        None,
        &[
            ".",
            "--serve",
            "4317",
            "--host-mode",
            "mcp-app",
            "--surfaces",
            "player",
        ],
    );
    assert_eq!(code, 2, "stderr: {stderr}");
    assert!(
        !capture_path.exists(),
        "runTry must not be called on missing pin"
    );

    // 5. Fail-closed: unsupported version (< 2.6.0) -> exit 5, runTry NOT called.
    let client_old = tmp.path().join("rc-old");
    write_fake_runtime_client(&client_old, "2.5.9", true, true, true, &capture_path);
    let (code, _, stderr) = run_pdd(
        &client_old,
        Some(&trusted_host_config),
        &[
            ".",
            "--serve",
            "4317",
            "--host-mode",
            "mcp-app",
            "--surfaces",
            "player",
        ],
    );
    assert_eq!(code, 5, "stderr: {stderr}");
    assert!(stderr.contains("pdd update"), "{stderr}");
    assert!(
        !capture_path.exists(),
        "runTry must not be called on old client"
    );

    // 6. Fail-closed: omitted capability markers -> exit 5, runTry NOT called.
    for (preview_cap, interactive_cap, label) in [
        (false, true, "missing supportsMcpAppPreview"),
        (true, false, "missing supportsInteractiveMcpApp"),
    ] {
        let dir = tmp.path().join(label.replace(' ', "-"));
        write_fake_runtime_client(
            &dir,
            "2.6.2",
            preview_cap,
            interactive_cap,
            false,
            &capture_path,
        );
        let (code, _, stderr) = run_pdd(
            &dir,
            Some(&trusted_host_config),
            &[
                ".",
                "--serve",
                "4317",
                "--host-mode",
                "mcp-app",
                "--surfaces",
                "player",
            ],
        );
        assert_eq!(code, 5, "{label}: {stderr}");
        assert!(!capture_path.exists(), "{label}: runTry must not be called");
    }

    // 7. Fail-closed: mismatched audience -> exit 2, runTry NOT called.
    let bad_audience = json!({
        "hostOrigin": "https://host.example.com",
        "audience": "admin",
        "principal_session_id": "sess_player_4278",
        "views": [{
            "surfaceId": "player",
            "endpoint": "player-mcp",
            "audience": "player",
            "hostModes": ["mcp-app"],
            "frameAncestors": ["https://host.example.com"],
            "admitted": true
        }]
    })
    .to_string();
    let (code, _, stderr) = run_pdd(
        &client_ok,
        Some(&bad_audience),
        &[
            ".",
            "--serve",
            "4317",
            "--host-mode",
            "mcp-app",
            "--surfaces",
            "player",
        ],
    );
    assert_eq!(code, 2, "stderr: {stderr}");
    assert!(
        !capture_path.exists(),
        "runTry must not be called on mismatched audience"
    );

    // 8. Fail-closed: excluded admin surface & --surfaces without trusted views -> exit 2.
    let (code, _, stderr) = run_pdd(
        &client_ok,
        Some(&trusted_host_config),
        &[
            ".",
            "--serve",
            "4317",
            "--host-mode",
            "web",
            "--surfaces",
            "admin",
        ],
    );
    assert_eq!(code, 2, "stderr: {stderr}");
    assert!(
        !capture_path.exists(),
        "runTry must not be called on excluded surface"
    );

    let (code, _, stderr) = run_pdd(
        &client_ok,
        None,
        &[
            ".",
            "--serve",
            "4317",
            "--host-mode",
            "web",
            "--surfaces",
            "admin",
        ],
    );
    assert_eq!(code, 2, "stderr: {stderr}");
    assert!(
        !capture_path.exists(),
        "runTry must not be called when --surfaces has no trusted host views"
    );

    // 9. Fail-closed: ambiguous multi-surface selection under mcp-app -> exit 2.
    let (code, _, stderr) = run_pdd(
        &client_ok,
        Some(&trusted_host_config),
        &[
            ".",
            "--serve",
            "4317",
            "--host-mode",
            "mcp-app",
            "--surfaces",
            "player,viewer",
        ],
    );
    assert_eq!(code, 2, "stderr: {stderr}");
    assert!(
        !capture_path.exists(),
        "runTry must not be called on ambiguous selection"
    );

    // 10. Fail-closed: mixed-install stale on-disk runner lacking managed-serve.mjs -> exit 5.
    let stale_dir = tmp.path().join("stale-runner");
    fs::create_dir_all(&stale_dir).unwrap();
    let stale_runner = stale_dir.join("runtime-runner.mjs");
    fs::write(&stale_runner, "// stale runner without managed serve\n").unwrap();
    let (code, _, stderr) = run_pdd_with_runner(
        &client_ok,
        &stale_runner,
        Some(&trusted_host_config),
        &[
            ".",
            "--serve",
            "4317",
            "--host-mode",
            "mcp-app",
            "--surfaces",
            "player",
        ],
    );
    assert_eq!(code, 5, "stale runner must exit 5: {stderr}");
    assert!(stderr.contains("managed-serve.mjs"), "{stderr}");
    assert!(
        !capture_path.exists(),
        "stale runner must fail closed before spawning Node"
    );
}

#[test]
fn real_bundled_runtime_client_managed_preview_suite_passes() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let bundled_try_http = repo_root
        .join("node_modules")
        .join("@promptdriven")
        .join("runtime-client")
        .join("src")
        .join("runtime")
        .join("try-http.mjs");
    if !bundled_try_http.is_file() {
        return;
    }
    let out = Command::new("node")
        .args([
            "--test",
            "--test-name-pattern",
            "real bundled @promptdriven/runtime-client",
            "test/headless-call-and-ui-serve.test.mjs",
        ])
        .current_dir(repo_root)
        .env("PDD_REQUIRE_REAL_RUNTIME_CLIENT", "1")
        .output()
        .expect("node must run real bundled runtime-client suite");
    assert!(
        out.status.success(),
        "real bundled @promptdriven/runtime-client suite failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn managed_options_after_prompt_file_never_degrade_to_program_args_on_unknown_flag() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join("prompts")).unwrap();
    fs::write(dir.path().join("prompts/app.prompt.md"), "# App\n").unwrap();

    // Once --host-mode or --surfaces is parsed after a prompt file, a subsequent unknown
    // flag must fail closed with exit 2 rather than passing the whole tail as program args.
    for argv in [
        &[
            "prompts/app.prompt.md",
            "--serve",
            "0",
            "--host-mode",
            "mcp-app",
            "--bogus",
        ][..],
        &[
            "prompts/app.prompt.md",
            "--serve",
            "0",
            "--surfaces",
            "player",
            "--bogus",
        ][..],
        &[
            "--host-mode",
            "web",
            "prompts/app.prompt.md",
            "--serve",
            "0",
            "--bogus",
        ][..],
        &[
            "prompts/app.prompt.md",
            "--serve",
            "0",
            "--host-mode",
            "web",
            "--serve-token",
        ][..],
        &[
            "prompts/app.prompt.md",
            "--serve",
            "0",
            "--host-mode",
            "web",
            "--allow-origins",
            "",
        ][..],
        &[
            "prompts/app.prompt.md",
            "--serve",
            "0",
            "--host-mode",
            "web",
            "--serve",
            "8080",
        ][..],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
            .args(argv)
            .current_dir(dir.path())
            .env("HOME", dir.path())
            .env("PDD_STATE_DIR", dir.path().join("state"))
            .env("PDD_RUNTIME_RUNNER_PATH", "/nonexistent")
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(2),
            "argv={argv:?} must fail closed with exit 2, stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // Explicit `--` separator still forces program-arg passthrough without parser refusal.
    let parsed = pdd_cli::parse_argv(
        &[
            "prompts/app.prompt.md".into(),
            "--".into(),
            "--host-mode".into(),
            "foo".into(),
        ],
        |_| None,
    )
    .expect("explicit -- must allow program args");
    assert!(!parsed.options.contains_key("--host-mode"));
    assert_eq!(
        parsed.operands,
        vec!["prompts/app.prompt.md", "--host-mode", "foo"]
    );
}
