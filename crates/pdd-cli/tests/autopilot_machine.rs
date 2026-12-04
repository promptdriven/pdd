#![cfg(unix)]

use serde_json::{json, Value};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::{Command, Output};
use tempfile::TempDir;

fn cli(home: &Path, env: &[(&str, &Path)], args: &[&str]) -> Output {
    cli_at(home, home, env, args)
}

fn cli_at(home: &Path, cwd: &Path, env: &[(&str, &Path)], args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_pdd"))
        .env_clear()
        .env("HOME", home)
        .env("PATH", home.join("bin"))
        .envs(env.iter().copied())
        .current_dir(cwd)
        .args(args)
        .output()
        .unwrap()
}

fn fake_cli(home: &Path, name: &str, signed_in: bool) {
    let bin = home.join("bin");
    fs::create_dir_all(&bin).unwrap();
    let path = bin.join(name);
    fs::write(
        &path,
        if signed_in {
            "#!/bin/sh\nexit 0\n"
        } else {
            "#!/bin/sh\nexit 1\n"
        },
    )
    .unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o700)).unwrap();
}

fn output_json(out: &Output) -> Value {
    let stream = if out.stdout.is_empty() {
        &out.stderr
    } else {
        &out.stdout
    };
    serde_json::from_slice(stream).unwrap_or_else(|_| {
        panic!(
            "exit {:?}, stdout {}, stderr {}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        )
    })
}

#[test]
fn setup_switches_profiles_and_keeps_workstation_config_private() {
    let home = TempDir::new().unwrap();
    let home = home.path();
    fake_cli(home, "codex", true);
    let xdg = home.join("xdg");
    let env = [("XDG_CONFIG_HOME", xdg.as_path())];
    let personal = cli(home, &env, &["autopilot", "setup", "--yes", "--json"]);
    assert!(personal.status.success());
    let personal = output_json(&personal);
    let config = &personal["config"];
    assert_eq!(config["profile"], "personal");
    assert_eq!(config["test_mode"], "fast_local");
    assert_eq!(config["max_parallel_workers"], 2);
    assert_eq!(config["check_interval_minutes"], 15);
    assert_eq!(config["os_low_priority"], true);
    for role in ["intake", "builder", "reviewer", "fast"] {
        assert_eq!(config["roles"][role]["cli"], "codex");
        assert_eq!(config["roles"][role]["command"], "codex");
    }
    let default_file = xdg.join("pdd/machine.json");
    assert_eq!(
        fs::metadata(&default_file).unwrap().permissions().mode() & 0o777,
        0o600
    );

    let override_file = home.join("private/server.json");
    let env = [env[0], ("PDD_MACHINE_CONFIG", override_file.as_path())];
    let server = cli(
        home,
        &env,
        &[
            "autopilot",
            "setup",
            "--profile",
            "server",
            "--budget-mode",
            "api",
            "--daily-usd",
            "31.50",
            "--builder",
            "codex:example-model:high",
            "--json",
        ],
    );
    assert!(server.status.success());
    let server = output_json(&server);
    assert_eq!(server["config"]["profile"], "server");
    assert_eq!(server["config"]["test_mode"], "full_local");
    assert_eq!(server["config"]["max_parallel_workers"], 6);
    assert_eq!(server["config"]["check_interval_minutes"], 5);
    assert_eq!(server["config"]["os_low_priority"], false);
    assert_eq!(server["config"]["budget"]["daily_usd"], 31.5);
    assert_eq!(
        server["config"]["roles"]["builder"]["model"],
        "example-model"
    );
    assert_eq!(server["config"]["roles"]["builder"]["effort"], "high");
    assert_eq!(server["config"]["allow_reset_credits"], false);
    assert!(override_file.is_file() && default_file.is_file());
}

#[test]
fn doctor_refuses_reset_credits_and_setup_cannot_overwrite_the_refused_config() {
    let home = TempDir::new().unwrap();
    let home = home.path();
    fake_cli(home, "codex", true);
    fake_cli(home, "gh", false);
    let path = home.join("machine.json");
    let env = [("PDD_MACHINE_CONFIG", path.as_path())];
    let doctor = cli(home, &env, &["autopilot", "doctor", "--json"]);
    assert!(!doctor.status.success());
    let checks = output_json(&doctor)["checks"].as_array().unwrap().clone();
    assert_eq!(checks.len(), 5);
    assert!(checks
        .iter()
        .any(|c| c["name"] == "github-cli" && c["ok"] == false));
    assert!(checks
        .iter()
        .any(|c| c["name"] == "ai-clis" && c["ok"] == true));
    for locked in [json!(true), json!("true"), Value::Null] {
        let contents = json!({"allow_reset_credits": locked}).to_string();
        fs::write(&path, &contents).unwrap();
        for command in ["setup", "doctor"] {
            let result = cli(home, &env, &["autopilot", command, "--json"]);
            assert!(!result.status.success());
            assert!(format!(
                "{}{}",
                String::from_utf8_lossy(&result.stdout),
                String::from_utf8_lossy(&result.stderr)
            )
            .contains("allow_reset_credits"));
            assert_eq!(fs::read_to_string(&path).unwrap(), contents);
        }
    }
}

#[test]
fn setup_uses_one_ready_ai_for_all_jobs_by_default() {
    let home = TempDir::new().unwrap();
    let home = home.path();
    let path = home.join("machine.json");
    let env = [("PDD_MACHINE_CONFIG", path.as_path())];
    for count in [1, 2, 4] {
        fake_cli(home, "codex", true);
        if count >= 2 {
            fake_cli(home, "claude", false);
            fs::write(home.join(".claude.json"), r#"{"onboardingComplete":true}"#).unwrap();
        }
        if count >= 4 {
            fake_cli(home, "agy", false);
            fake_cli(home, "gemini", false);
            let creds = home.join(".gemini");
            fs::create_dir_all(&creds).unwrap();
            fs::write(creds.join("oauth_creds.json"), "{}").unwrap();
        }
        let result = cli(home, &env, &["autopilot", "setup", "--json"]);
        assert!(result.status.success());
        let result = output_json(&result);
        assert_eq!(result["detectedClis"].as_array().unwrap().len(), count);
        assert_eq!(result["config"]["roles"]["builder"]["cli"], "codex");
        assert_eq!(result["config"]["roles"]["reviewer"]["cli"], "codex");
    }
}

#[test]
fn no_usable_ai_refuses_to_create_or_overwrite_config() {
    let home = TempDir::new().unwrap();
    let home = home.path();
    let path = home.join(".config/pdd/machine.json");
    let args = ["autopilot", "setup", "--yes", "--json"];
    assert!(!cli(home, &[], &args).status.success());
    assert!(!path.exists());

    fake_cli(home, "codex", false);
    fake_cli(home, "claude", true);
    // Claude can return a structured signed-out result with a zero exit.
    fs::write(
        home.join("bin/claude"),
        "#!/bin/sh\nprintf '%s\\n' '{\"loggedIn\":false}'\n",
    )
    .unwrap();
    let auth = home.join(".codex");
    fs::create_dir_all(&auth).unwrap();
    fs::write(auth.join("auth.json"), "{}").unwrap();
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    let saved = r#"{"profile":"laptop","roles":{"builder":{"cli":"codex"}}}"#;
    fs::write(&path, saved).unwrap();
    let out = cli(home, &[], &args);
    assert!(!out.status.success());
    let reply = output_json(&out);
    let message = reply["message"].as_str().unwrap();
    assert!(message.contains("codex login") && message.contains("claude"));
    assert_eq!(fs::read_to_string(&path).unwrap(), saved);
}

#[test]
fn machine_paths_are_stable_across_repositories() {
    let home = TempDir::new().unwrap();
    let home = home.path();
    fake_cli(home, "codex", true);
    let first = home.join("first");
    let second = home.join("second");
    fs::create_dir(&first).unwrap();
    fs::create_dir(&second).unwrap();
    let env = [("XDG_CONFIG_HOME", Path::new("relative-xdg"))];
    let out = cli_at(
        home,
        &first,
        &env,
        &[
            "autopilot",
            "setup",
            "--profile",
            "server",
            "--worktree-root",
            "relative-root",
            "--json",
        ],
    );
    assert!(out.status.success());
    let expected = home.join(".config/pdd/machine.json");
    let config: Value = serde_json::from_str(&fs::read_to_string(&expected).unwrap()).unwrap();
    assert_eq!(config["worktree_root"], json!(first.join("relative-root")));
    assert_eq!(
        output_json(&cli_at(
            home,
            &second,
            &env,
            &["autopilot", "doctor", "--json"]
        ))["machineConfigPath"],
        json!(expected)
    );

    let env = [("PDD_MACHINE_CONFIG", Path::new("shared/autopilot.json"))];
    let out = cli_at(
        home,
        &first,
        &env,
        &["autopilot", "setup", "--yes", "--json"],
    );
    assert!(out.status.success());
    let expected = home.join("shared/autopilot.json");
    assert!(expected.is_file());
    assert_eq!(
        output_json(&cli_at(
            home,
            &second,
            &env,
            &["autopilot", "doctor", "--json"]
        ))["machineConfigPath"],
        json!(expected)
    );
}

#[test]
fn start_no_pr_requires_an_immediate_tick() {
    let home = TempDir::new().unwrap();
    let out = cli(
        home.path(),
        &[],
        &["autopilot", "start", "--no-pr", "--json"],
    );
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(output_json(&out)["error"], "no_pr_requires_once");
    assert!(!home.path().join(".local/state/pdd/autopilot").exists());
}

#[test]
fn probe_runs_fake_provider_in_fresh_worktree_and_saves_redacted_handoffs() {
    let fixture = TempDir::new().unwrap();
    let home = fixture.path();
    let bin = home.join("bin");
    fs::create_dir(&bin).unwrap();
    let repo = home.join("repo");
    fs::create_dir(&repo).unwrap();
    let git = |args: &[&str]| {
        let out = Command::new("git")
            .args(args)
            .current_dir(&repo)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).unwrap()
    };
    git(&["init", "-qb", "main"]);
    git(&[
        "remote",
        "add",
        "origin",
        "https://github.com/example/local.git",
    ]);
    git(&[
        "symbolic-ref",
        "refs/remotes/origin/HEAD",
        "refs/remotes/origin/main",
    ]);
    let workflow = pdd_autopilot::workflow::read_bundled_playbook("WORKFLOW.md").unwrap();
    let save_workflow = |text: &str| {
        fs::write(repo.join("WORKFLOW.md"), text).unwrap();
        git(&["add", "WORKFLOW.md"]);
        git(&[
            "-c",
            "user.email=test@example.invalid",
            "-c",
            "user.name=Test",
            "commit",
            "-qm",
            "test workflow",
        ]);
        git(&["update-ref", "refs/remotes/origin/main", "HEAD"]);
    };
    fs::write(
        repo.join(".gitattributes"),
        "asset.probe filter=probe
",
    )
    .unwrap();
    fs::write(
        repo.join("asset.probe"),
        "asset
",
    )
    .unwrap();
    git(&["add", ".gitattributes", "asset.probe"]);
    save_workflow(workflow);
    git(&["config", "filter.probe.smudge", "exit 19"]);
    git(&["config", "filter.probe.clean", "cat"]);
    git(&["config", "filter.probe.required", "true"]);

    let write_fake = |name: &str| {
        let script = bin.join(name);
        fs::write(
            &script,
            include_bytes!("../../pdd-autopilot/tests/fixtures/fake-ai.sh"),
        )
        .unwrap();
        fs::set_permissions(script, fs::Permissions::from_mode(0o700)).unwrap();
    };
    let machine = home.join("machine.json");
    fs::write(
        &machine,
        json!({"roles": {
            "builder": {"cli":"codex", "model":"configured-model"},
            "reviewer": {"cli":"codex"}
        }})
        .to_string(),
    )
    .unwrap();
    let grant = "opaque-fixture-grant-round-one";
    fs::write(bin.join("grant"), grant).unwrap();
    let invoke = |role: &str, timeout: &str| {
        Command::new(env!("CARGO_BIN_EXE_pdd"))
            .env_clear()
            .current_dir(&repo)
            .env("HOME", home)
            .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
            .env("GH_TOKEN", "gh-probe-test-credential")
            .env("OPENAI_API_KEY", "provider-probe-test-credential")
            .env("CUSTOM_SECRET", "probe-test-secret")
            .env("PDD_CODEX_GATEWAY_GRANT", grant)
            .env("PDD_STAGE_OUT", "ambient.json")
            .env("PDD_MACHINE_CONFIG", &machine)
            .args([
                "autopilot",
                "doctor",
                "--probe",
                role,
                "--probe-timeout-ms",
                timeout,
                "--json",
            ])
            .output()
            .unwrap()
    };
    let command_args = |dir: &Path| {
        fs::read_to_string(dir.join("events.jsonl"))
            .unwrap()
            .lines()
            .filter_map(|line| {
                let event = serde_json::from_str::<Value>(line).unwrap();
                event["argv"].as_array().cloned()
            })
            .collect::<Vec<_>>()
    };

    write_fake("codex");
    let out = invoke("builder", "2000");
    let result = output_json(&out);
    assert!(out.status.success(), "{result}");
    let dir = Path::new(result["runDir"].as_str().unwrap());
    assert_eq!(result["provider"], "codex");
    let args = command_args(dir);
    assert!(args[0].contains(&json!("configured-model")));
    assert!(args[0].contains(&json!("model_reasoning_effort=medium")));
    assert!(args[0].contains(&json!("read-only")));
    assert!(!dir.join("worktree").exists());
    let handoff = fs::read_to_string(dir.join("stages/builder/out.json")).unwrap();
    assert_eq!(
        serde_json::from_str::<Value>(&handoff).unwrap()["source"],
        "file"
    );
    let log = fs::read_to_string(dir.join("stages/builder/agent.log")).unwrap();
    for text in [handoff, log] {
        assert!(!text.contains("1234567890abcdef"));
        assert!(text.contains("[redacted]"));
        assert!(!text.contains(grant));
    }
    for path in ["issue.json", "brief.md", "verify-proof.md"] {
        assert!(dir.join(path).is_file());
    }

    let prompt = fs::read_to_string(dir.join("stages/builder/starter-prompt.md")).unwrap();
    assert!(!prompt.contains("fixtures"));
    assert!(!prompt.contains(".pdd-stage-"));

    fs::write(bin.join("mode"), "codex-effort").unwrap();
    let out = invoke("builder", "2000");
    let retried = output_json(&out);
    assert!(out.status.success(), "{retried}");
    let dir = Path::new(retried["runDir"].as_str().unwrap());
    let args = command_args(dir);
    assert_eq!(args.len(), 2);
    assert!(!args[1]
        .iter()
        .any(|arg| arg.as_str().unwrap().starts_with("model_reasoning_effort=")));
    let attempts = fs::read_to_string(bin.join("attempts")).unwrap();
    let paths: Vec<_> = attempts.lines().collect();
    assert_eq!(paths.len(), 2);
    assert!(paths.iter().all(|path| path.starts_with(".pdd-stage-")));
    assert_ne!(paths[0], paths[1]);
    let out_json: Value =
        serde_json::from_str(&fs::read_to_string(dir.join("stages/builder/out.json")).unwrap())
            .unwrap();
    assert_eq!(out_json["source"], "stdout");
    let events = fs::read_to_string(dir.join("events.jsonl")).unwrap();
    assert!(events.lines().any(|line| {
        serde_json::from_str::<Value>(line).unwrap()["event"] == "provider-warning"
    }));
    fs::remove_file(bin.join("mode")).unwrap();

    let result = output_json(&invoke("reviewer", "2000"));
    assert_eq!(result["crossFamily"], false);
    let dir = Path::new(result["runDir"].as_str().unwrap());
    assert!(command_args(dir)[0].contains(&json!("--ephemeral")));

    write_fake("claude");
    fs::write(bin.join("mode"), "effort").unwrap();
    let out = invoke("reviewer", "2000");
    let result = output_json(&out);
    assert!(out.status.success(), "{result}");
    assert_eq!(result["provider"], "claude");
    assert_eq!(result["crossFamily"], true);
    assert_eq!(result["reviewerReason"], "auto-cross-family");
    let dir = Path::new(result["runDir"].as_str().unwrap());
    assert!(command_args(dir)[0].contains(&json!("--no-session-persistence")));

    fs::write(
        &machine,
        json!({"roles": {
            "builder": {"cli":"codex"},
            "reviewer": {"cli":"claude", "effort":"xhigh"}
        }})
        .to_string(),
    )
    .unwrap();
    let out = invoke("reviewer", "2000");
    let result = output_json(&out);
    assert!(out.status.success(), "{result}");
    let dir = Path::new(result["runDir"].as_str().unwrap());
    let args = command_args(dir);
    assert_eq!(args.len(), 2);
    assert!(args[0]
        .windows(2)
        .any(|window| window == [json!("--effort"), json!("high")]));
    assert!(!args[1].contains(&json!("--effort")));
    assert!(args[1].contains(&json!("--no-session-persistence")));

    let fallback = output_json(&invoke("fast", "2000"));
    // The default fast role follows detection while the explicit unavailable reviewer is reported.
    assert!(fallback["ok"].as_bool().unwrap());
    fs::remove_file(bin.join("claude")).unwrap();
    let fallback = output_json(&invoke("reviewer", "2000"));
    assert_eq!(fallback["provider"], "codex");
    assert!(fallback["providerFallback"]
        .as_str()
        .unwrap()
        .contains("claude"));
    let auto = workflow.replace("mode: observe", "mode: auto");
    save_workflow(&auto);
    assert_eq!(invoke("reviewer", "2000").status.code(), Some(2));
    let auto = auto.replace(
        "require_cross_family_in_auto: true",
        "require_cross_family_in_auto: false",
    );
    save_workflow(&auto);
    let out = invoke("reviewer", "2000");
    assert!(out.status.success(), "{}", output_json(&out));
    assert_eq!(output_json(&out)["crossFamily"], false);

    fs::write(bin.join("mode"), "hang").unwrap();
    let out = invoke("builder", "250");
    let result = output_json(&out);
    assert_eq!(out.status.code(), Some(1), "{result}");
    assert_eq!(result["failureBucket"], "cap");
    assert!(result["durationMs"].as_u64().unwrap() < 1700, "{result}");
    let child = fs::read_to_string(bin.join("child.pid")).unwrap();
    let ps = Command::new("ps")
        .args(["-o", "stat=", "-p", child.trim()])
        .output()
        .unwrap();
    assert!(
        !ps.status.success() || String::from_utf8_lossy(&ps.stdout).trim().starts_with('Z'),
        "provider child is still running"
    );
    assert!(!Path::new(result["runDir"].as_str().unwrap())
        .join("worktree")
        .exists());

    fs::write(bin.join("mode"), "outage").unwrap();
    let out = invoke("builder", "2000");
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(output_json(&out)["failureBucket"], "outage");

    fs::remove_file(bin.join("mode")).unwrap();
    fs::remove_file(bin.join("codex")).unwrap();
    for wrapper in ["pdd-codex", "pdd-claude", "pdd-agy", "custom launcher"] {
        write_fake(wrapper);
    }
    let custom = bin.join("custom launcher");
    fs::write(
        &machine,
        json!({"roles": {
            "builder": {"cli":"codex", "command":"pdd-codex", "model":"wrapped-model"},
            "reviewer": {"cli":"claude", "command":custom},
            "intake": {"cli":"claude", "command":"pdd-claude"},
            "fast": {"cli":"agy", "command":"pdd-agy"},
        }})
        .to_string(),
    )
    .unwrap();
    for (role, provider, command, flag) in [
        ("builder", "codex", "pdd-codex", "--ephemeral"),
        (
            "reviewer",
            "claude",
            custom.to_str().unwrap(),
            "--no-session-persistence",
        ),
        ("intake", "claude", "pdd-claude", "--no-session-persistence"),
        ("fast", "agy", "pdd-agy", "--effort"),
    ] {
        let out = invoke(role, "2000");
        let report = output_json(&out);
        assert!(out.status.success(), "{report}");
        assert_eq!(report["provider"], provider);
        let args = command_args(Path::new(report["runDir"].as_str().unwrap()));
        assert_eq!(args[0][0], command);
        assert!(args[0].contains(&json!(flag)));
        if role == "reviewer" {
            assert_eq!(report["crossFamily"], true);
        }
        if role == "builder" {
            assert!(args[0].contains(&json!("wrapped-model")));
            assert!(args[0].contains(&json!("model_reasoning_effort=medium")));
        }
    }

    fs::remove_file(bin.join("pdd-codex")).unwrap();
    let fast_only = output_json(&invoke("fast", "2000"));
    assert_eq!(fast_only["provider"], "agy");
    assert_eq!(fast_only["ok"], true);

    let before = git(&["worktree", "list", "--porcelain"]);
    let run_root = home.join(".cache/pdd/runs");
    let repo_runs = fs::read_dir(run_root)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let count_runs = || fs::read_dir(&repo_runs).unwrap().count();
    let count = count_runs();
    fs::write(&machine, r#"{"allow_reset_credits":true}"#).unwrap();
    assert_eq!(invoke("builder", "2000").status.code(), Some(2));
    assert_eq!(count_runs(), count);
    assert_eq!(git(&["worktree", "list", "--porcelain"]), before);
}

#[test]
fn setup_refuses_symlinked_machine_config_parent() {
    let home = TempDir::new().unwrap();
    let home = home.path();
    fake_cli(home, "codex", true);
    let destination = home.join("destination");
    fs::create_dir(&destination).unwrap();
    let shortcut = home.join("shortcut");
    std::os::unix::fs::symlink(&destination, &shortcut).unwrap();
    let path = shortcut.join("machine.json");
    let out = cli(
        home,
        &[("PDD_MACHINE_CONFIG", path.as_path())],
        &["autopilot", "setup", "--yes", "--json"],
    );
    assert_eq!(out.status.code(), Some(2));
    assert!(!destination.join("machine.json").exists());
}

#[test]
fn old_personal_profile_and_saved_signed_in_builder_remain_valid() {
    let home = TempDir::new().unwrap();
    let home = home.path();
    fake_cli(home, "codex", true);
    fake_cli(home, "claude", true);
    let path = home.join("machine.json");
    let env = [("PDD_MACHINE_CONFIG", path.as_path())];
    fs::write(
        &path,
        r#"{"profile":"laptop","roles":{"builder":{"cli":"codex"}}}"#,
    )
    .unwrap();
    let doctor = cli(home, &env, &["autopilot", "doctor", "--json"]);
    assert_eq!(output_json(&doctor)["profile"], "personal");
    let setup = cli(
        home,
        &env,
        &["autopilot", "setup", "--profile", "laptop", "--json"],
    );
    assert!(setup.status.success());
    let config = output_json(&setup)["config"].clone();
    assert_eq!(config["profile"], "personal");
    assert_eq!(config["roles"]["builder"]["command"], "codex");
    assert_eq!(config["roles"]["reviewer"]["command"], "codex");
}

#[test]
fn wrapper_probes_keep_the_command_separate_from_the_kind() {
    let home = TempDir::new().unwrap();
    let home = home.path();
    fake_cli(home, "codex", true);
    fake_cli(home, "pdd-codex", true);
    fake_cli(home, "pdd-claude", false);
    fs::write(
        home.join("bin/pdd-codex"),
        "#!/bin/sh\ntest \"$#\" = 1 && test \"$1\" = --pdd-status\n",
    )
    .unwrap();
    let setup = || cli(home, &[], &["autopilot", "setup", "--yes", "--json"]);
    let first = output_json(&setup());
    assert_eq!(first["config"]["roles"]["builder"]["command"], "codex");
    let commands = first["detectedClis"].as_array().unwrap();
    assert!(commands
        .iter()
        .any(|c| c["name"] == "pdd-codex" && c["kind"] == "codex" && c["loggedInHint"] == true));
    assert!(commands
        .iter()
        .any(|c| c["name"] == "pdd-claude" && c["loggedInHint"] == false));

    fake_cli(home, "codex", false);
    let only_wrapper = output_json(&setup());
    assert_eq!(only_wrapper["config"]["roles"]["builder"]["cli"], "codex");
    assert_eq!(
        only_wrapper["config"]["roles"]["builder"]["command"],
        "pdd-codex"
    );
    fake_cli(home, "codex", true);
    fake_cli(home, "pdd-claude", true);
    let preferred_plain = output_json(&setup());
    for role in ["intake", "builder", "reviewer", "fast"] {
        assert_eq!(preferred_plain["config"]["roles"][role]["command"], "codex");
    }

    fake_cli(home, "my custom wrapper", true);
    let path = home.join("bin/my custom wrapper");
    let role = format!("codex@{}:model-x:high", path.display());
    let configured = cli(
        home,
        &[],
        &[
            "autopilot",
            "setup",
            "--builder",
            &role,
            "--reviewer",
            "codex@pdd-codex",
            "--json",
        ],
    );
    assert!(configured.status.success());
    let roles = output_json(&configured)["config"]["roles"].clone();
    assert_eq!(
        roles["builder"],
        json!({"cli": "codex", "command": path, "model": "model-x", "effort": "high"})
    );
    assert_eq!(roles["reviewer"]["command"], "pdd-codex");
}

#[test]
fn scripted_settings_preserve_jobs_and_reject_invalid_workers() {
    let home = TempDir::new().unwrap();
    let home = home.path();
    fake_cli(home, "codex", true);
    fake_cli(home, "claude", true);
    let result = cli(
        home,
        &[],
        &[
            "autopilot",
            "setup",
            "--profile",
            "server",
            "--ai",
            "codex",
            "--reviewer",
            "claude:model-x:high",
            "--json",
        ],
    );
    assert!(result.status.success());
    let original = output_json(&result);
    assert_eq!(original["config"]["roles"]["reviewer"]["cli"], "claude");
    assert_eq!(original["config"]["roles"]["intake"]["cli"], "codex");
    assert_eq!(original["config"]["roles"]["fast"]["model"], "");
    let path = home.join(".config/pdd/machine.json");
    let before = fs::read(&path).unwrap();
    let set = |value| {
        cli(
            home,
            &[],
            &["autopilot", "config", "set", "workers", value, "--json"],
        )
    };
    assert!(!set("17").status.success());
    assert_eq!(fs::read(&path).unwrap(), before);
    let edited = set("4");
    assert!(edited.status.success(), "{edited:?}");
    let mut expected = original["config"].clone();
    expected["max_parallel_workers"] = json!(4);
    assert_eq!(output_json(&edited)["config"], expected);
    assert_eq!(
        serde_json::from_slice::<Value>(&fs::read(&path).unwrap()).unwrap(),
        expected
    );
    assert!(!home.join("WORKFLOW.md").exists());
}
