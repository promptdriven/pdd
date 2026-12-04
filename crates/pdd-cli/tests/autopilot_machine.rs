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
    let laptop = cli(home, &env, &["autopilot", "setup", "--yes", "--json"]);
    assert!(laptop.status.success());
    let laptop = output_json(&laptop);
    let config = &laptop["config"];
    assert_eq!(config["profile"], "laptop");
    assert_eq!(config["test_mode"], "fast_local");
    assert_eq!(config["max_parallel_workers"], 2);
    assert_eq!(config["check_interval_minutes"], 15);
    assert_eq!(config["os_low_priority"], true);
    for role in ["intake", "builder", "reviewer", "fast"] {
        assert_eq!(config["roles"][role]["cli"], "codex");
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
fn setup_detects_cli_counts_and_prefers_signed_in_families() {
    let home = TempDir::new().unwrap();
    let home = home.path();
    let path = home.join("machine.json");
    let env = [("PDD_MACHINE_CONFIG", path.as_path())];
    for count in [0, 1, 2, 4] {
        if count >= 1 {
            fake_cli(home, "codex", true);
        }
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
        let result = output_json(&result);
        assert_eq!(result["detectedClis"].as_array().unwrap().len(), count);
        assert_eq!(
            result["config"]["roles"]["builder"]["cli"],
            if count == 0 { "" } else { "codex" }
        );
        assert_eq!(
            result["config"]["roles"]["reviewer"]["cli"],
            match count {
                0 => "",
                4 => "gemini",
                _ => "codex",
            }
        );
    }
}

#[test]
fn machine_paths_are_stable_across_repositories() {
    let home = TempDir::new().unwrap();
    let home = home.path();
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
fn setup_refuses_symlinked_machine_config_parent() {
    let home = TempDir::new().unwrap();
    let home = home.path();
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
