//! Formal verification and integration tests for `pdd-setup`:
//! - Ports `test/interpreter-build.formal.test.mjs` (bounded build, format, access & response oracles)
//! - Tests `init_project`, `run_setup` marker safety, `collect_doctor_report`, and release version logic.

use pdd_setup::doctor::{collect_doctor_report, format_doctor_report, DoctorOptions};
use pdd_setup::project::{detect_project_stack, init_project, PDD_BLOCK};
use pdd_setup::release::{
    is_newer_release, parse_release_version, pick_latest_release, run_detailed_version,
    DetailedVersionPorts,
};
use pdd_setup::{run_setup, RunSetupOptions};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::Cursor;
use tempfile::tempdir;

const VERSION: &str = "9.8.7-fixture+local";
const ORIGIN: &str = "https://formal-metadata.invalid";
const TOKEN: &str = "FORMAL-PRIVATE-TOKEN";
const REMOTE_NOISE: &str = "FORMAL-PRIVATE-REMOTE\x1b[31m";
const SHA: &str = "abcdef0123456789abcdef0123456789abcdef01";

fn expected_build_safe(val: &Value) -> bool {
    val.as_str()
        .is_some_and(|s| s.len() == 40 && s.bytes().all(|b| b.is_ascii_hexdigit()))
}

fn expected_list_display(val: Option<&Value>) -> String {
    let Some(arr) = val.and_then(Value::as_array) else {
        return "unknown".to_string();
    };
    if arr.len() > 32 {
        return "unknown".to_string();
    }
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(id) = item.as_str() else {
            return "unknown".to_string();
        };
        let Some(tail) = id.strip_prefix("prompt-runtime.") else {
            return "unknown".to_string();
        };
        if tail.is_empty() || tail.len() > 128 {
            return "unknown".to_string();
        }
        let first = tail.as_bytes()[0];
        if !(first.is_ascii_lowercase() || first.is_ascii_digit()) {
            return "unknown".to_string();
        }
        if !tail.bytes().all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'.' | b'_' | b'-')
        }) {
            return "unknown".to_string();
        }
        out.push(id);
    }
    if out.is_empty() {
        "none".to_string()
    } else {
        out.join(", ")
    }
}

fn check_oracle(status: u16, body: &str) {
    let mut env = BTreeMap::new();
    env.insert("PDD_RUNTIME_URL".to_string(), ORIGIN.to_string());
    let read_tok = |_: &BTreeMap<String, String>| Some(TOKEN.to_string());
    let body_owned = body.to_string();
    let get_meta = move |_: &str, _: &str| Some((status, body_owned.clone()));
    let ports = DetailedVersionPorts {
        read_token: Some(&read_tok),
        get_metadata: Some(&get_meta),
    };
    let actual = run_detailed_version(VERSION, &env, &ports);
    assert_eq!(actual.exit_code, 0);
    assert_eq!(actual.stderr, "");
    assert!(!actual.stdout.contains(TOKEN));
    assert!(!actual.stdout.contains("FORMAL-PRIVATE-REMOTE"));
    for ch in actual.stdout.chars() {
        let c = ch as u32;
        assert!(
            ch == '\n' || (c >= 32 && c != 127 && !(128..=159).contains(&c)),
            "terminal control char in stdout: {:?}",
            actual.stdout
        );
    }

    let mut lines = vec![format!("PDD CLI: {VERSION}")];
    let parsed: Option<Value> = if status == 200 {
        serde_json::from_str(body).ok()
    } else {
        None
    };
    let ok_sha = parsed
        .as_ref()
        .and_then(Value::as_object)
        .and_then(|o| o.get("engine_sha"))
        .filter(|v| expected_build_safe(v))
        .and_then(Value::as_str);
    if let Some(sha) = ok_sha {
        lines.push(format!(
            "PDD interpreter: {}",
            &sha.to_ascii_lowercase()[..8]
        ));
        let fmts = parsed.as_ref().and_then(|v| v.get("formats"));
        lines.push(format!(
            "Interface formats: {}",
            expected_list_display(fmts.and_then(|f| f.get("interface")))
        ));
        lines.push(format!(
            "Test formats: {}",
            expected_list_display(fmts.and_then(|f| f.get("test")))
        ));
        lines.push(format!(
            "App-map formats: {}",
            expected_list_display(fmts.and_then(|f| f.get("app_map")))
        ));
    } else {
        lines.push("PDD interpreter: unknown".to_string());
    }
    let expected_stdout = format!("{}\n", lines.join("\n"));
    assert_eq!(actual.stdout, expected_stdout, "body={body}");
}

#[test]
fn formal_interpreter_build_oracle_builds_formats_and_statuses() {
    let chars: Vec<char> = (0u8..128)
        .map(char::from)
        .chain(['\u{0085}', 'é', '\u{2028}', '\u{2029}'])
        .collect();

    // Build SHA boundary positions + lengths 0..=42 + nonstrings
    let baseline = "a".repeat(40);
    for pos in [0usize, 1, 19, 39] {
        for &ch in &chars {
            let mut s = baseline.clone();
            let mut out = String::new();
            for (i, orig) in s.chars().enumerate() {
                out.push(if i == pos { ch } else { orig });
            }
            s = out;
            let body =
                json!({ "engine_sha": s, "formats": {}, "message": REMOTE_NOISE }).to_string();
            check_oracle(200, &body);
        }
    }
    for len in 0..=42 {
        let body = json!({ "engine_sha": "a".repeat(len), "formats": {} }).to_string();
        check_oracle(200, &body);
    }
    check_oracle(
        200,
        &json!({ "engine_sha": SHA, "formats": {} }).to_string(),
    );
    check_oracle(
        200,
        &json!({ "engine_sha": SHA.to_ascii_uppercase(), "formats": {} }).to_string(),
    );
    for non_str in [
        json!(null),
        json!(false),
        json!(40),
        json!({}),
        json!([SHA]),
    ] {
        check_oracle(
            200,
            &json!({ "engine_sha": non_str, "formats": {} }).to_string(),
        );
    }

    // Format ID boundaries, counts 0/1/32/33, poisoned items, 4^3 independent slots
    let field_states = [
        None,
        Some(json!([])),
        Some(json!(["prompt-runtime.z", "prompt-runtime.a"])),
        Some(json!(["prompt-runtime.a\n"])),
    ];
    for f1 in &field_states {
        for f2 in &field_states {
            for f3 in &field_states {
                let mut fmts = serde_json::Map::new();
                if let Some(v) = f1 {
                    fmts.insert("interface".to_string(), v.clone());
                }
                if let Some(v) = f2 {
                    fmts.insert("test".to_string(), v.clone());
                }
                if let Some(v) = f3 {
                    fmts.insert("app_map".to_string(), v.clone());
                }
                let body = json!({ "engine_sha": SHA, "formats": fmts }).to_string();
                check_oracle(200, &body);
            }
        }
    }
    for cnt in [0usize, 1, 32, 33] {
        let list: Vec<String> = (0..cnt)
            .map(|i| format!("prompt-runtime.fmt-{i}"))
            .collect();
        let body = json!({ "engine_sha": SHA, "formats": { "interface": list, "test": [], "app_map": [] } }).to_string();
        check_oracle(200, &body);
    }

    // HTTP statuses 100..=599 + malformed JSON
    let good_body =
        json!({ "engine_sha": SHA, "formats": { "interface": [], "test": [], "app_map": [] } })
            .to_string();
    for status in 100u16..=599 {
        check_oracle(status, &good_body);
    }
    for bad in ["", "{", "not-json", "[]", "null", "{} {}"] {
        check_oracle(200, bad);
    }
}

#[test]
fn setup_init_doctor_and_release_helpers_work_cleanly() {
    assert_eq!(parse_release_version("v0.1.53"), Some("0.1.53".to_string()));
    assert!(is_newer_release("0.1.53", "0.1.52"));
    assert!(!is_newer_release("0.1.52", "0.1.52"));
    let picked =
        pick_latest_release(&json!({ "tag_name": "v0.2.0", "prerelease": false, "draft": false }))
            .unwrap();
    assert_eq!(picked.version, "0.2.0");

    // `pdd init` idempotence & stack detection
    let repo = tempdir().unwrap();
    fs::write(repo.path().join("Cargo.toml"), "[package]\nname=\"demo\"\n").unwrap();
    let stack = detect_project_stack(repo.path());
    assert_eq!(stack.language.as_deref(), Some("rust"));
    assert_eq!(stack.test_command.as_deref(), Some("cargo test"));

    let first = init_project(repo.path()).unwrap();
    assert!(first.changed);
    let content = fs::read_to_string(&first.file).unwrap();
    assert!(content.contains(PDD_BLOCK));
    let second = init_project(repo.path()).unwrap();
    assert!(!second.changed);

    // `pdd setup --skills-dir` installs marked skill cleanly
    let home = tempdir().unwrap();
    let custom_skills = home.path().join("my-skills");
    let fake_bin = home.path().join("bin");
    fs::create_dir_all(&fake_bin).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        for (name, body) in [
            ("git", "#!/bin/sh\nexit 0\n"),
            ("node", "#!/bin/sh\necho v22.16.0\n"),
        ] {
            let p = fake_bin.join(name);
            fs::write(&p, body).unwrap();
            fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).unwrap();
        }
    }
    let mut env = BTreeMap::new();
    env.insert(
        "HOME".to_string(),
        home.path().to_string_lossy().into_owned(),
    );
    env.insert("PATH".to_string(), fake_bin.to_string_lossy().into_owned());
    env.insert("PDD_NO_UPDATE_CHECK".to_string(), "1".to_string());
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let code = run_setup(
        &RunSetupOptions {
            package_root: None,
            current_bin: None,
            cwd: repo.path(),
            env: &env,
            yes: true,
            update: false,
            interactive: false,
            skills_dir: Some(&custom_skills.to_string_lossy()),
            skip_host_warnings: true,
            agents: &[],
            prompt_space: false,
        },
        Cursor::new(Vec::<u8>::new()),
        &mut stdout,
        &mut stderr,
    );
    assert_eq!(code, 0, "stderr={}", String::from_utf8_lossy(&stderr));
    assert!(custom_skills.join("pdd/SKILL.md").exists());
    assert!(custom_skills.join("pdd/.pdd-skill.json").exists());

    // `pdd doctor` produces valid `pdd.doctor.v1` report
    let report = collect_doctor_report(&DoctorOptions {
        package_root: None,
        current_bin: None,
        cwd: repo.path(),
        env: &env,
        home: Some(home.path()),
        json: true,
        check_login_shells: false,
        probe_timeout_ms: Some(1_000),
        node_version: Some("v22.16.0"),
        system_roots: Some(&[]),
        login_shells: Some(&[]),
        uid_override: Some(Some(1000)),
        spawn_override: None,
    });
    assert_eq!(report.schema_version, "pdd.doctor.v1");
    let formatted = format_doctor_report(&report, Some(&home.path().to_string_lossy()));
    assert!(formatted.contains("pdd doctor"));
}
