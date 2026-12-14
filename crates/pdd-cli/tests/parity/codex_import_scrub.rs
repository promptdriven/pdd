use super::{env_map, run, seat, write_exec, FakeCloud, Out};
use serde_json::json;
use serde_json::Value;
use std::fs;
use std::path::PathBuf;
use tempfile::{tempdir, TempDir};

const UPLOADED_TOKEN: &str = "fixture-uploaded-refresh";
const NEW_TOKEN: &str = "fixture-new-refresh";

fn auth_bytes(refresh_token: &str) -> Vec<u8> {
    format!(
        " {{ \"tokens\" : {}}}\n\n",
        json!({
            "access_token": "fixture-access",
            "refresh_token": refresh_token,
            "id_token": "fixture-id",
            "account_id": "fixture-account"
        })
    )
    .into_bytes()
}

struct ImportFixture {
    root: TempDir,
    auth_path: PathBuf,
    daemon_log: PathBuf,
}

impl ImportFixture {
    fn new() -> Self {
        let root = tempdir().unwrap();
        let source_home = root.path().join(".codex");
        fs::create_dir(&source_home).unwrap();
        let auth_path = source_home.join("auth.json");
        fs::write(&auth_path, auth_bytes(UPLOADED_TOKEN)).unwrap();

        let codex = root.path().join("codex");
        write_exec(
            &codex,
            "#!/bin/sh\nprintf '%s\\n' \"$*\" > \"$DAEMON_LOG\"\n",
        );
        let daemon_log = root.path().join("codex.log");
        Self {
            root,
            auth_path,
            daemon_log,
        }
    }

    fn run(&self, cloud: &FakeCloud) -> Out {
        let home = self.root.path();
        let env = env_map(&[
            ("HOME", home.display().to_string()),
            ("PDD_STATE_DIR", home.join("state").display().to_string()),
            ("PDD_ACCOUNTS_URL", cloud.origin.clone()),
            ("PDD_TOKEN", "fixture-cloud-token".into()),
            ("PDD_CODEX_BIN", home.join("codex").display().to_string()),
            ("DAEMON_LOG", self.daemon_log.display().to_string()),
        ]);
        run(
            &[
                "accounts",
                "import",
                "--provider",
                "codex",
                "--label",
                "demo",
            ],
            home,
            &env,
        )
    }
}

#[test]
fn preserves_a_refresh_token_changed_during_upload() {
    let fixture = ImportFixture::new();
    let source_path = fixture.auth_path.clone();
    let cloud = FakeCloud::start(move |request, _| {
        match (request.method.as_str(), request.path.as_str()) {
            ("POST", "/v1/accounts") => {
                assert_eq!(
                    request
                        .body
                        .pointer("/bundle/auth_json/tokens/refresh_token"),
                    Some(&json!(UPLOADED_TOKEN))
                );
                let replacement = source_path.with_file_name("auth.next");
                fs::write(&replacement, auth_bytes(NEW_TOKEN)).unwrap();
                fs::rename(&replacement, &source_path).unwrap();
                (
                    200,
                    json!({"account": seat("demo", json!({"state": "cooling", "five_hour_used_percent": 100}))}),
                )
            }
            ("POST", "/v1/accounts/lease") => (200, json!({"state": "all_cooling"})),
            _ => (404, json!({"error": "unexpected_request"})),
        }
    });
    let out = fixture.run(&cloud);
    assert_eq!(out.code, 0, "{}\n{}", out.stdout, out.stderr);
    assert_eq!(fs::read(&fixture.auth_path).unwrap(), auth_bytes(NEW_TOKEN));
    let stdout = out.stdout;
    assert!(
        stdout.contains(&format!(
            "Warning: Could not clear refresh_token from {}.",
            fixture.auth_path.display()
        )),
        "{stdout}"
    );
    assert!(!stdout.contains(NEW_TOKEN));
    assert!(!stdout.contains(UPLOADED_TOKEN));
    assert_eq!(
        fs::read_to_string(&fixture.daemon_log).unwrap(),
        "app-server daemon stop\n"
    );
}

#[test]
fn rejected_upload_leaves_auth_bytes_and_daemon_alone_without_leasing() {
    let fixture = ImportFixture::new();
    let cloud = FakeCloud::start(|request, _| {
        if request.method == "POST" && request.path == "/v1/accounts" {
            (403, json!({"error": "upload_denied"}))
        } else {
            (404, json!({"error": "unexpected_request"}))
        }
    });
    let original = fs::read(&fixture.auth_path).unwrap();
    let out = fixture.run(&cloud);
    assert_eq!(out.code, 1, "{}\n{}", out.stdout, out.stderr);
    assert_eq!(fs::read(&fixture.auth_path).unwrap(), original);
    assert!(!fixture.daemon_log.exists());
    let requests = cloud.requests();
    assert_eq!(requests.len(), 1, "{requests:?}");
    assert_eq!(requests[0].method, "POST");
    assert_eq!(requests[0].path, "/v1/accounts");
}

fn check_codex_import_scrub(already_enrolled: bool, refuse_scrub: bool) {
    let temp = tempdir().unwrap();
    let home = temp.path().join("home");
    let source_home = if already_enrolled {
        temp.path().join("imported-codex")
    } else {
        home.join(".codex")
    };
    fs::create_dir_all(&source_home).unwrap();
    let source = source_home.join("auth.json");
    let credentials = json!({
        "tokens": {
            "access_token": "fixture-access",
            "refresh_token": "fixture-refresh",
            "id_token": "fixture-id",
            "account_id": "fixture-account"
        }
    });
    fs::write(&source, credentials.to_string()).unwrap();

    let state = temp.path().join("state");
    let managed_auth = state.join("codex-home/auth.json");
    let upload_source = source.clone();
    let symlink_target = managed_auth.clone();
    let cloud = FakeCloud::start(
        move |req, _| match (req.method.as_str(), req.path.as_str()) {
            ("POST", "/v1/accounts") => {
                if refuse_scrub {
                    fs::create_dir_all(symlink_target.parent().unwrap()).unwrap();
                    fs::rename(&upload_source, &symlink_target).unwrap();
                    std::os::unix::fs::symlink(&symlink_target, &upload_source).unwrap();
                }
                (
                    200,
                    json!({
                        "account": seat("demo", json!({"state": "cooling", "five_hour_used_percent": 100})),
                        "already_enrolled": already_enrolled
                    }),
                )
            }
            ("POST", "/v1/accounts/lease") if already_enrolled => {
                (403, json!({"error": "lease_denied"}))
            }
            ("POST", "/v1/accounts/lease") => (200, json!({"state": "all_cooling"})),
            _ => (404, json!({"error": "unexpected_request"})),
        },
    );
    let codex = temp.path().join("codex");
    let daemon_log = temp.path().join("daemon.log");
    write_exec(
        &codex,
        "#!/bin/sh\nprintf '%s\\n' \"$CODEX_HOME\" \"$*\" > \"$DAEMON_LOG\"\n",
    );
    let env = env_map(&[
        ("HOME", home.display().to_string()),
        ("PDD_STATE_DIR", state.display().to_string()),
        ("PDD_ACCOUNTS_URL", cloud.origin.clone()),
        ("PDD_TOKEN", "fixture-cloud-token".into()),
        ("PDD_CODEX_BIN", codex.display().to_string()),
        ("DAEMON_LOG", daemon_log.display().to_string()),
    ]);
    let mut args = vec![
        "accounts",
        "import",
        "--provider",
        "codex",
        "--label",
        "demo",
    ];
    if already_enrolled {
        args.extend(["--from", source_home.to_str().unwrap()]);
    }
    let out = run(&args, temp.path(), &env);
    assert_eq!(out.code, 0, "{}\n{}", out.stdout, out.stderr);
    assert!(
        out.stdout.contains(if already_enrolled {
            "Already enrolled as demo"
        } else {
            "lease pending"
        }),
        "{}",
        out.stdout
    );
    assert!(cloud
        .requests()
        .iter()
        .any(|req| req.method == "POST" && req.path == "/v1/accounts/lease"));
    let source_after: Value = serde_json::from_slice(&fs::read(&source).unwrap()).unwrap();
    if refuse_scrub {
        let warning = format!(
            "Warning: Could not clear refresh_token from {}. Stock codex may sign this seat out if it refreshes the token.",
            source.display()
        );
        assert!(out.stdout.contains(&warning), "{}", out.stdout);
        assert_eq!(fs::read_link(&source).unwrap(), managed_auth);
        assert_eq!(source_after, credentials);
    } else {
        let mut expected = credentials;
        expected["tokens"]["refresh_token"] = json!("");
        assert_eq!(source_after, expected);
    }
    assert_eq!(
        fs::read_to_string(daemon_log).unwrap(),
        format!("{}\napp-server daemon stop\n", source_home.display())
    );
    assert!(!out.stdout.contains("fixture-refresh"));
}

#[test]
fn codex_import_scrub_cooling_seat() {
    check_codex_import_scrub(false, false);
}

#[test]
fn codex_import_scrub_reenrolled_seat_after_lease_error() {
    check_codex_import_scrub(true, false);
}

#[test]
fn codex_import_scrub_warns_on_refusal() {
    check_codex_import_scrub(false, true);
}

#[test]
fn codex_import_scrub_warns_on_reenrollment_refusal() {
    check_codex_import_scrub(true, true);
}
