use super::{env_map, run, seat, write_exec, FakeCloud, Out};
use serde_json::json;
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
