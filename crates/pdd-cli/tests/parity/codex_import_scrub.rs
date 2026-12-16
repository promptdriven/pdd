use super::{env_map, run, write_exec, FakeCloud, Out};
use serde_json::json;
use std::fs;
use std::path::PathBuf;
use tempfile::{tempdir, TempDir};

const EXISTING_TOKEN: &str = "fixture-local-refresh";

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
        fs::write(&auth_path, auth_bytes(EXISTING_TOKEN)).unwrap();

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

    fn run_args(&self, cloud: &FakeCloud, extra_args: &[&str]) -> Out {
        let home = self.root.path();
        let env = env_map(&[
            ("HOME", home.display().to_string()),
            ("PDD_STATE_DIR", home.join("state").display().to_string()),
            ("PDD_ACCOUNTS_URL", cloud.origin.clone()),
            ("PDD_TOKEN", "fixture-cloud-token".into()),
            ("PDD_CODEX_BIN", home.join("codex").display().to_string()),
            ("DAEMON_LOG", self.daemon_log.display().to_string()),
        ]);
        let mut args = vec!["accounts", "import", "--provider", "codex"];
        args.extend_from_slice(extra_args);
        run(&args, home, &env)
    }
}

#[test]
fn blocks_codex_import_default_leaving_auth_daemon_and_cloud_untouched() {
    let fixture = ImportFixture::new();
    let cloud = FakeCloud::start(|_, _| (500, json!({"error": "should_not_be_called"})));
    let original = fs::read(&fixture.auth_path).unwrap();

    let out = fixture.run_args(&cloud, &["--label", "demo"]);
    assert_eq!(out.code, 2, "{}\n{}", out.stdout, out.stderr);
    let combined = format!("{}\n{}", out.stdout, out.stderr);
    assert!(combined.contains("refresh_token_reused"), "{combined}");
    assert!(
        combined.contains("pdd accounts add --provider codex"),
        "{combined}"
    );
    assert!(!combined.contains(EXISTING_TOKEN), "{combined}");
    assert_eq!(fs::read(&fixture.auth_path).unwrap(), original);
    assert!(!fixture.daemon_log.exists());
    assert!(cloud.requests().is_empty(), "{:?}", cloud.requests());
}

#[test]
fn blocks_codex_import_with_custom_from_path_without_touching_source() {
    let fixture = ImportFixture::new();
    let custom_dir = fixture.root.path().join("profiles/second");
    fs::create_dir_all(&custom_dir).unwrap();
    let custom_auth = custom_dir.join("auth.json");
    let custom_bytes = auth_bytes("fixture-custom-refresh");
    fs::write(&custom_auth, &custom_bytes).unwrap();

    let cloud = FakeCloud::start(|_, _| (500, json!({"error": "should_not_be_called"})));
    let out = fixture.run_args(&cloud, &["--from", custom_dir.to_str().unwrap()]);
    assert_eq!(out.code, 2, "{}\n{}", out.stdout, out.stderr);
    let combined = format!("{}\n{}", out.stdout, out.stderr);
    assert!(
        combined.contains("pdd accounts add --provider codex"),
        "{combined}"
    );
    assert_eq!(fs::read(&custom_auth).unwrap(), custom_bytes);
    assert!(!fixture.daemon_log.exists());
    assert!(cloud.requests().is_empty(), "{:?}", cloud.requests());
}

#[test]
fn blocks_codex_import_with_replace_without_calling_cloud() {
    let fixture = ImportFixture::new();
    let original = fs::read(&fixture.auth_path).unwrap();
    let cloud = FakeCloud::start(|_, _| (500, json!({"error": "should_not_be_called"})));

    let out = fixture.run_args(&cloud, &["--label", "demo", "--replace"]);
    assert_eq!(out.code, 2, "{}\n{}", out.stdout, out.stderr);
    assert_eq!(fs::read(&fixture.auth_path).unwrap(), original);
    assert!(!fixture.daemon_log.exists());
    assert!(cloud.requests().is_empty(), "{:?}", cloud.requests());
}
