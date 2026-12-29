// Prompt: prompts/cli/code-space-jit.prompt.md
#![cfg(unix)]

use serde_json::json;
use sha2::{Digest, Sha256};
use std::{fs, path::Path, process::Command};

const BIN: &str = env!("CARGO_BIN_EXE_pdd");

fn sha256_file(path: &Path) -> String {
    hex::encode(Sha256::digest(fs::read(path).unwrap()))
}

#[test]
fn compiled_pdd_binary_runs_java_door_v2_adapter_end_to_end() {
    let root = tempfile::tempdir().unwrap();
    let home = tempfile::tempdir().unwrap();
    let repo = root.path().join("java-repo");
    fs::create_dir_all(repo.join("prompts")).unwrap();
    fs::create_dir_all(repo.join("src/main/java/demo")).unwrap();
    fs::create_dir_all(repo.join("user_stories")).unwrap();
    fs::create_dir_all(repo.join("tests")).unwrap();
    let git_out = Command::new("git")
        .current_dir(&repo)
        .args(["init", "-q"])
        .output()
        .unwrap();
    assert!(git_out.status.success(), "git init failed");

    let owner = "prompts/greeter.prompt.md";
    fs::write(repo.join(owner), "# Greeter\n\nGreets with fixed clock.\n").unwrap();
    fs::write(
        repo.join("pom.xml"),
        "<project><modelVersion>4.0.0</modelVersion><artifactId>java-greeter</artifactId></project>\n",
    )
    .unwrap();
    fs::write(
        repo.join("src/main/java/demo/Greeter.java"),
        "// Prompt: prompts/greeter.prompt.md\npackage demo;\nimport java.time.Instant;\nimport java.util.LinkedHashMap;\nimport java.util.Map;\n\npublic class Greeter {\n    public static Map<String, Object> greet(String name, String greeting) {\n        String g = greeting == null ? \"Hello\" : greeting;\n        Map<String, Object> out = new LinkedHashMap<>();\n        out.put(\"msg\", g + \", \" + name + \"!\");\n        out.put(\"epoch\", Instant.now().getEpochSecond());\n        return out;\n    }\n}\n",
    )
    .unwrap();
    fs::write(
        repo.join("user_stories/greeter.md"),
        "# Greeter\n\nAs a user, I want a Java greeting, so that I verify Java door.\n\n## Acceptance criteria\n\n1. **greet-default** Greets Ada with default greeting and fixed clock.\n",
    )
    .unwrap();
    fs::write(
        repo.join("tests/greeter.json"),
        json!({
            "entry_path": owner,
            "steps": [{
                "id": "s1",
                "op": "greet",
                "input": {"name": "Ada"},
                "checks": {
                    "greet-default": [
                        ["result", "/msg", "=", "Hello, Ada!"],
                        ["result", "/epoch", "=", 1781519400]
                    ]
                }
            }]
        })
        .to_string(),
    )
    .unwrap();

    let pom_hash = sha256_file(&repo.join("pom.xml"));
    let java_hash = sha256_file(&repo.join("src/main/java/demo/Greeter.java"));
    let jar_rel = pdd_runtime::code_jit::java_door_jar_rel_path();
    fs::write(
        repo.join("pdd.json"),
        json!({
            "code": {
                "targets": {
                    (owner): {
                        "kind": "door",
                        "build": [BIN, pdd_runtime::code_jit::DOOR_BUILD_JAVA_ARG],
                        "start": ["java", "-jar", jar_rel],
                        "inputs": ["pom.xml"],
                        "env": ["PATH", "HOME", "JAVA_HOME"],
                        "setup": {
                            "modules": {
                                (owner): {
                                    "file": "src/main/java/demo/Greeter.java",
                                    "operations": {"greet": ["name", "greeting"]}
                                }
                            },
                            "file_hashes": {
                                "pom.xml": pom_hash,
                                "src/main/java/demo/Greeter.java": java_hash
                            },
                            "fixed_time": "2026-06-15T10:30:00Z"
                        }
                    }
                }
            }
        })
        .to_string(),
    )
    .unwrap();

    let inherited_path = std::env::var("PATH").unwrap_or_else(|_| "/usr/bin:/bin".into());
    let run_java = |args: &[&str]| {
        let mut cmd = Command::new(BIN);
        cmd.args(args)
            .current_dir(&repo)
            .env_clear()
            .env("HOME", home.path())
            .env("PATH", &inherited_path)
            .env("PDD_RUNTIME_RUNNER_PATH", "/missing");
        if let Ok(val) = std::env::var("JAVA_HOME") {
            cmd.env("JAVA_HOME", val);
        }
        cmd.output().unwrap()
    };

    let test_out = run_java(&["test", "--approve-workspace"]);
    assert!(
        test_out.status.success(),
        "java test failed: stdout={} stderr={}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );

    let call_out = run_java(&[
        owner,
        "--call",
        "greet",
        "--input",
        r#"{"name":"Ada"}"#,
        "--json",
    ]);
    assert!(
        call_out.status.success(),
        "java call failed: stdout={} stderr={}",
        String::from_utf8_lossy(&call_out.stdout),
        String::from_utf8_lossy(&call_out.stderr)
    );
    let v: serde_json::Value = serde_json::from_slice(&call_out.stdout).unwrap();
    assert_eq!(v["ok"], true, "{v}");
    assert_eq!(v["engine"], "local code", "{v}");
    assert_eq!(v["result"]["msg"], "Hello, Ada!", "{v}");
    assert_eq!(v["result"]["epoch"], 1781519400, "{v}");

    let check_out = run_java(&[
        "door",
        "check",
        owner,
        "--call",
        "greet",
        "--input",
        r#"{"name":"Grace","greeting":"Hi"}"#,
        "--json",
    ]);
    assert!(
        check_out.status.success(),
        "java door check failed: {}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    let cv: serde_json::Value = serde_json::from_slice(&check_out.stdout).unwrap();
    assert_eq!(cv["ok"], true, "{cv}");
    assert_eq!(cv["result"]["msg"], "Hi, Grace!", "{cv}");
    assert_eq!(cv["result"]["epoch"], 1781519400, "{cv}");
}
