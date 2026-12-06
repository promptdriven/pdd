//! #3940: when `pdd-bindings.json` changes, `pdd lint --diff` scopes only the binding entries
//! that differ from the base, not every entry in the manifest.

use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::Command;

fn git(dir: &Path, args: &[&str]) {
    let ok = Command::new("git")
        .args(["-c", "user.email=t@example.com", "-c", "user.name=t"])
        .args(args)
        .current_dir(dir)
        .status()
        .expect("git")
        .success();
    assert!(ok, "git {args:?}");
}

fn bindings(entries: &[(&str, &str)]) -> String {
    let modules: Vec<String> = entries
        .iter()
        .map(|(module, prompt)| format!(r#"{{"module":"{module}","prompt":"{prompt}"}}"#))
        .collect();
    format!(
        r#"{{"schema_version":"pdd.bindings.v1","modules":[{}]}}"#,
        modules.join(",")
    )
}

/// A repo with four prompts that each own one module. `base` is the committed
/// `pdd-bindings.json` (or none).
fn repo(base: Option<&str>) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    let root = dir.path();
    fs::create_dir_all(root.join("prompts")).expect("mkdir");
    fs::create_dir_all(root.join("src")).expect("mkdir");
    for name in ["a", "b", "c", "d"] {
        fs::write(
            root.join(format!("prompts/{name}.prompt.md")),
            format!("# {name}\n\nDoes {name}.\n"),
        )
        .expect("write prompt");
        fs::write(
            root.join(format!("src/{name}.mjs")),
            format!("export const {name} = 1;\n"),
        )
        .expect("write code");
    }
    if let Some(text) = base {
        fs::write(root.join("pdd-bindings.json"), text).expect("write bindings");
    }
    git(root, &["init", "-q"]);
    git(root, &["add", "-A"]);
    git(root, &["commit", "-q", "-m", "base"]);
    dir
}

fn scoped_prompts(root: &Path, head: &str) -> u64 {
    fs::write(root.join("pdd-bindings.json"), head).expect("write bindings");
    let out = Command::new(env!("CARGO_BIN_EXE_pdd"))
        .args(["lint", "--diff", "HEAD", "--json"])
        .current_dir(root)
        .env("HOME", root)
        .env("PDD_NO_UPDATE_CHECK", "1")
        .output()
        .expect("run pdd");
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let json: Value = serde_json::from_slice(&out.stdout).expect("json");
    json["counts"]["prompts"].as_u64().expect("prompt count")
}

const A: (&str, &str) = ("src/a.mjs", "prompts/a.prompt.md");
const B: (&str, &str) = ("src/b.mjs", "prompts/b.prompt.md");
const C: (&str, &str) = ("src/c.mjs", "prompts/c.prompt.md");

#[test]
fn adding_one_binding_scopes_only_that_binding() {
    let dir = repo(Some(&bindings(&[A, B])));
    assert_eq!(scoped_prompts(dir.path(), &bindings(&[A, B, C])), 1);
}

#[test]
fn changing_a_binding_scopes_its_old_and_new_prompt() {
    let dir = repo(Some(&bindings(&[A, B, C])));
    let moved = ("src/b.mjs", "prompts/d.prompt.md");
    assert_eq!(scoped_prompts(dir.path(), &bindings(&[A, moved, C])), 2);
}

#[test]
fn removing_a_binding_scopes_its_prompt() {
    let dir = repo(Some(&bindings(&[A, B, C])));
    assert_eq!(scoped_prompts(dir.path(), &bindings(&[A, C])), 1);
}

#[test]
fn unreadable_base_manifest_still_scopes_every_binding() {
    let dir = repo(Some("{ not json"));
    assert_eq!(scoped_prompts(dir.path(), &bindings(&[A, B, C])), 3);

    let dir = repo(None);
    assert_eq!(scoped_prompts(dir.path(), &bindings(&[A, B, C])), 3);
}
