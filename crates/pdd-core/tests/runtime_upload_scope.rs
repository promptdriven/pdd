//! Native tests covering `user_stories/runtime-upload-scope.md` and
//! `prompts/cli/runtime-upload-scope.prompt.md` fail-closed invariants.

use pdd_core::discovery::{discover_project, discover_project_with_runtime_policy};
use pdd_core::runtime_scope::{
    check_regular_no_symlink, load_runtime_upload_policy, parse_runtime_upload_policy_json,
    UploadCandidate,
};
use pdd_core::workspace::WorkspacePolicy;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

fn write_file(root: &Path, rel: &str, content: &str) {
    let full = root.join(rel);
    if let Some(parent) = full.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(full, content).unwrap();
}

fn init_git(root: &Path) {
    assert!(Command::new("git")
        .args(["init", "-q"])
        .current_dir(root)
        .status()
        .unwrap()
        .success());
}

#[test]
fn story_parse_and_reject_invalid_runtime_scope_configs() {
    // Criterion 1: parse-runtime-scope
    let policy = parse_runtime_upload_policy_json(
        r#"{"runtime":{"root":"runtime","upload_allowlist":["runtime/prompts/**","runtime/tests/*.json"]}}"#,
    )
    .expect("valid runtime scope");
    assert!(policy.is_configured());
    assert_eq!(policy.root(), Some("runtime/"));
    assert_eq!(
        policy.upload_allowlist(),
        Some(
            &[
                "runtime/prompts/**".to_string(),
                "runtime/tests/*.json".to_string()
            ][..]
        )
    );

    // Unconfigured when absent or null
    let absent = parse_runtime_upload_policy_json(r#"{"verify":{"test":"true"}}"#).unwrap();
    assert!(!absent.is_configured());
    let null_rt = parse_runtime_upload_policy_json(r#"{"runtime":null}"#).unwrap();
    assert!(!null_rt.is_configured());

    // Explicit empty allowlist is valid and denies every path (fail-closed)
    let empty_allow =
        parse_runtime_upload_policy_json(r#"{"runtime":{"upload_allowlist":[]}}"#).unwrap();
    assert!(empty_allow.is_configured());
    assert!(!empty_allow.allows("runtime/prompts/a.prompt.md"));

    // Criterion 2: reject-unknown-or-traversal-config + comprehensive invalid matrix
    for bad in [
        "not json",
        "[]",
        r#"{"runtime":"runtime/"}"#,
        r#"{"runtime":{}}"#,
        r#"{"runtime":{"allowlist":["runtime/**"]}}"#,
        r#"{"runtime":{"root":"../outside"}}"#,
        r#"{"runtime":{"root":"runtime/../src"}}"#,
        r#"{"runtime":{"root":"/etc"}}"#,
        r#"{"runtime":{"root":"~/runtime"}}"#,
        r#"{"runtime":{"root":"C:/runtime"}}"#,
        r#"{"runtime":{"root":"."}}"#,
        r#"{"runtime":{"root":"./"}}"#,
        r#"{"runtime":{"root":"runtime/**"}}"#,
        r#"{"runtime":{"root":".git"}}"#,
        r#"{"runtime":{"root":".pdd"}}"#,
        r#"{"runtime":{"root":" runtime"}}"#,
        r#"{"runtime":{"upload_allowlist":"runtime/**"}}"#,
        r#"{"runtime":{"upload_allowlist":[123]}}"#,
        r#"{"runtime":{"upload_allowlist":[""]}}"#,
        r#"{"runtime":{"upload_allowlist":["../outside/**"]}}"#,
        r#"{"runtime":{"upload_allowlist":["runtime/../src/**"]}}"#,
        r#"{"runtime":{"upload_allowlist":["/abs/path"]}}"#,
        r#"{"runtime":{"upload_allowlist":["~/home/**"]}}"#,
        r#"{"runtime":{"upload_allowlist":["C:/win/**"]}}"#,
        r#"{"runtime":{"upload_allowlist":["runtime\\prompts/**"]}}"#,
        r#"{"runtime":{"upload_allowlist":[".git/**"]}}"#,
        r#"{"runtime":{"upload_allowlist":[".pdd/**"]}}"#,
        r#"{"runtime":{"upload_allowlist":["runtime/*/"]}}"#,
        r#"{"runtime":{"upload_allowlist":["a/*/*/*/*/*/*/*/*/*/*/*/*/*"]}}"#,
    ] {
        let err = parse_runtime_upload_policy_json(bad)
            .expect_err(&format!("expected failure for {bad}"));
        assert_eq!(err.code(), "runtime-config-invalid", "for {bad}: {err:?}");
        assert_eq!(err.exit_code(), 4);
    }
}

#[test]
fn story_allow_matching_paths_protected_paths_and_workspace_intersection() {
    // Criterion 3: allow-matching-paths-only
    let policy = parse_runtime_upload_policy_json(
        r#"{"runtime":{"root":"runtime","upload_allowlist":["runtime/prompts/**","runtime/tests/*.json"]}}"#,
    )
    .unwrap();
    assert_eq!(
        policy.check_path("runtime/prompts/billing.prompt.md", None),
        Ok(())
    );
    assert_eq!(
        policy.check_path("runtime/prompts/sub/nested.prompt.md", None),
        Ok(())
    );
    assert_eq!(
        policy.check_path("runtime/tests/billing.json", None),
        Ok(())
    );
    assert_eq!(
        policy.check_path("src/billing.py", None),
        Err("outside-runtime-root")
    );
    assert_eq!(
        policy.check_path("runtime/notes/draft.md", None),
        Err("outside-upload-allowlist")
    );
    assert_eq!(
        policy.check_path("runtime/tests/deep/billing.json", None),
        Err("outside-upload-allowlist")
    );
    assert_eq!(
        policy.check_path("../runtime/prompts/billing.prompt.md", None),
        Err("non-canonical-path")
    );

    // Criterion 4: block-protected-paths-under-glob
    let broad =
        parse_runtime_upload_policy_json(r#"{"runtime":{"upload_allowlist":["**"]}}"#).unwrap();
    for protected in [
        "runtime/.env",
        "runtime/.env.local",
        "runtime/secrets/api.txt",
        "runtime/keys/prod.pem",
        "runtime/id_rsa",
        ".pdd/cache/test/run.json",
        "runtime/.pdd/state.json",
        "runtime/prompts/app.prompt.svg",
        "runtime/product/arch.arch.svg",
        "pdd-workspace.json",
    ] {
        assert_eq!(
            broad.check_path(protected, None),
            Err("protected-path"),
            "must block {protected}"
        );
    }

    // Criterion 6: intersect-with-workspace-policy
    let rt_only =
        parse_runtime_upload_policy_json(r#"{"runtime":{"upload_allowlist":["runtime/**"]}}"#)
            .unwrap();
    let ws = WorkspacePolicy::from_allowed(vec!["runtime/prompts/".to_string()]);
    assert_eq!(
        rt_only.check_path("runtime/prompts/billing.prompt.md", Some(&ws)),
        Ok(())
    );
    assert_eq!(
        rt_only.check_path("runtime/tests/billing.json", Some(&ws)),
        Err("outside-workspace")
    );
}

#[test]
fn story_validate_upload_entries_rejects_symlinks_fail_closed() {
    // Criterion 5: reject-symlinks-fail-closed
    let policy = parse_runtime_upload_policy_json(
        r#"{"runtime":{"root":"runtime","upload_allowlist":["runtime/prompts/**"]}}"#,
    )
    .unwrap();
    let res = policy.validate_entries(
        &[
            UploadCandidate {
                path: "runtime/prompts/billing.prompt.md".to_string(),
                is_symlink: false,
                has_symlink_ancestor: false,
            },
            UploadCandidate {
                path: "runtime/prompts/leak.prompt.md".to_string(),
                is_symlink: true,
                has_symlink_ancestor: false,
            },
        ],
        None,
    );
    assert!(!res.ok);
    assert!(res.allowed_paths.is_empty());
    assert_eq!(res.rejected.len(), 1);
    assert_eq!(res.rejected[0].path, "runtime/prompts/leak.prompt.md");
    assert_eq!(res.rejected[0].code, "runtime-upload-symlink");

    // Ancestor symlink also fails closed
    let ancestor = policy.validate_entries(
        &[UploadCandidate {
            path: "runtime/prompts/nested.prompt.md".to_string(),
            is_symlink: false,
            has_symlink_ancestor: true,
        }],
        None,
    );
    assert!(!ancestor.ok);
    assert_eq!(ancestor.rejected[0].code, "runtime-upload-symlink");
}

#[cfg(unix)]
#[test]
fn disk_loader_and_symlink_guards_fail_closed() {
    use std::os::unix::fs::symlink;

    let tmp = tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let outside = tempdir().unwrap();
    write_file(outside.path(), "secret.txt", "TOP_SECRET");
    write_file(&root, "src/billing.py", "def charge(): return 1\n");
    write_file(&root, "runtime/prompts/app.prompt.md", "# App\n\nRuns.\n");

    // Regular file succeeds
    assert!(check_regular_no_symlink(&root, "runtime/prompts/app.prompt.md").unwrap());
    // Missing file returns Ok(false)
    assert!(!check_regular_no_symlink(&root, "runtime/prompts/absent.prompt.md").unwrap());

    // Leaf symlink pointing inside repo fails closed
    symlink(
        root.join("src/billing.py"),
        root.join("runtime/prompts/leak.prompt.md"),
    )
    .unwrap();
    let err = check_regular_no_symlink(&root, "runtime/prompts/leak.prompt.md").unwrap_err();
    assert_eq!(err.code(), "runtime-upload-symlink");
    assert_eq!(err.exit_code(), 4);

    // Leaf symlink pointing outside repo fails closed
    symlink(
        outside.path().join("secret.txt"),
        root.join("runtime/prompts/escape.prompt.md"),
    )
    .unwrap();
    let err = check_regular_no_symlink(&root, "runtime/prompts/escape.prompt.md").unwrap_err();
    assert_eq!(err.code(), "runtime-upload-symlink");

    // Symlink ancestor directory fails closed
    symlink(root.join("src"), root.join("runtime/linked_dir")).unwrap();
    let err = check_regular_no_symlink(&root, "runtime/linked_dir/billing.py").unwrap_err();
    assert_eq!(err.code(), "runtime-upload-symlink");

    // Symlinked pdd.json fails closed with runtime-config-unsafe
    write_file(
        outside.path(),
        "real-pdd.json",
        r#"{"runtime":{"root":"runtime"}}"#,
    );
    symlink(outside.path().join("real-pdd.json"), root.join("pdd.json")).unwrap();
    let err = load_runtime_upload_policy(&root).unwrap_err();
    assert_eq!(err.code(), "runtime-config-unsafe");
    assert_eq!(err.exit_code(), 4);
}

#[test]
fn discover_project_with_runtime_policy_scopes_hosted_without_affecting_local_discovery() {
    let tmp = tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    init_git(&root);
    write_file(
        &root,
        "pdd.json",
        r#"{"runtime":{"root":"runtime","upload_allowlist":["runtime/prompts/**","runtime/user_stories/**","runtime/tests/**"]}}"#,
    );
    write_file(&root, "runtime/prompts/app.prompt.md", "# App\n\nRuns.\n");
    write_file(
        &root,
        "runtime/user_stories/app.md",
        "# App\n\n## Acceptance criteria\n\n1. **ok** Returns ok.\n",
    );
    write_file(
        &root,
        "runtime/tests/app.json",
        r#"{"entry_path":"runtime/prompts/app.prompt.md","steps":[]}"#,
    );
    write_file(
        &root,
        "prompts/internal.prompt.md",
        "# Internal\n\nPrivate.\n",
    );
    write_file(
        &root,
        "user_stories/internal.md",
        "# Internal\n\n## Acceptance criteria\n\n1. **ok** Private.\n",
    );
    write_file(
        &root,
        "tests/internal.json",
        r#"{"entry_path":"prompts/internal.prompt.md","steps":[]}"#,
    );

    let local = discover_project(&root, true).unwrap();
    let local_tests: Vec<&str> = local.tests().iter().map(|t| t.path()).collect();
    assert_eq!(
        local_tests,
        vec!["runtime/tests/app.json", "tests/internal.json"]
    );

    let policy = load_runtime_upload_policy(&root).unwrap();
    let hosted = discover_project_with_runtime_policy(&root, true, &policy).unwrap();
    let hosted_tests: Vec<&str> = hosted.tests().iter().map(|t| t.path()).collect();
    assert_eq!(hosted_tests, vec!["runtime/tests/app.json"]);
}

#[test]
fn runtime_include_parse_precedence_legacy_fallback_and_validation() {
    use pdd_core::runtime_scope::{
        load_runtime_include, resolve_runtime_include_from_json, validate_runtime_include_paths,
        RuntimeIncludeSource, DEPRECATED_SOURCE_IGNORED_WARNING, DEPRECATED_SOURCE_WARNING,
    };

    // 1. parse-runtime-include: include-only keeps configured=false (unscoped)
    let policy = parse_runtime_upload_policy_json(
        r#"{"runtime":{"include":["docs/shared-policy.md","data/menu.json","docs/shared-policy.md"]}}"#,
    )
    .unwrap();
    assert!(!policy.is_configured());
    assert_eq!(policy.root(), None);
    assert_eq!(policy.upload_allowlist(), None);
    assert_eq!(
        policy.include(),
        Some(
            &[
                "docs/shared-policy.md".to_string(),
                "data/menu.json".to_string()
            ][..]
        )
    );
    let res = resolve_runtime_include_from_json(&policy, None).unwrap();
    assert_eq!(res.source, RuntimeIncludeSource::PddJson);
    assert_eq!(res.warning, None);
    assert_eq!(
        res.include,
        Some(vec![
            "docs/shared-policy.md".to_string(),
            "data/menu.json".to_string()
        ])
    );

    // 2. reject-unsafe-runtime-include
    for bad in [
        r#"{"runtime":{"include":["../secret.txt"]}}"#,
        r#"{"runtime":{"include":["docs/*.md"]}}"#,
        r#"{"runtime":{"include":["docs/?a.md"]}}"#,
        r#"{"runtime":{"include":[".env"]}}"#,
        r#"{"runtime":{"include":[".git/config"]}}"#,
        r#"{"runtime":{"include":[".pdd/cache/test/run.json"]}}"#,
        r#"{"runtime":{"include":["pdd-source.json"]}}"#,
        r#"{"runtime":{"include":["pdd-workspace.json"]}}"#,
        r#"{"runtime":{"include":["docs/"]}}"#,
        r#"{"runtime":{"include":["/etc/passwd"]}}"#,
        r#"{"runtime":{"include":["./docs/shared-policy.md"]}}"#,
        r#"{"runtime":{"include":"docs/shared-policy.md"}}"#,
        r#"{"runtime":{"include":[123]}}"#,
    ] {
        let err = parse_runtime_upload_policy_json(bad).unwrap_err();
        assert_eq!(err.code(), "runtime-config-invalid", "bad={bad}");
        assert_eq!(err.exit_code(), 4);
    }

    // 3. fallback-legacy-pdd-source
    let empty_policy = parse_runtime_upload_policy_json("{}").unwrap();
    let legacy = resolve_runtime_include_from_json(
        &empty_policy,
        Some(r#"{"include":["./docs/shared-policy.md","data/menu.json"]}"#),
    )
    .unwrap();
    assert_eq!(legacy.source, RuntimeIncludeSource::PddSourceJson);
    assert_eq!(
        legacy.include,
        Some(vec![
            "docs/shared-policy.md".to_string(),
            "data/menu.json".to_string()
        ])
    );
    assert_eq!(legacy.warning.as_deref(), Some(DEPRECATED_SOURCE_WARNING));

    // Malformed legacy pdd-source.json fails closed
    for bad_legacy in [
        "{not-json",
        r#"{"include":["docs/a.md"],"extra":1}"#,
        r#"{"include":["../escape.md"]}"#,
        r#"{"include":[".env"]}"#,
        r#"{"include":"docs/a.md"}"#,
    ] {
        let err = resolve_runtime_include_from_json(&empty_policy, Some(bad_legacy)).unwrap_err();
        assert_eq!(err.code(), "runtime-config-invalid", "legacy={bad_legacy}");
    }

    // 4. prefer-pdd-json-over-legacy (including explicit empty [])
    let override_policy =
        parse_runtime_upload_policy_json(r#"{"runtime":{"include":["data/menu.json"]}}"#).unwrap();
    let pref =
        resolve_runtime_include_from_json(&override_policy, Some(r#"{"include":["docs/old.md"]}"#))
            .unwrap();
    assert_eq!(pref.source, RuntimeIncludeSource::PddJson);
    assert_eq!(pref.include, Some(vec!["data/menu.json".to_string()]));
    assert_eq!(
        pref.warning.as_deref(),
        Some(DEPRECATED_SOURCE_IGNORED_WARNING)
    );

    let empty_override = parse_runtime_upload_policy_json(r#"{"runtime":{"include":[]}}"#).unwrap();
    let pref_empty =
        resolve_runtime_include_from_json(&empty_override, Some(r#"{"include":["docs/old.md"]}"#))
            .unwrap();
    assert_eq!(pref_empty.source, RuntimeIncludeSource::PddJson);
    assert_eq!(pref_empty.include, Some(vec![]));
    assert_eq!(
        pref_empty.warning.as_deref(),
        Some(DEPRECATED_SOURCE_IGNORED_WARNING)
    );

    // 5. keep-pdd-json-optional
    let none = resolve_runtime_include_from_json(&empty_policy, None).unwrap();
    assert_eq!(none.source, RuntimeIncludeSource::None);
    assert_eq!(none.include, None);
    assert_eq!(none.warning, None);

    // 6. On-disk load_runtime_include + scoped validate_runtime_include_paths
    let tmp = tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    write_file(&root, "runtime/data/menu.json", "{}\n");
    write_file(&root, "src/secret.py", "SECRET=1\n");
    let scoped = parse_runtime_upload_policy_json(
        r#"{"runtime":{"root":"runtime","upload_allowlist":["runtime/**"],"include":["runtime/data/menu.json"]}}"#,
    )
    .unwrap();
    assert!(scoped.is_configured());
    let loaded = load_runtime_include(&root, &scoped).unwrap();
    assert_eq!(loaded.source, RuntimeIncludeSource::PddJson);
    assert_eq!(loaded.warning, None);
    validate_runtime_include_paths(&root, &scoped, None, loaded.include.as_deref().unwrap())
        .unwrap();

    // Include outside runtime.root fails closed
    let outside_err =
        validate_runtime_include_paths(&root, &scoped, None, &["src/secret.py".to_string()])
            .unwrap_err();
    assert_eq!(outside_err.code(), "runtime-upload-outside-allowlist");
    assert_eq!(outside_err.exit_code(), 4);
}

#[cfg(unix)]
#[test]
fn symlinked_legacy_pdd_source_and_symlinked_include_target_fail_closed() {
    use pdd_core::runtime_scope::{
        load_runtime_include, validate_runtime_include_paths, RuntimeUploadPolicy,
    };
    use std::os::unix::fs::symlink;

    let tmp = tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let outside = tempdir().unwrap();
    write_file(outside.path(), "real-source.json", r#"{"include":[]}"#);
    symlink(
        outside.path().join("real-source.json"),
        root.join("pdd-source.json"),
    )
    .unwrap();

    let empty_policy = RuntimeUploadPolicy::unconfigured();
    let err = load_runtime_include(&root, &empty_policy).unwrap_err();
    assert_eq!(err.code(), "runtime-config-unsafe");
    assert_eq!(err.exit_code(), 4);

    // Symlinked included file inside allowlisted runtime root fails closed
    write_file(&root, "src/secret.py", "SECRET=1\n");
    fs::create_dir_all(root.join("runtime/data")).unwrap();
    symlink(
        root.join("src/secret.py"),
        root.join("runtime/data/leak.json"),
    )
    .unwrap();
    let scoped = parse_runtime_upload_policy_json(
        r#"{"runtime":{"root":"runtime","upload_allowlist":["runtime/**"],"include":["runtime/data/leak.json"]}}"#,
    )
    .unwrap();
    let err = validate_runtime_include_paths(&root, &scoped, None, scoped.include().unwrap())
        .unwrap_err();
    assert_eq!(err.code(), "runtime-upload-symlink");
    assert_eq!(err.exit_code(), 4);

    // Unscoped (configured: false) runtime.include ALSO fails closed on symlinked file and symlinked ancestor!
    let include_only =
        parse_runtime_upload_policy_json(r#"{"runtime":{"include":["runtime/data/leak.json"]}}"#)
            .unwrap();
    assert!(!include_only.is_configured());
    let err =
        validate_runtime_include_paths(&root, &include_only, None, include_only.include().unwrap())
            .unwrap_err();
    assert_eq!(err.code(), "runtime-upload-symlink");
    assert_eq!(err.exit_code(), 4);

    symlink(outside.path(), root.join("linked_outside")).unwrap();
    let ancestor_only = parse_runtime_upload_policy_json(
        r#"{"runtime":{"include":["linked_outside/real-source.json"]}}"#,
    )
    .unwrap();
    let err = validate_runtime_include_paths(
        &root,
        &ancestor_only,
        None,
        ancestor_only.include().unwrap(),
    )
    .unwrap_err();
    assert_eq!(err.code(), "runtime-upload-symlink");
    assert_eq!(err.exit_code(), 4);
}
