// Prompt: prompts/cli/runtime-seam.prompt.md

use super::*;

fn words(items: &[&str]) -> Vec<String> {
    items.iter().map(|w| w.to_string()).collect()
}

fn display_env(no_browser: bool) -> BTreeMap<String, String> {
    let mut env = BTreeMap::from([("DISPLAY".to_string(), ":0".to_string())]);
    if no_browser {
        env.insert("PDD_NO_BROWSER".to_string(), "1".to_string());
    }
    env
}

#[test]
fn check_fresh_is_forwarded_as_cache_clear() {
    let ext = CheckOptionsExt {
        base: CheckOptions {
            fresh: true,
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    let (map, _) = build_check_options_json(&ext);
    assert_eq!(map.get("--cache-clear"), Some(&Value::Bool(true)));
    assert!(!map.contains_key("--fresh"));
}

#[test]
fn check_step_is_forwarded_as_string_array_and_skips_verification() {
    let ext = CheckOptionsExt {
        base: CheckOptions {
            steps: vec!["s1".to_string(), "s2".to_string()],
            max_calls: Some(5),
            max_total_calls: Some(12),
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    let (map, _) = build_check_options_json(&ext);
    assert_eq!(map.get("--step"), Some(&json!(["s1", "s2"])));
    assert_eq!(map.get("--max-calls"), Some(&json!(5)));
    assert_eq!(map.get("--max-total-calls"), Some(&json!(12)));
    assert!(!verification::is_verification(&ext));
}

#[test]
fn check_single_request_forwards_independently_of_no_restart_replacement() {
    let (default_map, _) = build_check_options_json(&CheckOptionsExt::default());
    assert!(!default_map.contains_key("--single-request"));
    assert!(!default_map.contains_key("--no-restart-replacement"));

    let single_only = CheckOptionsExt {
        base: CheckOptions {
            single_request: true,
            cache_clear: true,
            max_calls: Some(5),
            max_total_calls: Some(12),
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    let (map, _) = build_check_options_json(&single_only);
    assert_eq!(map.get("--single-request"), Some(&Value::Bool(true)));
    assert_eq!(map.get("--cache-clear"), Some(&Value::Bool(true)));
    assert_eq!(map.get("--max-calls"), Some(&json!(5)));
    assert_eq!(map.get("--max-total-calls"), Some(&json!(12)));
    assert!(!map.contains_key("--no-restart-replacement"));

    let restart_only = CheckOptionsExt {
        base: CheckOptions {
            no_restart_replacement: true,
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    let (map, _) = build_check_options_json(&restart_only);
    assert_eq!(
        map.get("--no-restart-replacement"),
        Some(&Value::Bool(true))
    );
    assert!(!map.contains_key("--single-request"));

    let both = CheckOptionsExt {
        base: CheckOptions {
            single_request: true,
            no_restart_replacement: true,
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    let (map, _) = build_check_options_json(&both);
    assert_eq!(map.get("--single-request"), Some(&Value::Bool(true)));
    assert_eq!(
        map.get("--no-restart-replacement"),
        Some(&Value::Bool(true))
    );
}

#[test]
fn single_request_with_incompatible_check_modes_fails_closed_before_node() {
    let cwd = tempfile::tempdir().unwrap();
    let env = BTreeMap::new();
    let incompatible = [
        CheckOptions {
            single_request: true,
            lint_only: true,
            ..CheckOptions::default()
        },
        CheckOptions {
            single_request: true,
            local_only: true,
            ..CheckOptions::default()
        },
        CheckOptions {
            single_request: true,
            remote: true,
            ..CheckOptions::default()
        },
        CheckOptions {
            single_request: true,
            files: true,
            ..CheckOptions::default()
        },
        CheckOptions {
            single_request: true,
            read: Some(None),
            ..CheckOptions::default()
        },
        CheckOptions {
            single_request: true,
            retry: Some("20261220-100000-ab12".to_string()),
            ..CheckOptions::default()
        },
        CheckOptions {
            single_request: true,
            reconcile: Some("20261220-100000-ab12".to_string()),
            ..CheckOptions::default()
        },
        CheckOptions {
            single_request: true,
            reconcile_stale: true,
            ..CheckOptions::default()
        },
        CheckOptions {
            single_request: true,
            explain_bindings: true,
            ..CheckOptions::default()
        },
    ];
    for base in incompatible {
        let ext = CheckOptionsExt {
            base,
            ..CheckOptionsExt::default()
        };
        assert_eq!(run_check_ext(cwd.path(), &[], &ext, &env), 2);
    }
}

#[test]
fn check_no_open_is_forwarded_only_when_requested() {
    let mut ext = CheckOptionsExt::default();
    assert!(!build_check_options_json(&ext).0.contains_key("--no-open"));
    ext.base.no_open = true;
    assert_eq!(
        build_check_options_json(&ext).0["--no-open"],
        Value::Bool(true)
    );
}

#[test]
fn affected_check_forwards_the_resolved_anchor() {
    let mut ext = CheckOptionsExt::default();
    ext.base.affected = true;
    let (flags, _) = build_check_options_json(&ext);
    assert!(!flags.contains_key("--base"));
    let anchor = "e7fdf7640066d71ad16a86fbcbb9c6a10a18af4f";
    ext.base.affected_base_sha = Some(anchor.to_string());
    let (flags, _) = build_check_options_json(&ext);
    assert_eq!(
        flags.get("--base"),
        Some(&Value::String(anchor.to_string()))
    );
}

#[test]
fn unsupported_check_forms_fail_closed_before_node() {
    let cwd = tempfile::tempdir().unwrap();
    let env = BTreeMap::new();
    let lf_fresh = CheckOptionsExt {
        base: CheckOptions {
            last_failed: true,
            fresh: true,
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    assert_eq!(run_check_ext(cwd.path(), &[], &lf_fresh, &env), 2);
    let lf_cache_clear = CheckOptionsExt {
        base: CheckOptions {
            last_failed: true,
            cache_clear: true,
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    assert_eq!(run_check_ext(cwd.path(), &[], &lf_cache_clear, &env), 2);
    let retry_unresolved = CheckOptionsExt {
        retry_unresolved: Some("20261125-100000-ab12".to_string()),
        ..CheckOptionsExt::default()
    };
    assert_eq!(run_check_ext(cwd.path(), &[], &retry_unresolved, &env), 2);
    let step_with_lf = CheckOptionsExt {
        base: CheckOptions {
            steps: vec!["s1".to_string()],
            last_failed: true,
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    assert_eq!(run_check_ext(cwd.path(), &[], &step_with_lf, &env), 2);
    let step_blank = CheckOptionsExt {
        base: CheckOptions {
            steps: vec!["   ".to_string()],
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    assert_eq!(
        run_check_ext(cwd.path(), &["orders".to_string()], &step_blank, &env),
        2
    );
    let step_no_target = CheckOptionsExt {
        base: CheckOptions {
            steps: vec!["s1".to_string()],
            ..CheckOptions::default()
        },
        ..CheckOptionsExt::default()
    };
    assert_eq!(run_check_ext(cwd.path(), &[], &step_no_target, &env), 2);
    assert_eq!(
        run_check_ext(
            cwd.path(),
            &["a".to_string(), "b".to_string()],
            &step_no_target,
            &env
        ),
        2
    );
}

#[test]
fn serve_sends_explicit_ports_as_text_and_bare_flag_as_true() {
    let serve = |port: u16, explicit_port: bool| {
        let ext = TryOptionsExt {
            base: TryOptions {
                serve: Some(port),
                ..TryOptions::default()
            },
            serve_options: ServeOptions {
                explicit_port,
                ..ServeOptions::default()
            },
            ..TryOptionsExt::default()
        };
        build_try_options_json(&ext, &words(&["."]), &display_env(false))
            .get("--serve")
            .cloned()
    };
    assert_eq!(serve(0, true), Some(Value::String("0".to_string())));
    assert_eq!(serve(9000, true), Some(Value::String("9000".to_string())));
    assert_eq!(serve(0, false), Some(Value::Bool(true)));
}

#[test]
fn no_open_is_kept_off_direct_cli_runs_only() {
    let no_open = |argv: &[&str], base: TryOptions, no_browser: bool| {
        let ext = TryOptionsExt {
            base,
            ..TryOptionsExt::default()
        };
        build_try_options_json(&ext, &words(argv), &display_env(no_browser))
            .contains_key("--no-open")
    };
    let asked = TryOptions {
        no_open: true,
        ..TryOptions::default()
    };
    // A direct program run (prompt plus program args, --show-data, -q or --quiet) never
    // gets --no-open, because the runtime client refuses it there.
    assert!(!no_open(
        &["prompts/calc.prompt.md", "add", "1"],
        asked.clone(),
        false
    ));
    assert!(!no_open(
        &["prompts/calc.prompt.md"],
        TryOptions {
            quiet: true,
            ..asked.clone()
        },
        false
    ));
    assert!(!no_open(
        &["prompts/calc.prompt.md", "add"],
        TryOptions::default(),
        true
    ));
    // Browser and session runs keep --no-open.
    assert!(no_open(
        &["prompts/app.prompt.md"],
        TryOptions {
            page: true,
            ..asked.clone()
        },
        false
    ));
    assert!(no_open(&["my-story"], asked.clone(), false));
    // A lone --data may open a browser session, so the person's --no-open stays; with program
    // args it is a direct program run and --no-open is left out.
    let with_data = TryOptions {
        data_file: Some("world.json".to_string()),
        ..asked.clone()
    };
    assert!(no_open(
        &["prompts/app.prompt.md"],
        with_data.clone(),
        false
    ));
    assert!(!no_open(
        &["prompts/calc.prompt.md", "add"],
        with_data.clone(),
        false
    ));
    // Extra words after a Story are not a direct CLI run, so PDD_NO_BROWSER still applies.
    assert!(no_open(&["my-story", "extra"], TryOptions::default(), true));
}

#[test]
fn try_options_forward_budget_above_1000_and_auto_rollover() {
    let ext = TryOptionsExt {
        base: TryOptions {
            serve: Some(0),
            max_calls: Some(2000),
            no_open: true,
            ..TryOptions::default()
        },
        serve_options: ServeOptions {
            explicit_port: true,
            auto_rollover: true,
            ..ServeOptions::default()
        },
        ..TryOptionsExt::default()
    };
    let map = build_try_options_json(&ext, &words(&["."]), &display_env(true));
    assert_eq!(map.get("--max-calls"), Some(&json!(2000)));
    assert_eq!(map.get("--auto-rollover"), Some(&json!(true)));
    assert_eq!(map.get("--serve"), Some(&json!("0")));
}

#[test]
fn try_options_forward_host_mode_and_surfaces() {
    let ext = TryOptionsExt {
        base: TryOptions {
            serve: Some(4317),
            no_open: true,
            ..TryOptions::default()
        },
        serve_options: ServeOptions {
            explicit_port: true,
            host_mode: Some("mcp-app".to_string()),
            surfaces: Some("player".to_string()),
            ..ServeOptions::default()
        },
        ..TryOptionsExt::default()
    };
    let map = build_try_options_json(&ext, &words(&["."]), &display_env(true));
    assert_eq!(map.get("--serve"), Some(&json!("4317")));
    assert_eq!(map.get("--host-mode"), Some(&json!("mcp-app")));
    assert_eq!(map.get("--surfaces"), Some(&json!("player")));

    let plain = TryOptionsExt {
        base: TryOptions {
            serve: Some(0),
            ..TryOptions::default()
        },
        ..TryOptionsExt::default()
    };
    let plain_map = build_try_options_json(&plain, &words(&["."]), &display_env(true));
    assert!(!plain_map.contains_key("--host-mode"));
    assert!(!plain_map.contains_key("--surfaces"));
}
