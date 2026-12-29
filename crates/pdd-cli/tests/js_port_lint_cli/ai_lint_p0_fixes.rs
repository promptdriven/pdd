//! End-to-end CLI tests for the 7 P0/P1/P2 `pdd lint --ai` fixes:
//! - Bug #1: `--ai-emit-pack` and `--ai-emit-verify` inline bounded linked files with 1-based line numbers
//! - Bug #2: `--provider pdd-codex` / `pdd-claude` / `pdd-agy` enrollment checks & `auto` Cloud fallback
//! - Bug #3: Bare `>12` auto-scoping to `--diff`, directory operand expansion, deterministic batches of 6
//! - Bug #6: Sanitized single-line provider error (no echoed prompt dumps)
//! - Bug #7: Always print summary line (provider, billing mode, cache status) even when findings > 0

use super::*;

#[test]
fn ai_lint_auto_scopes_past_12_targets_and_batches_explicit_folders_in_6() {
    let s = Sandbox::new();
    for i in 1..=15 {
        let name = format!("prompts/mod_{i:02}.prompt.md");
        s.write(
            &name,
            &format!("# Module {i:02}\n\nComputes item {i:02} deterministically.\n"),
        );
    }
    s.init("main");
    s.commit("init 15 prompts");
    s.fake_tool(
        "claude",
        "#!/bin/sh\ncat >/dev/null\necho '{\"findings\":[]}'\n",
    );

    let cache = s.scratch.join("cache");
    let cache_s = cache.to_string_lossy().into_owned();

    // 1. Bare `pdd lint --ai --ai-emit-pack` on 15 targets (>12) with clean tree auto-scopes to --diff (0 targets).
    let bare_clean = s.run_env(
        &["lint", "--ai", "--ai-emit-pack", "--provider", "claude"],
        &[("PDD_CACHE_DIR", &cache_s)],
    );
    assert_eq!(bare_clean.code, 0, "{bare_clean:?}");
    assert!(
        bare_clean.stderr.contains("auto-scoped to --diff")
            && bare_clean.stderr.contains("pdd lint --ai ."),
        "expected auto-scope note on stderr: {}",
        bare_clean.stderr
    );
    let clean_pack = bare_clean.json();
    assert_eq!(clean_pack["targets"].as_array().unwrap().len(), 0);
    assert_eq!(clean_pack["prompt"].as_str().unwrap(), "");

    // 2. Edit 2 prompts -> bare `pdd lint --ai --ai-emit-pack` selects ONLY those 2 targets.
    s.write(
        "prompts/mod_03.prompt.md",
        "# Module 03\n\nUpdated computation 03.\n",
    );
    s.write(
        "prompts/mod_11.prompt.md",
        "# Module 11\n\nUpdated computation 11.\n",
    );
    let bare_dirty = s.run_env(
        &["lint", "--ai", "--ai-emit-pack", "--provider", "claude"],
        &[("PDD_CACHE_DIR", &cache_s)],
    );
    assert_eq!(bare_dirty.code, 0, "{bare_dirty:?}");
    let bare_dirty_json = bare_dirty.json();
    let dirty_targets: Vec<&str> = bare_dirty_json["targets"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|t| t["path"].as_str())
        .collect();
    assert_eq!(
        dirty_targets,
        vec!["prompts/mod_03.prompt.md", "prompts/mod_11.prompt.md"]
    );

    // 3. Explicit `pdd lint --ai . --ai-emit-pack` expands `.` into 3 deterministic batches of 6 (6+6+3).
    let full_pack_out = s.run_env(
        &[
            "lint",
            "--ai",
            ".",
            "--ai-emit-pack",
            "--provider",
            "claude",
        ],
        &[("PDD_CACHE_DIR", &cache_s)],
    );
    assert_eq!(full_pack_out.code, 0, "{full_pack_out:?}");
    let full_pack = full_pack_out.json();
    assert_eq!(full_pack["batch_size"], 6);
    assert_eq!(full_pack["batch_count"], 3);
    assert_eq!(full_pack["targets"].as_array().unwrap().len(), 6);
    assert_eq!(full_pack["batches"].as_array().unwrap().len(), 3);
    assert_eq!(
        full_pack["batches"][2]["targets"].as_array().unwrap().len(),
        3
    );

    // 4. Live batched execution on `.` (15 targets -> 3 batches of 6, 6, 3) invokes provider 3 times,
    //    caches each batch independently, and hits warm cache (0 calls) on second run!
    let calls = s.scratch.join("batch-calls");
    s.fake_tool(
        "claude",
        &format!(
            "#!/bin/sh\ncat >/dev/null\necho call >> '{}'\necho '{{\"findings\":[]}}'\n",
            calls.display()
        ),
    );
    let run1 = s.run_env(
        &["lint", "--ai", ".", "--provider", "claude", "--json"],
        &[("PDD_CACHE_DIR", &cache_s)],
    );
    assert_eq!(run1.code, 0, "{run1:?}");
    let r1 = run1.json();
    assert_eq!(r1["ai_status"], "ok");
    assert_eq!(r1["cached"], false);
    assert_eq!(r1["targets"].as_array().unwrap().len(), 15);
    assert_eq!(
        fs::read_to_string(&calls).unwrap().lines().count(),
        3,
        "15 targets must run in exactly 3 batches of 6"
    );

    let run2 = s.run_env(
        &["lint", "--ai", ".", "--provider", "claude", "--json"],
        &[("PDD_CACHE_DIR", &cache_s)],
    );
    assert_eq!(run2.code, 0, "{run2:?}");
    let r2 = run2.json();
    assert_eq!(r2["ai_status"], "cached");
    assert_eq!(r2["cached"], true);
    assert_eq!(
        fs::read_to_string(&calls).unwrap().lines().count(),
        3,
        "second run must hit per-batch cache with 0 provider calls"
    );
}

#[test]
fn ai_lint_sanitizes_giant_provider_error_and_always_prints_summary_line() {
    let s = ai_repo();
    let cache = s.scratch.join("cache");
    let cache_s = cache.to_string_lossy().into_owned();

    // 1. Provider echoes huge prompt + secret + final error line to stderr -> ai_warning is bounded single line.
    s.fake_tool(
        "codex",
        r#"#!/bin/sh
cat >&2
printf '\033[31mERROR: 401 Unauthorized secret=tok_super_secret_987654\033[0m\n' >&2
exit 1
"#,
    );
    let fail = s.run_env(
        &["lint", "--ai", "--provider", "codex", "--json"],
        &[
            ("PDD_CACHE_DIR", &cache_s),
            ("CUSTOM_API_TOKEN", "tok_super_secret_987654"),
        ],
    );
    assert_eq!(fail.code, 0, "{fail:?}");
    let fj = fail.json();
    assert_eq!(fj["ai_status"], "unavailable");
    let warn = fj["ai_warning"].as_str().unwrap_or("");
    assert!(warn.contains("401 Unauthorized"), "warn={warn}");
    assert!(
        !warn.contains("=== TARGET FILES ==="),
        "warn leaked prompt: {warn}"
    );
    assert!(
        !warn.contains("tok_super_secret_987654"),
        "warn leaked secret: {warn}"
    );
    assert!(!warn.contains('\n'), "warn must be single line: {warn}");
    assert!(warn.len() < 320, "warn must be bounded: len={}", warn.len());

    // 2. When findings > 0, human output prints findings AND the trailing summary line with provider + billing mode + cache status.
    s.fake_tool(
        "claude",
        r#"#!/bin/sh
cat >/dev/null
printf '%s\n' '{"findings":[{"checklist":"coverage","severity":"high","file":"prompts/ok.prompt.md","line":3,"quote":"Own `src/ok.mjs`. Return 1.","message":"Missing negative case coverage.","suggestion":"Add error check."}]}'
"#,
    );
    let human1 = s.run_env(
        &["lint", "--ai", "--provider", "claude"],
        &[("PDD_CACHE_DIR", &cache_s)],
    );
    assert_eq!(human1.code, 0, "{human1:?}");
    assert!(
        human1
            .stdout
            .contains("[high] prompts/ok.prompt.md:3: coverage — Missing negative case coverage."),
        "stdout={}",
        human1.stdout
    );
    assert!(
        human1
            .stdout
            .contains("AI lint: 1 finding(s) (claude, personal,"),
        "human output must always print summary line when findings > 0; stdout={}",
        human1.stdout
    );

    // Warm cache hit prints `, cached` in the summary line!
    let human2 = s.run_env(
        &["lint", "--ai", "--provider", "claude"],
        &[("PDD_CACHE_DIR", &cache_s)],
    );
    assert_eq!(human2.code, 0, "{human2:?}");
    assert!(
        human2
            .stdout
            .contains("AI lint: 1 finding(s) (claude, personal,")
            && human2.stdout.contains(", cached)."),
        "cached human output must print cached summary line; stdout={}",
        human2.stdout
    );
}

#[test]
fn ai_lint_cloud_providers_check_enrollment_and_auto_falls_back_to_cloud() {
    let s = ai_repo();
    s.fake_tool("codex", "#!/bin/sh\nexit 0\n");
    s.fake_tool("claude", "#!/bin/sh\nexit 0\n");
    s.fake_tool("agy", "#!/bin/sh\nexit 0\n");

    let state = s.scratch.join("state");
    fs::create_dir_all(&state).unwrap();
    let state_s = state.to_string_lossy().into_owned();

    // Unenrolled: explicit `pdd-codex`, `pdd-claude`, `pdd-agy` report unavailable visibly.
    for prov in ["pdd-codex", "pdd-claude", "pdd-agy"] {
        let out = s.run_env(
            &["lint", "--ai", "--provider", prov, "--json"],
            &[("PDD_STATE_DIR", &state_s)],
        );
        assert_eq!(out.code, 0, "{prov}: {out:?}");
        let j = out.json();
        assert_eq!(j["ai_status"], "unavailable", "{prov}: {j:#}");
        assert_eq!(j["provider"], prov);
        assert_eq!(j["provider_mode"], "cloud");
        assert!(
            j["ai_warning"]
                .as_str()
                .unwrap_or("")
                .contains("not enrolled"),
            "{prov}: {j:#}"
        );
    }

    // Enrolled for codex + claude + agy with NO personal auth: `auto` picks `pdd-codex` (cloud)!
    fs::write(
        state.join("accounts-state.json"),
        r#"{"version":1,"enrolled":true,"providers":["codex","claude","agy"],"active":{}}"#,
    )
    .unwrap();
    let pack_auto = s.run_env(
        &["lint", "--ai", "--ai-emit-pack", "--provider", "auto"],
        &[("PDD_STATE_DIR", &state_s)],
    );
    assert_eq!(pack_auto.code, 0, "{pack_auto:?}");
    let pj = pack_auto.json();
    assert_eq!(pj["provider"], "pdd-codex");
    assert_eq!(pj["provider_mode"], "cloud");

    // Explicit `pdd-agy` is accepted and reports `provider_mode: "cloud"`.
    let pack_agy = s.run_env(
        &["lint", "--ai", "--ai-emit-pack", "--provider", "pdd-agy"],
        &[("PDD_STATE_DIR", &state_s)],
    );
    assert_eq!(pack_agy.code, 0, "{pack_agy:?}");
    assert_eq!(pack_agy.json()["provider"], "pdd-agy");
    assert_eq!(pack_agy.json()["provider_mode"], "cloud");

    // Retired standalone `gemini` stays rejected (exit 2).
    let bad_gem = s.run_env(
        &["lint", "--ai", "--provider", "gemini"],
        &[("PDD_STATE_DIR", &state_s)],
    );
    assert_eq!(bad_gem.code, 2, "{bad_gem:?}");
}
