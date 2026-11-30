use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

use pdd_core::core::discovery::{
    criterion_content_id, is_story_path, is_test_folder_json, match_tests, parse_prompt_metadata,
};
use pdd_core::core::glob::{compile_glob_matcher, matches_glob, MAX_GLOB_LEN, MAX_GLOB_WILDCARDS};
use pdd_core::core::paths::{
    canonical_repo_path, classify_path, format_teaching_diagnostic, is_production_surface_file,
    is_secret_path, is_test_owned_path, is_test_prompt_path, resolve_default_base_ref,
    resolve_user_path, scrub_child_env, EnvPair, MAX_CANONICAL_PATH_BYTES,
};
use pdd_core::core::prove::verify_config::{
    detect_repo_test_command, match_capabilities, match_verify_paths, parse_verify_config,
    project_status_verify, VerifyConfig, VerifyPathConfig,
};
use pdd_core::core::scenario_preflight::{preflight_app_map_json, preflight_scenario_json};

/// Deterministic seeded mulberry32 PRNG for Tier 1 zero-install formal property verification.
struct Mulberry32 {
    state: u32,
}

impl Mulberry32 {
    fn new(seed: u32) -> Self {
        Self { state: seed }
    }
    fn next_u32(&mut self) -> u32 {
        self.state = self.state.wrapping_add(0x6D2B_79F5);
        let mut t = self.state;
        t = (t ^ (t >> 15)).wrapping_mul(t | 1);
        t ^= t.wrapping_add((t ^ (t >> 7)).wrapping_mul(t | 61));
        t ^ (t >> 14)
    }
    fn range(&mut self, bound: usize) -> usize {
        (self.next_u32() as usize) % bound
    }
}

#[test]
fn formal_canonical_repo_path_grid_and_prng() {
    // Exhaustive ASCII casing grid for `.git` (all 2^3 = 8 casings of g/i/t)
    for mask in 0u8..8 {
        let g = if mask & 1 != 0 { 'G' } else { 'g' };
        let i = if mask & 2 != 0 { 'I' } else { 'i' };
        let t = if mask & 4 != 0 { 'T' } else { 't' };
        let seg = format!(".{g}{i}{t}");
        for candidate in [
            seg.clone(),
            format!("{seg}/config"),
            format!("sub/{seg}/HEAD"),
            format!("a/b/{seg}"),
        ] {
            let res = canonical_repo_path(&candidate);
            assert!(
                !res.ok && res.error.as_deref() == Some("dot-git-segment"),
                "must reject .git casing {candidate}"
            );
            assert!(
                is_secret_path(&candidate),
                "non-canonical path must fail-closed as secret"
            );
        }
    }

    // Exhaustive control bytes 0x00..=0x1f and 0x7f
    for b in (0u8..=0x1f).chain(std::iter::once(0x7f)) {
        let s = format!("src/a{}b.rs", b as char);
        let res = canonical_repo_path(&s);
        assert!(!res.ok && res.error.as_deref() == Some("control-char"));
    }

    // Exact length boundary: 1000 bytes valid, 1001 bytes rejected
    let ok_1000 = "a".repeat(MAX_CANONICAL_PATH_BYTES);
    assert!(canonical_repo_path(&ok_1000).ok);
    let bad_1001 = "a".repeat(MAX_CANONICAL_PATH_BYTES + 1);
    let r_1001 = canonical_repo_path(&bad_1001);
    assert!(!r_1001.ok && r_1001.error.as_deref() == Some("too-long"));

    // Forbidden forms grid
    for bad in [
        "",
        "/abs/path.rs",
        "C:foo/bar.rs",
        "d:a.rs",
        "src\\pay.rs",
        "src//pay.rs",
        "src/pay.rs/",
        "./src/pay.rs",
        "src/./pay.rs",
        "src/../pay.rs",
        "..",
        ".",
    ] {
        assert!(!canonical_repo_path(bad).ok, "must reject {bad:?}");
    }

    // Seeded PRNG over 400 random path worlds verifying idempotency and resolve_user_path containment
    let mut rng = Mulberry32::new(0xC0DE_1001);
    let segs = ["src", "core", "tests", "pay.rs", "a-b_c.md", ".env", "docs"];
    for _ in 0..400 {
        let depth = 1 + rng.range(5);
        let mut parts = Vec::with_capacity(depth);
        for _ in 0..depth {
            parts.push(segs[rng.range(segs.len())]);
        }
        let path = parts.join("/");
        let c1 = canonical_repo_path(&path);
        assert!(c1.ok);
        let p1 = c1.path.unwrap();
        let c2 = canonical_repo_path(&p1);
        assert_eq!(c2.path.as_deref(), Some(p1.as_str()));

        // resolve_user_path with leading "./" normalizes identically
        let r = resolve_user_path("", &format!("./{p1}"));
        assert!(r.ok && r.path.as_deref() == Some(p1.as_str()));

        // Escaping with depth + 1 ".." ALWAYS fails with exact refusal format
        let escape = format!("{}outside.rs", "../".repeat(depth + 1));
        let esc_res = resolve_user_path(&p1, &escape);
        assert!(!esc_res.ok);
        assert_eq!(
            esc_res.error.as_deref(),
            Some(format!("{escape} is not a file path inside this repository.").as_str())
        );
    }
}

/// Independent brute-force recursive reference oracle on tiny domains (length <= 8) to cross-check DP glob matcher.
fn glob_oracle_seg(p: &[char], s: &[char]) -> bool {
    match (p.first(), s.first()) {
        (None, None) => true,
        (Some('*'), _) => {
            glob_oracle_seg(&p[1..], s) || (!s.is_empty() && glob_oracle_seg(p, &s[1..]))
        }
        (Some('?'), Some(_)) => glob_oracle_seg(&p[1..], &s[1..]),
        (Some(pc), Some(sc)) if pc == sc => glob_oracle_seg(&p[1..], &s[1..]),
        _ => false,
    }
}

fn glob_oracle(pat_segs: &[&str], path_segs: &[&str]) -> bool {
    match (pat_segs.first(), path_segs.first()) {
        (None, None) => true,
        (Some(&"**"), _) => {
            glob_oracle(&pat_segs[1..], path_segs)
                || (!path_segs.is_empty() && glob_oracle(pat_segs, &path_segs[1..]))
        }
        (Some(ps), Some(ts)) => {
            let pc: Vec<char> = ps.chars().collect();
            let tc: Vec<char> = ts.chars().collect();
            glob_oracle_seg(&pc, &tc) && glob_oracle(&pat_segs[1..], &path_segs[1..])
        }
        _ => false,
    }
}

#[test]
fn formal_glob_dp_equivalence_and_linear_bounds() {
    // 1. Bounds enforcement
    assert!(compile_glob_matcher("").is_err());
    assert!(compile_glob_matcher(&"a".repeat(MAX_GLOB_LEN)).is_ok());
    assert!(compile_glob_matcher(&"a".repeat(MAX_GLOB_LEN + 1)).is_err());
    assert!(compile_glob_matcher("src\\*.rs").is_err());
    assert!(compile_glob_matcher("src/\x00.rs").is_err());

    // Exact wildcard limit: 12 allowed, 13 rejected
    let ok_12 = ["*"; MAX_GLOB_WILDCARDS].join("/");
    assert!(compile_glob_matcher(&ok_12).is_ok());
    let bad_13 = vec!["*"; MAX_GLOB_WILDCARDS + 1].join("/");
    assert!(compile_glob_matcher(&bad_13).is_err());

    // 2. Worst-case backtracking-trap pattern with 12 wildcards must complete in linear time (< 50ms)
    let adversarial_pat = "**/a*a*a*a*a*a*a*a*a*a*b";
    let matcher = compile_glob_matcher(adversarial_pat).expect("11 wildcards valid");
    let adversarial_path = format!("{}/{}", vec!["x"; 20].join("/"), "a".repeat(200));
    let start = Instant::now();
    let matched = matcher.is_match(&adversarial_path);
    assert!(!matched);
    assert!(
        start.elapsed().as_millis() < 50,
        "glob matcher must be linear-time DP, took {:?}",
        start.elapsed()
    );

    // 3. Seeded PRNG equivalence against independent brute-force oracle over 500 pattern/path pairs
    let mut rng = Mulberry32::new(0x5EED_610B);
    let pat_pieces = ["a", "b", "a*", "*b", "a?b", "*", "**", "ab"];
    let path_pieces = ["a", "b", "ab", "aab", "abb", "axb", "bb"];

    for _ in 0..500 {
        let p_len = 1 + rng.range(4);
        let s_len = 1 + rng.range(4);
        let p_segs: Vec<&str> = (0..p_len)
            .map(|_| pat_pieces[rng.range(pat_pieces.len())])
            .collect();
        let s_segs: Vec<&str> = (0..s_len)
            .map(|_| path_pieces[rng.range(path_pieces.len())])
            .collect();
        let pat = p_segs.join("/");
        let path = s_segs.join("/");
        let dp_res = matches_glob(&pat, &path);
        assert!(dp_res.ok, "valid pattern {pat} failed: {:?}", dp_res.error);
        let oracle = glob_oracle(&p_segs, &s_segs);
        assert_eq!(
            dp_res.matched, oracle,
            "DP vs oracle mismatch for pat={pat:?} path={path:?}"
        );
    }
}

#[test]
fn formal_default_base_ref_exhaustive_precedence_and_env_scrubbing() {
    // Exhaustive 2^5 = 32 subset grid over all 5 candidate refs
    let ordered = [
        "origin/HEAD",
        "origin/main",
        "origin/master",
        "main",
        "master",
    ];
    for mask in 0u8..32 {
        let mut refs = Vec::new();
        let mut expected = None;
        for (idx, r) in ordered.iter().enumerate() {
            if mask & (1 << idx) != 0 {
                refs.push(r.to_string());
                if expected.is_none() {
                    expected = Some(r.to_string());
                }
            }
        }
        // Reverse order to prove precedence is independent of input order
        refs.reverse();
        assert_eq!(resolve_default_base_ref(&refs), expected);
    }

    // Seeded PRNG env scrubbing invariant across 200 random environments
    let mut rng = Mulberry32::new(0xE11F_5C8B);
    let blocked = [
        "VIRTUAL_ENV",
        "virtual_env",
        "PYTHONHOME",
        "NODE_OPTIONS",
        "NODE_TEST_CONTEXT",
        "CLAUDECODE",
        "SSH_AUTH_SOCK",
        "NPM_TOKEN",
        "GH_TOKEN",
        "GITHUB_ACTIONS",
        "ANTHROPIC_API_KEY",
        "OPENAI_KEY",
        "GEMINI_API_KEY",
        "AWS_SECRET_ACCESS_KEY",
        "PDD_API_KEY",
        "CUSTOM_SECRET",
        "DB_PASSWORD",
    ];
    let allowed = [
        "PATH",
        "HOME",
        "LANG",
        "LC_ALL",
        "CARGO_HOME",
        "RUSTUP_HOME",
        "MY_APP_MODE",
    ];

    for _ in 0..200 {
        let mut env = Vec::new();
        let mut expected_kept = Vec::new();
        let count = 4 + rng.range(12);
        for idx in 0..count {
            if rng.range(2) == 0 {
                let k = blocked[rng.range(blocked.len())];
                env.push(EnvPair {
                    key: k.to_string(),
                    value: format!("secret-{idx}"),
                });
            } else {
                let k = allowed[rng.range(allowed.len())];
                let pair = EnvPair {
                    key: k.to_string(),
                    value: format!("val-{idx}"),
                };
                expected_kept.push(pair.clone());
                env.push(pair);
            }
        }
        let scrubbed = scrub_child_env(&env);
        assert_eq!(scrubbed, expected_kept);
    }
}

#[test]
fn formal_match_tests_pairing_conflicts_and_status_verify_run_omission() {
    let mut rng = Mulberry32::new(0xD15C_0001);
    let stems = ["alpha", "beta", "gamma", "delta"];

    for world in 0..250 {
        let mut files = Vec::new();
        let mut story_texts = BTreeMap::new();
        let n_stories = 1 + rng.range(stems.len());
        for s in &stems[..n_stories] {
            let sp = format!("user_stories/{s}.md");
            files.push(sp.clone());
            story_texts.insert(
                sp,
                format!("# {s}\n\n## Acceptance criteria\n\n1. Prints \"{s}\".\n"),
            );
            files.push(format!("prompts/{s}.prompt.md"));
        }

        // Add paired test, variant test, orphan test, or duplicate basename conflict
        match world % 4 {
            0 => {
                files.push(format!("test/runtime/{}.json", stems[0]));
                files.push(format!("test/runtime/{}.edge.json", stems[0]));
            }
            1 => {
                files.push("test/runtime/unmatched_orphan.json".to_string());
                // Non-scenario fixture JSON under test/fixtures/ must be ignored!
                files.push("test/fixtures/sample.json".to_string());
                files.push("tests/tsconfig.json".to_string());
            }
            2 => {
                // Duplicate basename conflict across two test folders
                files.push(format!("test/a/{}.json", stems[0]));
                files.push(format!("tests/b/{}.json", stems[0]));
            }
            _ => {
                // Multi-story prefix ambiguity: alpha.md and alpha.sub.md vs alpha.sub.json
                let sp2 = "user_stories/alpha.sub.md".to_string();
                files.push(sp2.clone());
                story_texts.insert(
                    sp2,
                    "# Sub\n\n## Acceptance criteria\n\n1. Exits with code 0.\n".to_string(),
                );
                files.push("test/runtime/alpha.sub.json".to_string());
            }
        }

        let res = match_tests(&files, &story_texts, true);

        // Invariant 1: Every output list is sorted ascending in ASCII order
        assert!(res.prompts.windows(2).all(|w| w[0] <= w[1]));
        assert!(res.stories.windows(2).all(|w| w[0].path <= w[1].path));
        assert!(res.tests.windows(2).all(|w| w[0].path <= w[1].path));
        assert!(res.orphans.windows(2).all(|w| w[0].path <= w[1].path));
        assert!(res
            .untested
            .windows(2)
            .all(|w| w[0].story_path <= w[1].story_path));

        // Invariant 2: test/fixtures/sample.json and tests/tsconfig.json NEVER appear in tests or orphans
        assert!(!is_test_folder_json("test/fixtures/sample.json"));
        assert!(!is_test_folder_json("tests/tsconfig.json"));
        assert!(res
            .orphans
            .iter()
            .all(|o| !o.path.contains("fixtures") && !o.path.ends_with("tsconfig.json")));

        // Invariant 3: Specific conflict worlds always record a non-null problem
        if world % 4 == 2 {
            assert!(res.tests.iter().any(|t| t
                .problem
                .as_deref()
                .is_some_and(|p| p.contains("Keep one."))));
        }
        if world % 4 == 3 {
            assert!(res.tests.iter().any(|t| t
                .problem
                .as_deref()
                .is_some_and(|p| p.contains("Rename one."))));
        }
        if world % 4 == 1 {
            assert_eq!(res.orphans.len(), 1);
        }
    }

    // Invariant: project_status_verify NEVER emits `"run"` for any VerifyConfig
    for k in 0..100 {
        let cfg = VerifyConfig {
            configured: true,
            load_status: if k % 5 == 0 { "invalid" } else { "ok" }.to_string(),
            source: Some("pdd.json".to_string()),
            test: Some("cargo test".to_string()),
            report: None,
            formal_command: None,
            mutation_command: None,
            paths: (0..(k % 6))
                .map(|i| VerifyPathConfig {
                    id: format!("path-{i}"),
                    name: format!("Path {i}"),
                    scope: None,
                    when: vec![format!("src/mod_{i}.rs")],
                    run: format!("SECRET_CMD_{i} --token xyz"),
                    needs: vec![],
                })
                .collect(),
            errors: if k % 5 == 0 {
                vec!["err".to_string()]
            } else {
                Vec::new()
            },
        };
        let proj = project_status_verify(&cfg, &[]);
        let val = serde_json::to_value(&proj).unwrap();
        let json_str = serde_json::to_string(&val).unwrap();
        assert!(
            !json_str.contains("SECRET_CMD"),
            "status verify must never leak run commands"
        );
        for p in val["paths"].as_array().unwrap() {
            assert!(p.get("run").is_none());
        }
        assert_eq!(val.get("errors").is_some(), !cfg.errors.is_empty());
    }
}

#[test]
fn formal_verify_config_scenario_preflight_and_classification_invariants() {
    // Scenario preflight: seed cycle detection & patch-null warning
    let vis: BTreeSet<String> = ["prompts/a.prompt.md".to_string()].into_iter().collect();
    let cyc_json = r#"{
        "entry_path": "prompts/a.prompt.md",
        "seeds": { "s1": { "$use": "s2" }, "s2": { "$use": "s1" } },
        "steps": [{ "id": "st1", "op": "go", "input": { "$use": "s1" }, "patch": { "k": null } }]
    }"#;
    let pf = preflight_scenario_json("test/runtime/a.json", cyc_json, None, None, &vis);
    assert!(pf.refusals.iter().any(|r| r.code == "seed-cycle"));
    assert!(pf
        .warnings
        .iter()
        .any(|w| w.contains("patch-null-deletes-key")));

    // App-map preflight: rejects > 16 timers & out-of-range interval_ms & missing prompt_path
    let bad_app_map = r#"{
        "schema_version": "prompt-runtime.app-map.v2",
        "screens": [{ "prompt_path": "prompts/missing.prompt.md" }],
        "timers": [{ "interval_ms": 500, "prompt_path": "prompts/a.prompt.md" }]
    }"#;
    let am = preflight_app_map_json("app-map.json", bad_app_map, &vis);
    assert!(am.refusals.len() >= 2);

    // Verify config parsing & capability override precedence
    let raw_cfg = r#"{
        "verify": {
            "test": "cargo test",
            "paths": [
                { "id": "p1", "when": ["src/**"], "run": "cargo test --test p1", "needs": ["docker", "tty"] }
            ]
        }
    }"#;
    let cfg = parse_verify_config(Some(raw_cfg), "pdd.json");
    assert_eq!(cfg.load_status, "ok");
    let matched = match_verify_paths(
        &cfg,
        &["src/a.rs".to_string(), "docs/readme.md".to_string()],
    );
    assert_eq!(matched.changed_surfaces, vec!["src/a.rs"]);
    assert!(matched.unmapped_surfaces.is_empty());
    assert_eq!(matched.matched.len(), 1);

    let mut probed = BTreeMap::new();
    probed.insert("tty".to_string(), true);
    probed.insert("docker".to_string(), false);
    let mut overrides = BTreeMap::new();
    overrides.insert("tty".to_string(), false);
    let caps = match_capabilities(
        &["docker".to_string(), "tty".to_string()],
        &probed,
        Some("docker"),
        &overrides,
    );
    assert!(!caps.satisfied);
    assert_eq!(caps.missing, vec!["tty"]); // explicit false override beats probed true; env enabled docker

    // Auto-detect priority checks
    assert_eq!(
        detect_repo_test_command(&["Cargo.toml".to_string()], true, None).as_deref(),
        Some("cargo test")
    );
    assert_eq!(
        detect_repo_test_command(
            &["go.mod".to_string(), "Cargo.toml".to_string()],
            true,
            None
        )
        .as_deref(),
        Some("go test ./...")
    );
    assert_eq!(
        detect_repo_test_command(&["pyproject.toml".to_string()], true, None).as_deref(),
        Some("PYTHONPATH=src pytest")
    );

    // Path classification consistency
    assert!(is_story_path("user_stories/core-cli.md"));
    assert!(!is_story_path("user_stories/README.md"));
    assert!(!is_story_path("user_stories/PLAN.md"));
    assert!(is_test_prompt_path("prompts/tests/pay.prompt.md"));
    assert!(!is_test_prompt_path("tests/fixtures/pay.prompt.md"));
    assert!(is_test_owned_path("tests/pay_test.rs"));
    assert!(!is_test_owned_path("prompts/tests/pay.prompt.md"));
    assert!(is_production_surface_file("src/docs/guide.md"));
    assert!(!is_production_surface_file("docs/guide.md"));
    let cl = classify_path("src/pay.rs", &[]);
    assert!(cl.canonical && !cl.is_secret && !cl.is_test_owned && cl.is_production_surface);

    // Criterion content ID determinism & length
    let cid = criterion_content_id("Exits 0", "user_stories/a.md");
    assert!(cid.starts_with("ac-sha256-"));
    assert_eq!(cid.len(), "ac-sha256-".len() + 48);

    // Prompt metadata parsing
    let pm = parse_prompt_metadata(
        "prompts/a.prompt.md",
        "---\nkind: native-only\nreason:\n---\n# A\n",
        &vis,
    );
    assert!(pm.frontmatter_error.is_some());

    // 4-part diagnostic formatting
    let diag =
        format_teaching_diagnostic("error", "diff", "a.rs", 0, "c", "inv.", "fix.", "pdd lint");
    assert_eq!(
        diag,
        "Error: diff: a.rs:1 [c] inv. Fix: fix. Rerun: `pdd lint`."
    );
}
