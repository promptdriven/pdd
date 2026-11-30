use std::collections::BTreeSet;

use pdd_core::cli::parse_cli;
use pdd_core::core::owner::{
    header_entries, header_hash_state, prompt_header_hash, resolve_owners, HeadInput, PromptInput,
};
use pdd_core::core::prove::formal::{inspect_formal_file_binding, strip_comments_and_strings};
use pdd_core::core::prove::{classify_bug_contrast_base_failure, CmdExecOutput};
use pdd_core::core::story_lint::{lint_story, MAX_EXCERPT_CHARS};
use pdd_core::core::svg_lint::lint_svg_document;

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
fn formal_owner_fenced_blocks_truncation_and_advisory_invariants() {
    let mut rng = Mulberry32::new(0x0A1E_2026);
    let comment_styles = [
        "// Prompt:",
        "# Prompt:",
        "-- Prompt:",
        "; Prompt:",
        "/* Prompt:",
    ];

    // 1. Fenced code block immunity across 250 generated Markdown docs with nested fences
    for i in 0..250 {
        let outer_char = if rng.range(2) == 0 { '`' } else { '~' };
        let outer_len = 4 + rng.range(4); // 4..=7
        let inner_len = 3; // strictly shorter so inner fence NEVER closes outer fence
        let outer_fence: String = std::iter::repeat_n(outer_char, outer_len).collect();
        let inner_fence: String = std::iter::repeat_n(outer_char, inner_len).collect();
        let prefix = comment_styles[rng.range(comment_styles.len())];
        let closer = if prefix.starts_with("/*") { " */" } else { "" };

        let doc = format!(
            "# Doc {i}\n\n\
            {outer_fence}md\n\
            {prefix} prompts/fake1.prompt.md{closer}\n\
            {inner_fence}\n\
            {prefix} prompts/fake2.prompt.md{closer}\n\
            {outer_fence}\n"
        );
        let entries = header_entries(&doc, false);
        assert!(
            entries.is_empty(),
            "fenced code example must NEVER claim ownership (case {i}): {entries:?}"
        );
    }

    // 2. 4,096-byte head truncation invariant: cut final line is ALWAYS dropped
    let padding = "x".repeat(4_085);
    let cut_content = format!("{padding}\n// Prompt: prompts/cut.prompt.md\n");
    assert!(cut_content.len() > 4_096);
    assert!(
        header_entries(&cut_content, false).is_empty(),
        "header line cut across 4,096-byte boundary must be dropped"
    );
    // Complete line ending strictly before byte 4,096 IS detected
    let ok_content = format!("// Prompt: prompts/top.prompt.md\n{}\n", "y".repeat(5_000));
    let found = header_entries(&ok_content, false);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].prompt, "prompts/top.prompt.md");

    // 3. Binding > header precedence, dedup, and advisory hints NEVER populate owner/owners/source or certain=false
    for i in 0..200 {
        let mod_path = format!("src/mod_{i}.rs");
        let p_bind = format!("prompts/bind_{i}.prompt.md");
        let p_hdr = format!("prompts/hdr_{i}.prompt.md");
        let p_prose = format!("prompts/prose_{i}.prompt.md");
        let all = vec![
            mod_path.clone(),
            p_bind.clone(),
            p_hdr.clone(),
            p_prose.clone(),
        ];
        let prompts = vec![
            PromptInput {
                path: p_bind.clone(),
                content: "# B\n".to_string(),
            },
            PromptInput {
                path: p_hdr.clone(),
                content: "# H\n".to_string(),
            },
            PromptInput {
                path: p_prose.clone(),
                content: format!("# P\n\nOwn `{mod_path}`.\n"),
            },
        ];

        // Case A: advisory prose only -> owner=None, owners=[], source=None, certain=true
        let adv = resolve_owners(
            std::slice::from_ref(&mod_path),
            &all,
            None,
            false,
            &[HeadInput {
                path: mod_path.clone(),
                content: Some("pub fn x() {}\n".to_string()),
            }],
            &prompts,
        );
        assert_eq!(adv.files[0].owner, None);
        assert!(adv.files[0].owners.is_empty());
        assert_eq!(adv.files[0].source, None);
        assert!(adv.files[0].certain);
        assert!(adv.files[0].note.contains(&p_prose));

        // Case B: both binding and header -> binding first, header second, source="binding", certain=true
        let bindings = format!(
            r#"{{"schema_version":"pdd.bindings.v1","modules":[{{"module":"{mod_path}","prompt":"{p_bind}"}}]}}"#
        );
        let both = resolve_owners(
            std::slice::from_ref(&mod_path),
            &all,
            Some(&bindings),
            false,
            &[HeadInput {
                path: mod_path.clone(),
                content: Some(format!("// Prompt: {p_hdr}\n// Prompt: {p_bind}\n")),
            }],
            &prompts,
        );
        assert_eq!(both.files[0].owner.as_deref(), Some(p_bind.as_str()));
        assert_eq!(both.files[0].owners, vec![p_bind.clone(), p_hdr.clone()]);
        assert_eq!(both.files[0].source.as_deref(), Some("binding"));
        assert!(both.files[0].certain);
    }

    // 4. prompt_header_hash ignores status and prose_sha256 in Runtime interface
    let p_v1 = "# P\n\n<details><summary>Runtime interface</summary>\n\n```json\n{\"status\":\"draft\",\"prose_sha256\":\"aaaa\",\"entries\":[]}\n```\n</details>\n";
    let p_v2 = "# P\n\n<details><summary>Runtime interface</summary>\n\n```json\n{\"entries\":[],\"status\":\"approved\",\"prose_sha256\":\"bbbb\"}\n```\n</details>\n";
    assert_eq!(prompt_header_hash(p_v1), prompt_header_hash(p_v2));
    let hs = header_hash_state(Some(&prompt_header_hash(p_v1)), Some(p_v2));
    assert_eq!(hs.state, "current");
    assert!(!hs.legacy);
}

#[test]
fn formal_svg_safety_overlap_symmetry_and_sorting_invariants() {
    // 1. Unsafe XML/SVG payloads NEVER return ok=true
    let unsafe_svgs = [
        "<svg><unclosed>",
        "<not-svg viewBox=\"0 0 100 100\"/>",
        "<svg viewBox=\"0 0 100 100\"><script>alert(1)</script></svg>",
        "<svg viewBox=\"0 0 100 100\"><rect onclick=\"x()\" width=\"10\" height=\"10\"/></svg>",
        "<svg viewBox=\"0 0 100 100\"><a href=\"https://evil.test\"><rect width=\"10\" height=\"10\"/></a></svg>",
        "<svg viewBox=\"0 0 100 100\"><style>@import url(https://evil.test/x.css);</style></svg>",
        "<svg viewBox=\"0 0 100 100\"><foreignObject/></svg>",
        "<svg viewBox=\"0 0 0 100\"/>",
        "<svg viewBox=\"0 0 -10 100\"/>",
    ];
    for xml in unsafe_svgs {
        let res = lint_svg_document(
            "prompts/p.prompt.md",
            "# P\n",
            "prompts/v.ui.svg",
            xml,
            false,
        );
        assert!(
            !res.ok && !res.warnings.is_empty(),
            "must reject unsafe/invalid SVG: {xml}"
        );
    }

    // 2. Seeded PRNG over 250 random box pairs verifying exact overlap math, bounds math, symmetry & ASCII sorting
    let mut rng = Mulberry32::new(0x5F60_AA55);
    for _ in 0..250 {
        let ax = rng.range(180) as i32;
        let ay = rng.range(100) as i32;
        let aw = 10 + rng.range(80) as i32;
        let ah = 10 + rng.range(50) as i32;

        let bx = rng.range(180) as i32;
        let by = rng.range(100) as i32;
        let bw = 10 + rng.range(80) as i32;
        let bh = 10 + rng.range(50) as i32;

        let svg = format!(
            "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 200 120\">\
            <rect id=\"box-b\" x=\"{bx}\" y=\"{by}\" width=\"{bw}\" height=\"{bh}\"/>\
            <rect id=\"box-a\" x=\"{ax}\" y=\"{ay}\" width=\"{aw}\" height=\"{ah}\"/>\
            </svg>"
        );
        let prompt = "# Screen\n\n## Appearance\n\n`box-a`, `box-b`.\n";
        let res = lint_svg_document(
            "prompts/s.prompt.md",
            prompt,
            "prompts/s.ui.svg",
            &svg,
            false,
        );

        // Warnings are always ASCII-sorted and deduplicated
        assert!(res.warnings.windows(2).all(|w| w[0] < w[1]));

        let ov_w = (ax + aw).min(bx + bw) - ax.max(bx);
        let ov_h = (ay + ah).min(by + bh) - ay.max(by);
        let expected_overlap = ov_w > 2 && ov_h > 2;
        let reported_overlap = res
            .warnings
            .iter()
            .any(|w| w.contains("overlap #box-a / #box-b"));
        assert_eq!(
            reported_overlap, expected_overlap,
            "overlap mismatch for a=({ax},{ay},{aw},{ah}) b=({bx},{by},{bw},{bh}): {:?}",
            res.warnings
        );

        let a_oob = ax < -1 || ay < -1 || ax + aw > 201 || ay + ah > 121;
        let a_reported = res.warnings.iter().any(|w| w.contains("bounds #box-a"));
        assert_eq!(a_reported, a_oob);
    }
}

#[test]
fn formal_story_lint_cli_formal_binding_and_prove_classification_invariants() {
    let mut rng = Mulberry32::new(0xFA11_0042);

    // 1. Story lint: HTML comments preserve exact 1-based line numbers; problems sorted by (line, code); excerpts <= 140 chars
    let vis: BTreeSet<String> = ["prompts/ok.prompt.md".to_string()].into_iter().collect();
    for pad_lines in 0..10 {
        let comment = format!("<!--\n{}-->\n", "comment line\n".repeat(pad_lines));
        let expected_line = pad_lines + 6; // comment (pad_lines + 2), "# T", blank, "## Acceptance criteria", criterion
        let long_tail = "z".repeat(200);
        let story =
            format!("{comment}# T\n\n## Acceptance criteria\n1. Works correctly {long_tail}\n");
        let res = lint_story("user_stories/s.md", &story, true, Some(&vis));
        let vague = res
            .problems
            .iter()
            .find(|p| p.code == "story-vague-criterion")
            .expect("should detect vague criterion");
        assert_eq!(vague.line, expected_line);
        assert!(vague.excerpt.chars().count() <= MAX_EXCERPT_CHARS);
        assert!(res
            .problems
            .windows(2)
            .all(|w| (w[0].line, &w[0].code) <= (w[1].line, &w[1].code)));
    }

    // 2. CLI parser invariants: NUL bytes, unknown command + --help, invalid --timeout ALWAYS exit 2
    for t in [-100, -1, 0, 121, 999] {
        let r = parse_cli(&["prove".to_string(), "--timeout".to_string(), t.to_string()]);
        assert_eq!(r.exit_code, Some(2));
        assert_eq!(r.action, "error");
        assert!(r.stdout.is_empty());
    }
    for unknown in ["foo", "bar", "deploy", "test", "sync"] {
        let r = parse_cli(&[unknown.to_string(), "--help".to_string()]);
        assert_eq!(r.exit_code, Some(2));
        assert!(r.stdout.is_empty());
    }
    let nul = parse_cli(&["status".to_string(), "src/a\0b.rs".to_string()]);
    assert_eq!(nul.exit_code, Some(2));

    // 3. Static formal binding lexer: comments and string literals NEVER spoof imports or solver markers
    let repo_files = vec![
        "src/pay.rs".to_string(),
        "src/pay.py".to_string(),
        "src/pay.js".to_string(),
    ];
    let rust_spoof = r##"
        // use pdd_core::pay;
        /* #[kani::proof] use crate::pay; */
        fn f<'a>(s: &'a str) -> char {
            let _a = "use crate::pay; #[kani::proof]";
            let _b = r#"use crate::pay; kani::any"#;
            let _c = '\'';
            'x'
        }
    "##;
    let stripped = strip_comments_and_strings(rust_spoof, "rust");
    assert!(!stripped.contains("kani::proof"));
    assert!(!stripped.contains("use crate::pay"));
    let bind = inspect_formal_file_binding(
        "tests/spoof_formal.rs",
        rust_spoof,
        "rust",
        &["src/pay.rs".to_string()],
        &repo_files,
    );
    assert!(!bind.code_bound);
    assert!(!bind.has_code_bound_solver);
    assert_eq!(bind.tier, "proved_spec_model");
    assert!(!bind.satisfies_code_verification);

    // 4. Bug-contrast setup-error precedence: hard setup failure ALWAYS returns "setup-error" even when expect appears
    let hard_markers = [
        "ERR_MODULE_NOT_FOUND",
        "Cannot find module",
        "ModuleNotFoundError",
        "ERROR collecting",
        "command not found",
        "error[E0432]",
        "[build failed]",
        "ENOENT",
    ];
    for _ in 0..100 {
        let marker = hard_markers[rng.range(hard_markers.len())];
        let expect = format!("expected value {}", rng.range(1000));
        let out = CmdExecOutput {
            status: 1,
            stdout: String::new(),
            stderr: format!("{marker}: {expect}\n"),
            timed_out: false,
            signal: None,
        };
        assert_eq!(
            classify_bug_contrast_base_failure(&out, &expect),
            Some("setup-error")
        );
    }
}

#[test]
fn formal_utf8_multibyte_char_boundary_safety_across_all_parsers() {
    // 1. owner::header_entries with multi-byte UTF-8 straddling byte offsets 7 ("Prompt:") and 15 ("Generated from ")
    for sample in [
        "// ─── Header with box drawing\n",
        "// 123456é\n",
        "/* 12345678901234—bar */\n",
        "12345678901234é\n",
        "---\nprompt: 123456é\n---\n",
    ] {
        let _ = header_entries(sample, false);
    }

    // 2. formal_verify JS/TS import scanner with multi-byte UTF-8 chars (em-dash, ellipsis, accented, emoji)
    let js_utf8 = "import { pay } from '../src/pay.js';\nconst msg = 'Pay — café … ✅';\n";
    let binding = inspect_formal_file_binding(
        "tests/pay.formal.test.js",
        js_utf8,
        "js",
        &["src/pay.js".to_string()],
        &["src/pay.js".to_string()],
    );
    assert!(binding.code_bound);
    assert_eq!(binding.imported_production_modules, vec!["src/pay.js"]);

    // 3. svg_lint::lint_svg_document normalize_word_match with multi-byte UTF-8 prefix boundary rejection
    let svg_utf8 = "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 200 100\"><g id=\"lbl\"><rect x=\"10\" y=\"10\" width=\"80\" height=\"40\"/><text x=\"15\" y=\"35\">éa</text></g></svg>";
    let res = lint_svg_document(
        "prompts/s.prompt.md",
        "# Screen\n\n`lbl` shows éab and café.\n",
        "prompts/s.ui.svg",
        svg_utf8,
        false,
    );
    assert!(res.warnings.iter().any(|w| w.contains("label \"éa\"")));

    // 4. discovery::match_tests with multi-byte UTF-8 stems
    let mut story_texts = std::collections::BTreeMap::new();
    story_texts.insert(
        "user_stories/abc—1234.md".to_string(),
        "# Story\n\n## Acceptance criteria\n\n1. Prints \"ok\".\n".to_string(),
    );
    let m = pdd_core::core::discovery::match_tests(
        &[
            "user_stories/abc—1234.md".to_string(),
            "test/runtime/abc—1234.json".to_string(),
        ],
        &story_texts,
        true,
    );
    assert_eq!(m.tests.len(), 1);
}
