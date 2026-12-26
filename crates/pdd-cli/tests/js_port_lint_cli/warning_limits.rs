use super::*;

#[test]
fn lint_warning_limit_replays_story_on_the_cli() {
    let s = Sandbox::new();
    s.write(
        "prompts/screen.prompt.md",
        "# Screen\n\n![A](a.ui.svg)\n![B](b.ui.svg)\n",
    );
    s.write(
        "prompts/a.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" />\n",
    );
    s.write(
        "prompts/b.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 0 1\" />\n",
    );
    s.init("main");
    s.commit("two drawing warnings");

    // Story criteria 1 through 4 and 6 all use the same two warnings.
    for (options, status) in [
        (&[][..], 0),
        (&["--fail-on-warning"][..], 1),
        (&["--max-warnings", "2"][..], 0),
        (&["--max-warnings", "1"][..], 1),
        (&["--max-warnings", "2", "--fail-on-warning"][..], 1),
    ] {
        let args = ["lint", "--json"]
            .into_iter()
            .chain(options.iter().copied())
            .collect::<Vec<_>>();
        let out = s.run(&args);
        assert_eq!(out.code, status, "{args:?}: {out:?}");
        let doc = out.json();
        assert_eq!(doc["ok"], status == 0, "{out:?}");
        assert_eq!(doc["exit_code"], status, "{out:?}");
        assert_eq!(doc["problems"], json!([]), "{out:?}");
        assert_eq!(codes_at(&doc, "svg-invalid-viewbox").len(), 2, "{out:?}");
        assert_eq!(strs(&doc["warnings"]).len(), 2, "{out:?}");
    }

    let out = s.run(&["lint", "--max-warnings", "0"]);
    assert_eq!(out.code, 1, "{out:?}");
    assert!(
        out.stdout.contains("Lint FAILED") && out.stdout.contains("2 warnings"),
        "{out:?}"
    );
    for options in [
        &["--max-warnings"][..],
        &["--max-warnings", "-1"][..],
        &["--max-warnings", "1.5"][..],
        &["--max-warnings", "01"][..],
        &["--graph", "--fail-on-warning"][..],
        &["--remote", "--max-warnings", "0"][..],
    ] {
        let args = ["lint"]
            .into_iter()
            .chain(options.iter().copied())
            .collect::<Vec<_>>();
        let out = s.run(&args);
        assert_eq!(out.code, 2, "{args:?}: {out:?}");
    }

    // Story criterion 5 allows a clean run even in strict mode.
    for path in ["prompts/a.ui.svg", "prompts/b.ui.svg"] {
        s.write(
            path,
            "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 10 10\" />\n",
        );
    }
    let out = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(out.code, 0, "{out:?}");
    assert_eq!(out.json()["warnings"], json!([]), "{out:?}");

    // An allowed warning count never suppresses an actual lint error.
    s.write("prompts/b.ui.svg", "<svg");
    let out = s.run(&["lint", "--max-warnings", "1000000", "--json"]);
    assert_eq!(out.code, 1, "{out:?}");
    assert!(has_finding(
        &out.json(),
        "svg-invalid-xml",
        "prompts/b.ui.svg"
    ));
}

#[test]
fn lint_ai_warning_limit_gates_agy_provider() {
    let s = ai_repo();
    s.write("prompts/ok.prompt.md", "# Ok\n\n![A](a.ui.svg)\n");
    s.write(
        "prompts/a.ui.svg",
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 0 1\" />\n",
    );
    let calls = s.scratch.join("agy-invoked");
    s.fake_tool(
        "agy",
        &format!(
            r#"#!/bin/sh
printf '%s\n' "$@" > '{}'
grep -q '"event":"user"' || exit 2
echo '{{"event":"init"}}'
printf '%s\n' '{{"event":"result","result":{{"status":"SUCCESS","response":"{{\"findings\":[]}}"}}}}'
"#,
            calls.display()
        ),
    );

    let args = ["lint", "--ai", "--provider", "agy", "--json"];
    let strict = [args.as_slice(), &["--fail-on-warning"]].concat();
    let out = s.run(&strict);
    assert_eq!(out.code, 1, "{out:?}");
    assert_eq!(out.json()["schema_version"], "pdd.local-lint.v1");
    assert!(
        !calls.exists(),
        "offline warning limit must stop the AI runner"
    );

    let permissive = [args.as_slice(), &["--max-warnings", "1"]].concat();
    let out = s.run(&permissive);
    assert_eq!(out.code, 0, "{out:?}");
    assert_eq!(out.json()["provider"], "agy");
    assert_eq!(out.json()["provider_mode"], "personal");
    assert_eq!(out.json()["ai_status"], "ok");
    let argv = fs::read_to_string(&calls).unwrap();
    assert!(argv.contains("--sandbox") && argv.contains("--print") && argv.contains("mcp(*)"));
    s.write("prompts/ok.prompt.md", "# Updated\n");
    let alias = s.run(&["lint", "--ai", "--agent", "agy", "--json"]);
    assert_eq!(alias.json()["ai_status"], "ok", "{alias:?}");
}

// test/lint-compact-and-hints.test.mjs

#[test]
fn native_ownership_own_prose_and_frontmatter_replays_story_on_cli() {
    let s = Sandbox::new();
    s.write("src/provider.py", "# provider\n");
    s.write("src/R&D/README.md", "# R&D\n");
    s.write(
        "app/@modal/page.tsx",
        "export default function Modal() {}\n",
    );
    s.write(
        "app/@modal/other.tsx",
        "export default function Other() {}\n",
    );
    s.write("server/app.rs", "fn main() {}\n");
    s.write("src/routes/+layout.svelte", "<slot />\n");
    s.write("src/routes/about/+page.svelte", "<p>about</p>\n");
    s.write(
        "app/dashboard/@team/page.tsx",
        "export default function Team() {}\n",
    );
    s.write("assets/logo.png", "png\n");
    s.write("assets/icons/logo@2x.png", "png2x\n");
    s.write("src/@types/global.d.ts", "export {};\n");
    s.write("Manifest.custom", "x=1\n");
    s.write("Makefile", "all:\n");
    s.write(".eslintrc.json", "{}\n");
    s.write("Équipe.custom", "x=1\n");
    s.write("Straße.custom", "x=1\n");
    s.write("R&D.custom", "x=1\n");
    s.write(
        "prompts/provider.prompt.md",
        "---\nkind: native-only\nreason: Calls a configured HTTPS provider.\n---\n# Provider adapter\n\nOwn the adapter (`src/provider.py`, `src/provider.py#Adapter::call()`, `Makefile`, `.eslintrc.json`) calling `api.openai.com`, `api.anthropic.com`, `generativelanguage.googleapis.com`, and `https://docs.rs`, `https://docs.rs/../../src/Provider.py`, `file:/tmp/../../src/Provider.py`, `mailto:ops@example.com`, `date;tools/../run.sh`, `date;tools/../src/Provider.py`, `127.0.0.1:8080/../src/Provider.py`, `echo x/../src/Provider.py`, `!src/provider.py`, `!src/../src/Provider.py`, `@scope/provider`, `@scope/../src/Provider.py`, `image/svg+xml`, `src/a.rs,src/b.rs`, `app/@modal/foo?bar=1`, `src/R&D/*.rs`, `Server#start()` with CLI `0.164.0`, configured via `/etc/service/Caddyfile.mcp`, `../outside.rs`, `.app`, `.prompt.md`, `.ui.svg`, `.d.ts`, `pkg.AdapterRequest`, `pkg.provider_bridge`, `threading.Lock`, `pkg.JSON`, and `socket.socket`.\n",
    );
    s.init("main");
    s.commit("clean native adapter");

    // Criterion 1 (provider-details): clean adapter passes strict lint in Git and --no-git modes.
    for args in [
        &["lint", "--fail-on-warning", "--json"][..],
        &["lint", "--no-git", "--fail-on-warning", "--json"][..],
    ] {
        let out = s.run(args);
        assert_eq!(out.code, 0, "{args:?}: {out:?}");
        let doc = out.json();
        assert_eq!(doc["ok"], json!(true), "{out:?}");
        assert_eq!(doc["counts"]["prompts"], json!(1), "{out:?}");
        assert_eq!(doc["findings"], json!([]), "{out:?}");
    }

    // Criterion 2 (missing-file): missing src/gone.rs on line 7 warns and fails strict lint.
    s.write(
        "prompts/provider.prompt.md",
        "---\nkind: native-only\nreason: Calls a configured HTTPS provider.\n---\n# Provider adapter\n\nOwn the adapter (`src/provider.py` and `src/gone.rs`) calling `api.openai.com` and `https://docs.rs` with CLI `0.164.0`, configured via `/etc/service/Caddyfile.mcp`, `../outside.rs`, `.app`, `.prompt.md`, `.ui.svg`, `.d.ts`, `pkg.AdapterRequest`, `pkg.provider_bridge`, `threading.Lock`, and `pkg.JSON`.\n",
    );
    let strict = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(strict.code, 1, "{strict:?}");
    let doc = strict.json();
    assert_eq!(doc["ok"], json!(false), "{strict:?}");
    let findings = doc["findings"].as_array().unwrap();
    assert_eq!(findings.len(), 1, "{strict:?}");
    assert_eq!(findings[0]["code"], json!("native-only-stale-path"));
    assert_eq!(findings[0]["severity"], json!("warn"));
    assert_eq!(findings[0]["line"], json!(7));
    assert!(
        findings[0]["message"]
            .as_str()
            .unwrap()
            .contains("src/gone.rs"),
        "{strict:?}"
    );

    // Recognized bare filenames, manifests, assets, and case mismatches are caught via built CLI.
    s.write(
        "prompts/provider.prompt.md",
        "---\nkind: native-only\nreason: Calls a configured HTTPS provider.\n---\n# Provider adapter\n\nOwn: `gone.rs`, `manifest.custom`, `équipe.custom`, `STRASSE.custom`, `STRAẞE.custom`, `r&d.custom`, `makefile`, `.ESLINTRC.JSON`, `./gone.custom`, `./.gitlab-ci.yml`, `src/gone.py#Adapter::call()`, `go.mod`, `queue.service`, `logo.png`, `main.tf`, `schema.proto`, `favicon.ico`, and `Dockerfile.prod`.\nOwn `./r&d.custom` and `docs/../src/Provider.py`.\nOwn `src/R&D/../Provider.py`, `app/@modal/Page.tsx`, and `src/R&D/gone.rs`.\n",
    );
    let bad = s.run(&["lint", "--max-warnings", "0", "--json"]);
    assert_eq!(bad.code, 1, "{bad:?}");
    let bad_findings = bad.json()["findings"].as_array().unwrap().clone();
    assert_eq!(bad_findings.len(), 23, "{bad:?}");
    let messages: Vec<&str> = bad_findings
        .iter()
        .map(|f| f["message"].as_str().unwrap())
        .collect();
    for expected in [
        "gone.rs",
        "Manifest.custom",
        "Équipe.custom",
        "Straße.custom",
        "R&D.custom",
        "Makefile",
        ".eslintrc.json",
        "gone.custom",
        ".gitlab-ci.yml",
        "src/gone.py",
        "go.mod",
        "queue.service",
        "logo.png",
        "main.tf",
        "schema.proto",
        "favicon.ico",
        "Dockerfile.prod",
    ] {
        assert!(
            messages.iter().any(|m| m.contains(expected)),
            "missing expected finding for {expected}: {messages:#?}"
        );
    }
    for variant in ["STRASSE.custom", "STRAẞE.custom"] {
        assert!(
            messages
                .iter()
                .any(|m| m.contains(variant) && m.contains("Straße.custom")),
            "missing {variant} -> Straße.custom case finding: {messages:#?}"
        );
    }
    assert!(
        bad_findings.iter().any(|f| f["line"] == json!(8) && f["message"].as_str().unwrap().contains("R&D.custom")),
        "missing normalized ./r&d.custom -> R&D.custom case finding on line 8: {bad_findings:#?}"
    );
    assert!(
        bad_findings.iter().any(|f| f["line"] == json!(8) && f["message"].as_str().unwrap().contains("src/provider.py")),
        "missing normalized docs/../src/Provider.py -> src/provider.py case finding on line 8: {bad_findings:#?}"
    );
    assert!(
        bad_findings.iter().any(|f| f["line"] == json!(9) && f["message"].as_str().unwrap().contains("src/provider.py")),
        "missing normalized src/R&D/../Provider.py -> src/provider.py case finding on line 9: {bad_findings:#?}"
    );
    assert!(
        bad_findings.iter().any(|f| f["line"] == json!(9) && f["message"].as_str().unwrap().contains("app/@modal/page.tsx")),
        "missing indexed app/@modal/Page.tsx -> app/@modal/page.tsx case finding on line 9: {bad_findings:#?}"
    );
    assert!(
        bad_findings.iter().any(|f| f["line"] == json!(9) && f["message"].as_str().unwrap().contains("src/R&D/gone.rs")),
        "missing deleted-file finding under indexed punctuated dir src/R&D/ on line 9: {bad_findings:#?}"
    );

    // Criterion 4 (indexed-punctuated-dir): committed removals of files and whole subfolders
    // beneath indexed ancestor directories still warn in both Git and --no-git modes while
    // unindexed @scope/provider, image/svg+xml, and Server#start() stay skipped.
    fs::remove_file(s.repo.join("app/@modal/page.tsx")).unwrap();
    fs::remove_dir_all(s.repo.join("src/routes/about")).unwrap();
    fs::remove_dir_all(s.repo.join("app/dashboard")).unwrap();
    fs::remove_dir_all(s.repo.join("assets/icons")).unwrap();
    fs::remove_dir_all(s.repo.join("src/@types")).unwrap();
    s.write(
        "prompts/provider.prompt.md",
        "---\nkind: native-only\nreason: Calls a configured HTTPS provider.\n---\n# Provider adapter\n\nOwn `app/@modal/page.tsx`, `src/routes/about/+page.svelte`, `app/dashboard/@team/page.tsx`, `assets/icons/logo@2x.png`, `src/@types/global.d.ts`, `@scope/provider`, `image/svg+xml`, and `Server#start()`.\n",
    );
    s.commit("delete punctuated indexed subfolders and files");
    for args in [
        &["lint", "--fail-on-warning", "--json"][..],
        &["lint", "--no-git", "--fail-on-warning", "--json"][..],
    ] {
        let deleted = s.run(args);
        assert_eq!(deleted.code, 1, "{args:?}: {deleted:?}");
        let del_findings = deleted.json()["findings"].as_array().unwrap().clone();
        assert_eq!(del_findings.len(), 5, "{args:?}: {deleted:?}");
        let del_msgs: Vec<&str> = del_findings
            .iter()
            .map(|f| f["message"].as_str().unwrap())
            .collect();
        for expected in [
            "app/@modal/page.tsx",
            "src/routes/about/+page.svelte",
            "app/dashboard/@team/page.tsx",
            "assets/icons/logo@2x.png",
            "src/@types/global.d.ts",
        ] {
            assert!(
                del_msgs.iter().any(|m| m.contains(expected)),
                "{args:?}: missing deletion finding for {expected}: {del_msgs:#?}"
            );
        }
    }

    // Criterion 3 (explicit-ownership): frontmatter owns: stays strict for escaping/absolute paths.
    s.write(
        "prompts/provider.prompt.md",
        "---\nkind: native-only\nreason: Calls a configured HTTPS provider.\nowns: ../outside.rs\n---\n# Provider adapter\n",
    );
    let plain = s.run(&["lint", "--json"]);
    assert_eq!(plain.code, 0, "{plain:?}");
    let p_doc = plain.json();
    let p_findings = p_doc["findings"].as_array().unwrap();
    assert_eq!(p_findings.len(), 1, "{plain:?}");
    assert_eq!(p_findings[0]["code"], json!("native-only-stale-path"));
    assert_eq!(p_findings[0]["line"], json!(4));
    assert!(
        p_findings[0]["message"]
            .as_str()
            .unwrap()
            .contains("../outside.rs"),
        "{plain:?}"
    );

    // Production pdd.json ignore_paths policy suppresses ignored paths on Own lines.
    s.write(
        "pdd.json",
        "{\"lint\":{\"ignore_paths\":[\"generated/**\"]}}\n",
    );
    s.write(
        "prompts/provider.prompt.md",
        "---\nkind: native-only\nreason: Calls a configured HTTPS provider.\n---\n# Provider adapter\n\nOwn `src/provider.py` and `generated/output.rs`.\n",
    );
    let ignored = s.run(&["lint", "--fail-on-warning", "--json"]);
    assert_eq!(ignored.code, 0, "{ignored:?}");
    assert_eq!(ignored.json()["findings"], json!([]), "{ignored:?}");
}
