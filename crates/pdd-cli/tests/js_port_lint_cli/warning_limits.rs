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

#[test]
fn lint_native_only_generated_site_relative_urls_cli() {
    let s = Sandbox::new();
    s.write(".gitignore", "site/dist/\n");
    s.write("docs/source.md", "# Source page\n");
    s.write(
        "prompts/site.prompt.md",
        "---\nkind: native-only\nreason: Writes generated static site pages to disk.\n---\n\n\
# Site builder\n\n\
| Source | Generated file | Browser URL |\n\
|---|---|---|\n\
| `docs/source.md` | `site/dist/docs/page.html` | `./docs/page.html` |\n\n\
- Renders `docs/source.md` to browser URL `./docs/page.html`.\n",
    );
    s.init("main");
    s.commit("track source and native-only site prompt");

    // Generated HTML exists only in ignored build output, never in docs/.
    s.write("site/dist/docs/page.html", "<html></html>\n");

    let clean = s.run(&["lint", "--json", "--fail-on-warning"]);
    assert_eq!(clean.code, 0, "{clean:?}");
    let clean_doc = clean.json();
    assert_eq!(clean_doc["ok"], true, "{clean:?}");
    assert!(
        codes_at(&clean_doc, "native-only-stale-path").is_empty(),
        "{clean:?}"
    );

    // Missing and wrong-case authored paths in docs/ (including ./docs/...) still warn strictly.
    s.write(
        "prompts/site.prompt.md",
        "---\nkind: native-only\nreason: Writes generated static site pages to disk.\n---\n\n\
# Site builder\n\n\
| Source | Generated file | Browser URL |\n\
|---|---|---|\n\
| `docs/source.md` | `site/dist/docs/page.html` | `./docs/page.html` |\n\
| `docs/missing.md` | `site/dist/docs/missing.html` | `./docs/missing.html` |\n\
| `./docs/Source.md` | `site/dist/docs/case.html` | `./docs/case.html` |\n\n\
- Authored file: `docs/page.html`.\n",
    );

    let broken = s.run(&["lint", "--json", "--fail-on-warning"]);
    assert_eq!(broken.code, 1, "{broken:?}");
    let broken_doc = broken.json();
    assert_eq!(
        codes_at(&broken_doc, "native-only-stale-path").len(),
        3,
        "{broken:?}"
    );
    let messages: Vec<&str> = broken_doc["findings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|f| f["code"] == "native-only-stale-path")
        .filter_map(|f| f["message"].as_str())
        .collect();
    assert!(messages.iter().any(|m| m.contains("docs/missing.md")));
    assert!(messages
        .iter()
        .any(|m| m.contains("docs/source.md") && m.contains("letter case")));
    assert!(messages.iter().any(|m| m.contains("docs/page.html")));
}

// test/lint-compact-and-hints.test.mjs
