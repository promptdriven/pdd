use super::*;

#[test]
fn native_ownership_own_prose_and_frontmatter_replays_story_on_cli() {
    let s = Sandbox::new();
    s.write("src/provider.py", "# provider\n");
    s.write("Manifest.custom", "x=1\n");
    s.write("Makefile", "all:\n");
    s.write(".eslintrc.json", "{}\n");
    s.write("Équipe.custom", "x=1\n");
    s.write("Straße.custom", "x=1\n");
    s.write(
        "prompts/provider.prompt.md",
        "---\nkind: native-only\nreason: Calls a configured HTTPS provider.\n---\n# Provider adapter\n\nOwn the adapter (`src/provider.py`, `src/provider.py#Adapter::call()`, `Makefile`, `.eslintrc.json`) calling `api.openai.com`, `api.anthropic.com`, `generativelanguage.googleapis.com`, and `https://docs.rs` with CLI `0.164.0`, configured via `/etc/service/Caddyfile.mcp`, `../outside.rs`, `.app`, `.prompt.md`, `.ui.svg`, `.d.ts`, `pkg.AdapterRequest`, `pkg.provider_bridge`, `threading.Lock`, `pkg.JSON`, and `socket.socket`.\n",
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
        "---\nkind: native-only\nreason: Calls a configured HTTPS provider.\n---\n# Provider adapter\n\nOwn: `gone.rs`, `manifest.custom`, `équipe.custom`, `STRASSE.custom`, `STRAẞE.custom`, `makefile`, `.ESLINTRC.JSON`, `./gone.custom`, `./.gitlab-ci.yml`, `src/gone.py#Adapter::call()`, `go.mod`, `queue.service`, `logo.png`, `main.tf`, `schema.proto`, `favicon.ico`, and `Dockerfile.prod`.\n",
    );
    let bad = s.run(&["lint", "--max-warnings", "0", "--json"]);
    assert_eq!(bad.code, 1, "{bad:?}");
    let bad_findings = bad.json()["findings"].as_array().unwrap().clone();
    assert_eq!(bad_findings.len(), 17, "{bad:?}");
    let messages: Vec<&str> = bad_findings
        .iter()
        .map(|f| f["message"].as_str().unwrap())
        .collect();
    for expected in [
        "gone.rs",
        "Manifest.custom",
        "Équipe.custom",
        "Straße.custom",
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
