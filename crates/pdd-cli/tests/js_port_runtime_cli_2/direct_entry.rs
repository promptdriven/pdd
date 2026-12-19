use super::*;

#[test]
fn pd_direct_entry_bare_pdd_dot_override_and_root_ui_fallback() {
    let inbox_ui = "# Inbox\n\n## Operations and ports\n\n- `sync render({ state }) -> { state, html }`\n- `sync handle_event({ state, event }) -> { state, html }`\n";
    let settings_ui = "# Settings\n\n## Operations and ports\n\n- `sync render({ state }) -> { state, html }`\n- `sync handle_event({ state, event }) -> { state, html }`\n";
    let bridge_doc = pd_test_doc("prompts/bridge.prompt.md", "bridge", "add").to_string();
    let bridge_story = pd_story("bridge");

    // Part A: repo with root pdd.json `"entry": "./prompts/inbox.prompt.md"`.
    let repo = pd_repo(&[
        ("pdd.json", r#"{"entry": "./prompts/inbox.prompt.md"}"#),
        ("prompts/inbox.prompt.md", inbox_ui),
        ("prompts/settings.prompt.md", settings_ui),
        ("prompts/bridge.prompt.md", PD_MATH),
        ("user_stories/bridge.md", &bridge_story),
        ("tests/bridge.json", &bridge_doc),
    ]);
    let (home, state, gh) = (
        tempdir().unwrap(),
        tempdir().unwrap(),
        pd_gh("alice", "gho_test_token"),
    );
    let srv = pd_try_server(&[]);
    let run_raw = |args: &[&str]| {
        pd_run(
            repo.path(),
            args,
            home.path(),
            state.path(),
            gh.path(),
            &srv.origin,
        )
    };

    // 1. Unknown `run` fails closed identically to any unknown command with exit 2 and zero HTTP requests.
    let unknown_run = run_raw(&["run", "prompts/inbox.prompt.md"]);
    assert_eq!(unknown_run.code, 2, "err={}", unknown_run.err);
    assert_eq!(unknown_run.out, "");
    assert_eq!(
        unknown_run.err,
        "Unknown command \"run\". Run pdd --help to see the commands.\n",
    );
    assert!(!unknown_run.err.contains("was removed"));
    assert!(
        srv.reqs().is_empty(),
        "unknown command must not contact runtime"
    );

    // 2. Explicit `--help` ignores `"entry"` and makes zero HTTP requests.
    let help = run_raw(&["--help"]);
    assert_eq!(help.code, 0, "err={}", help.err);
    assert_eq!(help.err, "");
    assert!(help.out.contains("pdd <PROMPT.md|STORY|.>"));
    assert!(srv.reqs().is_empty(), "--help must not contact runtime");

    // 3. Bare `pdd` dispatches declared `"entry"` (`prompts/inbox.prompt.md`) on the screen tab.
    let bare = run_raw(&[]);
    assert_eq!(bare.code, 0, "out={} err={}", bare.out, bare.err);
    let try_reqs: Vec<Value> = srv
        .reqs()
        .into_iter()
        .filter(|r| r.method == "POST" && r.path == "/v1/try")
        .map(|r| pd_multipart_json(&r.body))
        .collect();
    assert_eq!(
        try_reqs.len(),
        1,
        "bare pdd must start one try: {try_reqs:?}"
    );
    assert_eq!(try_reqs[0]["tab"].as_str(), Some("screen"));
    let first_body = srv
        .reqs()
        .into_iter()
        .find(|r| r.method == "POST" && r.path == "/v1/try")
        .unwrap()
        .body;
    assert!(
        first_body.contains("prompts/inbox.prompt.md"),
        "bare pdd must upload prompts/inbox.prompt.md"
    );

    // 4. `pdd . --page --new` and `pdd --page . --new` also dispatch declared `"entry"`.
    for dot_args in [
        &[".", "--page", "--new", "--no-wait"][..],
        &["--page", ".", "--new", "--no-wait"],
    ] {
        let out = run_raw(dot_args);
        assert_eq!(out.code, 0, "{dot_args:?}: out={} err={}", out.out, out.err);
        let latest_body = srv
            .reqs()
            .into_iter()
            .rfind(|r| r.method == "POST" && r.path == "/v1/try")
            .unwrap()
            .body;
        assert!(
            latest_body.contains("prompts/inbox.prompt.md"),
            "{dot_args:?} must upload prompts/inbox.prompt.md"
        );
    }

    // 5. Explicit target overrides `"entry"`.
    let override_out = run_raw(&["prompts/settings.prompt.md", "--new", "--no-wait"]);
    assert_eq!(
        override_out.code, 0,
        "out={} err={}",
        override_out.out, override_out.err
    );
    let override_body = srv
        .reqs()
        .into_iter()
        .rfind(|r| r.method == "POST" && r.path == "/v1/try")
        .unwrap()
        .body;
    assert!(
        override_body.contains("prompts/settings.prompt.md"),
        "explicit target must override pdd.json entry"
    );

    // Part B: without `pdd.json` `"entry"`, `pdd .` prefers the root UI screen prompt over
    // backend/bridge Stories (alphabetically earlier `bridge.json`).
    let no_entry_repo = pd_repo(&[
        ("prompts/bridge.prompt.md", PD_MATH),
        ("prompts/inbox.prompt.md", inbox_ui),
        ("user_stories/bridge.md", &bridge_story),
        ("tests/bridge.json", &bridge_doc),
    ]);
    let (home2, state2) = (tempdir().unwrap(), tempdir().unwrap());
    let srv2 = pd_try_server(&[]);
    let dot_ui = pd_run(
        no_entry_repo.path(),
        &[".", "--new", "--no-open", "--no-wait"],
        home2.path(),
        state2.path(),
        gh.path(),
        &srv2.origin,
    );
    assert_eq!(dot_ui.code, 0, "out={} err={}", dot_ui.out, dot_ui.err);
    assert_eq!(
        pd_try_tabs(&srv2),
        ["screen"],
        "pdd . without entry must prefer root UI screen prompt over bridge Story"
    );
    let ui_body = srv2
        .reqs()
        .into_iter()
        .find(|r| r.method == "POST" && r.path == "/v1/try")
        .unwrap()
        .body;
    assert!(
        ui_body.contains("prompts/inbox.prompt.md"),
        "pdd . without entry must select prompts/inbox.prompt.md"
    );
}
