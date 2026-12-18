use pdd_core::discovery::discover_project_with_files;
use pdd_core::discovery::markdown_refs::{
    markdown_context_paths, markdown_context_raw, parse_prompt_frontmatter,
};
use pdd_core::discovery::preflight::{
    parse_plain_markdown_calls, parse_plain_markdown_operations, plain_markdown_calls_problems,
    PreflightCache,
};
use pdd_core::discovery::read_prompt;
use pdd_core::prompt_meta::extract_relative_markdown_links;
use pdd_core::workspace::WorkspacePolicy;
use std::collections::HashSet;
use std::fs;
use std::path::Path;

fn write(root: &Path, rel: &str, text: &str) {
    let full = root.join(rel);
    fs::create_dir_all(full.parent().unwrap()).unwrap();
    fs::write(full, text).unwrap();
}

#[test]
fn details_close_terminates_dependencies_and_excludes_prompt_svg_cards() {
    let prompt = r#"# Relay pairing

Gives out 6-digit setup codes.

![Inputs, outputs and dependencies of relay/pairing](pairing.prompt.svg)
![Old arch card](pairing.arch.svg)
![Mobile view](views/ready__pairing.ui.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Dependencies

- [Computer](../../contracts/computers.md#computer)

</details>

See also [Notes](../../docs/notes.md) in the human body right after details.
"#;

    let raw = markdown_context_raw(prompt);
    assert!(
        !raw.iter().any(|p| p.contains("pairing.prompt.svg")),
        "*.prompt.svg must be excluded from runtime context: {raw:?}"
    );
    assert!(
        !raw.iter().any(|p| p.contains("pairing.arch.svg")),
        "*.arch.svg must be excluded from runtime context: {raw:?}"
    );
    assert!(
        raw.iter().any(|p| p == "views/ready__pairing.ui.svg"),
        "*.ui.svg must stay included: {raw:?}"
    );
    assert!(
        raw.iter()
            .any(|p| p == "../../contracts/computers.md#computer"),
        "dependency inside <details> must be included: {raw:?}"
    );
    assert!(
        !raw.iter().any(|p| p.contains("notes.md")),
        "link after </details> must not be treated as ## Dependencies: {raw:?}"
    );

    let visible: HashSet<String> = HashSet::from([
        "prompts/relay/pairing.prompt.md".into(),
        "prompts/relay/pairing.prompt.svg".into(),
        "prompts/relay/views/ready__pairing.ui.svg".into(),
        "contracts/computers.md".into(),
        "docs/notes.md".into(),
    ]);
    let resolved = markdown_context_paths(prompt, "prompts/relay/pairing.prompt.md", &visible);
    assert!(resolved.contains(&"contracts/computers.md".to_string()));
    assert!(resolved.contains(&"prompts/relay/views/ready__pairing.ui.svg".to_string()));
    assert!(!resolved.contains(&"prompts/relay/pairing.prompt.svg".to_string()));
    assert!(!resolved.contains(&"docs/notes.md".to_string()));

    let links = extract_relative_markdown_links(prompt, "prompts/relay/pairing.prompt.md");
    let dep_link = links
        .iter()
        .find(|l| l.target() == "contracts/computers.md")
        .expect("contract link");
    assert!(dep_link.in_dependencies());
    let body_link = links
        .iter()
        .find(|l| l.target() == "docs/notes.md")
        .expect("body link");
    assert!(
        !body_link.in_dependencies(),
        "body link after </details> must have in_dependencies=false"
    );
}

#[test]
fn details_spine_parses_calls_column_port_bindings_normalization_and_avoids_controls_routes_collision(
) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let workspace = WorkspacePolicy::unconfigured();

    let relay_pairing = r#"# Relay pairing

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `issue_code` | `{ computer_name }` | `{ ok, code? }` | `invalid_computer_name` | `world_store.get`, `code_gen.next_code`, `world_store.put` |
| `confirm_pairing` | `{ code }` | `{ ok }` | `invalid_code` | `world_store.get`, `world_store.put` |

## External ports

- `world_store.get`
- `world_store.put`
- `code_gen.next_code` — takes `{}`, returns `{ code }`

## Dependencies

None.

</details>

## Setup rules

### `issue_code`

Creates a 6-digit setup code.
"#;

    let phone_pairing = r#"# Phone pairing screen

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Controls

| Control | Tag#id | Takes | Returns | Calls |
|---|---|---|---|---|
| Pairing form | `form#pair-form` | `submit` | `state.computers` | `relay/pairing.confirm_pairing` |
| Inbox | `a#nav-inbox` | `click` | opens `/inbox` | — |

## Port bindings

- `local_cache.get`

## Dependencies

- [Relay pairing](../relay/pairing.prompt.md)

</details>
"#;

    let session_bridge = r#"# Session bridge

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `publish_attention` | `{ raw_text }` | `{ ok }` | `empty_preview` | `local_store.get`, `local_store.put` |

## Port bindings

- `local_store.get`
- `local_store.put`

## Dependencies

None.

</details>
"#;

    let http_server = r#"---
kind: native-only
reason: HTTPS server boundary.
---

# HTTP server

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Routes

| Route | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `POST /api/agent/pair-code` | `{}` | `{}` | `400` | `relay/pairing.issue_code` |

## Dependencies

- [Relay pairing](pairing.prompt.md)

</details>
"#;

    let caller = r#"# Agent caller

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `sync_now` | `{}` | `{ ok }` | — | `session_bridge.publish_attention`, `relay/pairing.issue_code` on the relay |

## Dependencies

- [Session bridge](../agent/session-bridge.prompt.md)
- [Relay pairing](../relay/pairing.prompt.md)

</details>
"#;

    write(root, "prompts/relay/pairing.prompt.md", relay_pairing);
    write(root, "prompts/phone/pairing.prompt.md", phone_pairing);
    write(
        root,
        "prompts/agent/session-bridge.prompt.md",
        session_bridge,
    );
    write(root, "prompts/relay/http-server.prompt.md", http_server);
    write(root, "prompts/agent/caller.prompt.md", caller);

    let visible: HashSet<String> = HashSet::from([
        "prompts/relay/pairing.prompt.md".into(),
        "prompts/phone/pairing.prompt.md".into(),
        "prompts/agent/session-bridge.prompt.md".into(),
        "prompts/relay/http-server.prompt.md".into(),
        "prompts/agent/caller.prompt.md".into(),
    ]);

    // 1. UI ## Controls and adapter ## Routes do NOT pollute operations.
    let phone_pr = read_prompt(
        root,
        &visible,
        "prompts/phone/pairing.prompt.md",
        &workspace,
    )
    .unwrap();
    assert!(
        parse_plain_markdown_operations(&phone_pr).is_empty(),
        "## Controls should not be parsed as operations: {:?}",
        parse_plain_markdown_operations(&phone_pr)
    );
    let http_pr = read_prompt(
        root,
        &visible,
        "prompts/relay/http-server.prompt.md",
        &workspace,
    )
    .unwrap();
    assert!(
        parse_plain_markdown_operations(&http_pr).is_empty(),
        "## Routes should not be parsed as operations: {:?}",
        parse_plain_markdown_operations(&http_pr)
    );

    // 2. Relay pairing ops and external ports with em-dash descriptions pass cleanly.
    let relay_pr = read_prompt(
        root,
        &visible,
        "prompts/relay/pairing.prompt.md",
        &workspace,
    )
    .unwrap();
    let relay_ops = parse_plain_markdown_operations(&relay_pr);
    assert!(relay_ops.contains("issue_code") && relay_ops.contains("confirm_pairing"));
    let mut cache = PreflightCache::default();
    let relay_problems =
        plain_markdown_calls_problems(root, &visible, &relay_pr, &mut cache, &workspace, None);
    assert!(
        relay_problems.is_empty(),
        "external ports with descriptions should pass: {relay_problems:?}"
    );

    // 3. Port bindings on session-bridge resolve cleanly.
    let bridge_pr = read_prompt(
        root,
        &visible,
        "prompts/agent/session-bridge.prompt.md",
        &workspace,
    )
    .unwrap();
    let bridge_problems =
        plain_markdown_calls_problems(root, &visible, &bridge_pr, &mut cache, &workspace, None);
    assert!(
        bridge_problems.is_empty(),
        "## Port bindings should satisfy Calls column: {bridge_problems:?}"
    );

    // 4. Caller resolves `-`/`_` (`session_bridge` -> `session-bridge.prompt.md`) and
    //    `part/name.op` (`relay/pairing.issue_code` -> `prompts/relay/pairing.prompt.md`)
    //    even with prose suffix `on the relay` and sibling `prompts/phone/pairing.prompt.md`.
    let parsed_calls = parse_plain_markdown_calls(caller);
    let fulls: Vec<&str> = parsed_calls.iter().map(|c| c.full.as_str()).collect();
    assert_eq!(
        fulls,
        vec![
            "session_bridge.publish_attention",
            "relay/pairing.issue_code"
        ]
    );
    let caller_pr =
        read_prompt(root, &visible, "prompts/agent/caller.prompt.md", &workspace).unwrap();
    let caller_problems =
        plain_markdown_calls_problems(root, &visible, &caller_pr, &mut cache, &workspace, None);
    assert!(
        caller_problems.is_empty(),
        "normalized & part/name.op calls should resolve cleanly: {caller_problems:?}"
    );

    // 5. Unknown operation in <details> Calls column IS caught.
    let bad_caller = caller.replace("relay/pairing.issue_code", "relay/pairing.does_not_exist");
    write(root, "prompts/agent/bad-caller.prompt.md", &bad_caller);
    let mut visible_bad = visible.clone();
    visible_bad.insert("prompts/agent/bad-caller.prompt.md".into());
    let bad_pr = read_prompt(
        root,
        &visible_bad,
        "prompts/agent/bad-caller.prompt.md",
        &workspace,
    )
    .unwrap();
    let bad_problems = plain_markdown_calls_problems(
        root,
        &visible_bad,
        &bad_pr,
        &mut PreflightCache::default(),
        &workspace,
        None,
    );
    assert!(
        bad_problems
            .iter()
            .any(|p| p.code() == "unknown-target-operation"),
        "expected unknown-target-operation, got: {bad_problems:?}"
    );
}

#[test]
fn contract_cap_does_not_charge_linked_details_screen_prompts_as_inline_policy() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();

    // A large linked human-first <details> screen prompt (>64 KiB) has no `## Operations`,
    // only `<details>` + `## Controls`. It is an executable prompt, NOT inline policy,
    // so linking it from another screen prompt must NOT exceed the caller's 64 KiB contract cap.
    let big_screen = format!(
        "# Detail screen\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Save | `button#save` | `click` | `state.saved` | — |\n\n## Dependencies\n\nNone.\n\n</details>\n\n## Details\n\n{}\n",
        "Plain readable UI description sentence. ".repeat(2000)
    );
    let inbox_screen = "# Inbox screen\n\n<details>\n<summary>Inputs, outputs &amp; dependencies</summary>\n\n## Controls\n\n| Control | Tag#id | Takes | Returns | Calls |\n|---|---|---|---|---|\n| Open | `button#open` | `click` | opens detail | — |\n\n## Dependencies\n\n- [Detail screen](detail.prompt.md)\n\n</details>\n";

    write(root, "prompts/phone/detail.prompt.md", &big_screen);
    write(root, "prompts/phone/inbox.prompt.md", inbox_screen);
    write(
        root,
        "user_stories/inbox.md",
        "# Inbox\n\n## Acceptance criteria\n\n1. Inbox opens.\n",
    );
    write(
        root,
        "tests/inbox.json",
        r#"{"entry_path":"prompts/phone/inbox.prompt.md","steps":[{"id":"s1","op":"render","input":{},"checks":{"1":[["result","/ok","=",true]]}}]}"#,
    );

    let files = vec![
        "prompts/phone/detail.prompt.md".to_string(),
        "prompts/phone/inbox.prompt.md".to_string(),
        "user_stories/inbox.md".to_string(),
        "tests/inbox.json".to_string(),
    ];
    let project = discover_project_with_files(root, Some(&files), true).unwrap();
    let test = project.tests().first().expect("discovered test");
    let outcome = project.inspect_test_streaming(test);
    assert!(
        !outcome
            .refusals()
            .iter()
            .any(|r| r.code() == "referenced-contract-cap-exceeded"),
        "executable <details> prompt must not be charged as inline policy: {:?}",
        outcome.refusals()
    );
}

#[test]
fn prompt_svg_frontmatter_and_table_or_bold_port_declarations_pass_discovery_and_preflight() {
    let fm_false = parse_prompt_frontmatter("---\nprompt_svg: false\n---\n\n# Helper\n");
    assert!(fm_false.has_frontmatter);
    assert_eq!(fm_false.kind, None);
    assert_eq!(fm_false.reason, None);
    assert_eq!(fm_false.prompt_svg, Some(false));
    assert_eq!(fm_false.error, None);

    let fm_true = parse_prompt_frontmatter("---\nprompt_svg: true\n---\n\n# Helper\n");
    assert_eq!(fm_true.prompt_svg, Some(true));
    assert_eq!(fm_true.error, None);

    let fm_native = parse_prompt_frontmatter(
        "---\nkind: native-only\nreason: Binds OS sockets.\nprompt_svg: false\n---\n\n# Net\n",
    );
    assert_eq!(fm_native.kind.as_deref(), Some("native-only"));
    assert_eq!(fm_native.reason.as_deref(), Some("Binds OS sockets."));
    assert_eq!(fm_native.prompt_svg, Some(false));
    assert_eq!(fm_native.error, None);

    let fm_bad_val = parse_prompt_frontmatter("---\nprompt_svg: maybe\n---\n\n# Bad\n");
    assert_eq!(fm_bad_val.error, Some("frontmatter-invalid"));

    let fm_stray_reason =
        parse_prompt_frontmatter("---\nprompt_svg: false\nreason: stray\n---\n\n# Bad\n");
    assert_eq!(fm_stray_reason.error, Some("frontmatter-invalid"));

    let fm_dup =
        parse_prompt_frontmatter("---\nprompt_svg: false\nprompt_svg: true\n---\n\n# Bad\n");
    assert_eq!(fm_dup.error, Some("frontmatter-invalid"));

    let fm_owns_block = parse_prompt_frontmatter(
        "---\nkind: native-only\nreason: Renders docs site.\nowns:\n  - docs/source.md\n  - \"src/site builder.rs\" # comment\n---\n\n# Site\n",
    );
    assert_eq!(fm_owns_block.error, None);
    assert_eq!(fm_owns_block.owns.len(), 2);
    assert_eq!(fm_owns_block.owns[0].path, "docs/source.md");
    assert_eq!(fm_owns_block.owns[0].line, 5);
    assert_eq!(fm_owns_block.owns[1].path, "src/site builder.rs");
    assert_eq!(fm_owns_block.owns[1].line, 6);

    let fm_owns_flow = parse_prompt_frontmatter(
        "---\nkind: native-only\nreason: Renders docs site.\nowns: [docs/source.md, 'scripts/build.sh']\n---\n",
    );
    assert_eq!(fm_owns_flow.error, None);
    assert_eq!(fm_owns_flow.owns.len(), 2);
    assert_eq!(fm_owns_flow.owns[0].path, "docs/source.md");
    assert_eq!(fm_owns_flow.owns[0].line, 4);
    assert_eq!(fm_owns_flow.owns[1].path, "scripts/build.sh");
    assert_eq!(fm_owns_flow.owns[1].line, 4);

    let fm_owns_scalar = parse_prompt_frontmatter(
        "---\nkind: native-only\nreason: Renders docs site.\nowns: docs/source.md\n---\n",
    );
    assert_eq!(fm_owns_scalar.error, None);
    assert_eq!(fm_owns_scalar.owns.len(), 1);
    assert_eq!(fm_owns_scalar.owns[0].path, "docs/source.md");

    let fm_owns_empty_flow = parse_prompt_frontmatter(
        "---\nkind: native-only\nreason: Renders docs site.\nowns: []\n---\n",
    );
    assert_eq!(fm_owns_empty_flow.error, None);
    assert!(fm_owns_empty_flow.owns.is_empty());

    let fm_owns_non_native =
        parse_prompt_frontmatter("---\nprompt_svg: false\nowns:\n  - docs/source.md\n---\n");
    assert_eq!(fm_owns_non_native.error, Some("frontmatter-invalid"));

    let fm_owns_empty_block =
        parse_prompt_frontmatter("---\nkind: native-only\nreason: Empty owns.\nowns:\n---\n");
    assert_eq!(fm_owns_empty_block.error, Some("frontmatter-invalid"));

    let fm_owns_dup = parse_prompt_frontmatter(
        "---\nkind: native-only\nreason: Dup owns.\nowns: [a.rs]\nowns: [b.rs]\n---\n",
    );
    assert_eq!(fm_owns_dup.error, Some("frontmatter-invalid"));

    let fm_owns_blank_item =
        parse_prompt_frontmatter("---\nkind: native-only\nreason: Blank item.\nowns:\n  - \n---\n");
    assert_eq!(fm_owns_blank_item.error, Some("frontmatter-invalid"));

    // End-to-end: a normal <details> prompt with `prompt_svg: false` plus Markdown table and
    // `- **port.op**` bold port declarations must be read as an executable prompt (not native-only)
    // and satisfy Calls validation cleanly while still catching undeclared calls.
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let workspace = WorkspacePolicy::unconfigured();

    let helper_prompt = r#"---
prompt_svg: false
---

# Billing helper

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `charge_order` | `{ order_id }` | `{ ok }` | `declined` | `world_store.get`, `gateway.charge`, `audit.emit` |

## Port bindings

| Port | Takes | Returns |
|---|---|---|
| `world_store.get` | `key` | `value` |

## External ports

- **gateway.charge** — charges the card
- **`audit.emit`**: emits an event, ignores duplicates

## Dependencies

None.

</details>
"#;
    write(root, "prompts/billing.prompt.md", helper_prompt);
    let visible: HashSet<String> = HashSet::from(["prompts/billing.prompt.md".into()]);

    let pr = read_prompt(root, &visible, "prompts/billing.prompt.md", &workspace).unwrap();
    assert!(
        !pr.native_only(),
        "prompt_svg: false must not force native_only"
    );
    assert!(
        !pr.is_frontmatter(),
        "prompt_svg: false is not a Runtime interface frontmatter"
    );
    assert!(
        pr.refusal().is_none(),
        "unexpected refusal: {:?}",
        pr.refusal()
    );

    let mut cache = PreflightCache::default();
    let problems = plain_markdown_calls_problems(root, &visible, &pr, &mut cache, &workspace, None);
    assert!(
        problems.is_empty(),
        "table and bold port declarations must satisfy Calls: {problems:?}"
    );

    // Still catches an undeclared call on the same `prompt_svg: false` prompt.
    let bad_prompt = helper_prompt.replace("`audit.emit`", "`audit.emit`, `undeclared.op`");
    write(root, "prompts/billing-bad.prompt.md", &bad_prompt);
    let mut visible_bad = visible;
    visible_bad.insert("prompts/billing-bad.prompt.md".into());
    let bad_pr = read_prompt(
        root,
        &visible_bad,
        "prompts/billing-bad.prompt.md",
        &workspace,
    )
    .unwrap();
    let bad_problems = plain_markdown_calls_problems(
        root,
        &visible_bad,
        &bad_pr,
        &mut PreflightCache::default(),
        &workspace,
        None,
    );
    assert!(
        bad_problems.iter().any(|p| p.code() == "unknown-target"),
        "prompt_svg: false prompt must still catch undeclared Calls: {bad_problems:?}"
    );
}
