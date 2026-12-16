//! Regression tests proving `*.prompt.svg` and `*.arch.svg` are strictly excluded from
//! runtime upload discovery (`0` bytes uploaded), while `*.ui.svg` appearance drawings remain uploaded.

use pdd_core::discovery::markdown_refs::{
    appearance_references, is_excluded_prompt_svg_target, markdown_context_paths,
    markdown_context_raw, markdown_context_references_with_skips,
};
use std::collections::HashSet;

#[test]
fn excludes_prompt_svg_and_arch_svg_while_keeping_ui_svg() {
    let prompt = r#"# Inbox screen

Lists notes from agents and lets the developer open items.

## Appearance

Fidelity: **Relational**

![Pocket mobile attention inbox](views/ready__inbox.ui.svg)

![Inputs, outputs and dependencies of phone/inbox](inbox.prompt.svg)
![Legacy architecture diagram](inbox.arch.svg)
![Case variant](UPPER.PROMPT.SVG)
![Fragment variant](inbox.prompt.svg#top)
![Encoded variant](inbox%2Eprompt.svg)
![Ref image][card-ref]

[card-ref]: ./ref-card.prompt.svg

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Dependencies

- [Computers screen](pairing.prompt.md)
- [Generated card](inbox.prompt.svg)
- [Arch card](inbox.arch.svg)
- `bullet-card.prompt.svg`
- `bullet-arch.arch.svg`
- [Computer](../../contracts/computers.md#computer)

</details>
"#;

    let raw = markdown_context_raw(prompt);
    for target in &raw {
        assert!(
            !is_excluded_prompt_svg_target(target),
            "markdown_context_raw leaked excluded SVG target: {target}"
        );
    }
    assert!(
        raw.iter().any(|t| t == "views/ready__inbox.ui.svg"),
        "expected .ui.svg to stay in markdown_context_raw, got {raw:?}"
    );

    let visible: HashSet<String> = [
        "prompts/phone/inbox.prompt.md",
        "prompts/phone/inbox.prompt.svg",
        "prompts/phone/inbox.arch.svg",
        "prompts/phone/UPPER.PROMPT.SVG",
        "prompts/phone/ref-card.prompt.svg",
        "prompts/phone/bullet-card.prompt.svg",
        "prompts/phone/bullet-arch.arch.svg",
        "prompts/phone/pairing.prompt.md",
        "prompts/phone/views/ready__inbox.ui.svg",
        "contracts/computers.md",
    ]
    .into_iter()
    .map(String::from)
    .collect();

    let paths = markdown_context_paths(prompt, "prompts/phone/inbox.prompt.md", &visible);
    assert!(
        paths.contains(&"prompts/phone/views/ready__inbox.ui.svg".to_string()),
        "expected .ui.svg in upload paths: {paths:?}"
    );
    assert!(
        paths.contains(&"prompts/phone/pairing.prompt.md".to_string()),
        "expected dependent prompt in upload paths: {paths:?}"
    );
    assert!(
        paths.contains(&"contracts/computers.md".to_string()),
        "expected contract in upload paths: {paths:?}"
    );
    for p in &paths {
        let lower = p.to_ascii_lowercase();
        assert!(
            !lower.ends_with(".prompt.svg") && !lower.ends_with(".arch.svg"),
            "runtime upload discovery must exclude {p} (all paths: {paths:?})"
        );
    }

    let refs = markdown_context_references_with_skips(
        prompt,
        "prompts/phone/inbox.prompt.md",
        &visible,
        |_| {},
    );
    assert!(
        refs.iter().all(|(p, _)| !is_excluded_prompt_svg_target(p)),
        "markdown_context_references_with_skips leaked excluded SVG: {refs:?}"
    );

    let appearance = appearance_references(prompt);
    assert!(appearance.contains_key("views/ready__inbox.ui.svg"));
    assert!(
        appearance.keys().all(|k| !is_excluded_prompt_svg_target(k)),
        "appearance_references leaked excluded SVG: {appearance:?}"
    );
}
