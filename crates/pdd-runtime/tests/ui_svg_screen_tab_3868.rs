//! #3868: a prompt that links a `.ui.svg` mockup with image syntax under
//! `## Appearance` is a UI prompt (Screen tab), even with no `render` or `html` words.

use pdd_runtime::direct::is_plain_prose_ui_prompt_text;

const PROSE: &str =
    "# Snake\n\nA one-player Snake game.\n\n## Controls\n\n- Start (button, id `start`).\n";
const IMAGE: &str = "![Snake board](views/ready__board.ui.svg)";

fn with_appearance(body: &str) -> String {
    format!("{PROSE}\n## Appearance\n\n{body}\n")
}

#[test]
fn image_link_under_appearance_selects_screen_tab() {
    assert!(!is_plain_prose_ui_prompt_text(PROSE));
    assert!(is_plain_prose_ui_prompt_text(&with_appearance(IMAGE)));
    let h3 = format!(
        "{PROSE}\n### Appearance\n\nFidelity: Relational.\n\n![Board](<views/ready__board.ui.svg> \"ready\")\n"
    );
    assert!(is_plain_prose_ui_prompt_text(&h3));
}

#[test]
fn repo_example_selects_screen_tab() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../examples/ui-screen-snake/snake.prompt.md"
    );
    let text = std::fs::read_to_string(path).expect("example prompt");
    assert!(is_plain_prose_ui_prompt_text(&text));
}

#[test]
fn other_svg_mentions_keep_call_tab() {
    for body in [
        "[Snake board](views/ready__board.ui.svg)",
        "`![Snake board](views/ready__board.ui.svg)`",
        "```markdown\n![Snake board](views/ready__board.ui.svg)\n```",
        "<!-- ![Snake board](views/ready__board.ui.svg) -->",
        "![Snake board](https://example.com/ready__board.ui.svg)",
        "![Snake board](views/ready__board.svg)",
    ] {
        assert!(
            !is_plain_prose_ui_prompt_text(&with_appearance(body)),
            "{body}"
        );
    }
    let before = format!("{PROSE}\n{IMAGE}\n\n## Appearance\n\nDark theme.\n");
    assert!(!is_plain_prose_ui_prompt_text(&before));
    let after = format!("{PROSE}\n## Appearance\n\nDark theme.\n\n## Notes\n\n{IMAGE}\n");
    assert!(!is_plain_prose_ui_prompt_text(&after));
}

#[test]
fn runtime_interface_block_keeps_call_tab() {
    let text = format!(
        "{}\n<details>\n<summary>Runtime interface</summary>\n\n```json\n{{}}\n```\n\n</details>\n",
        with_appearance(IMAGE)
    );
    assert!(!is_plain_prose_ui_prompt_text(&text));
}
