# UI screen connectivity lint

Checks that every UI screen prompt in a multi-screen surface can be reached from an entry screen and links onward without dead ends, running offline with zero AI or network calls.

The Prompt Interpreter derives allowed screen transitions strictly from Markdown links inside each active screen prompt. A screen without an incoming link becomes unreachable, and a screen without outgoing links traps a person with no way back.

**In short**
- Starts when offline `pdd lint` checks UI screen prompts for multi-screen reachability and dead ends.
- Limits: applies to surfaces with 2 or more UI screens, skips `.pdd/`, `fixtures/`, and `testdata/`, and makes 0 AI calls and 0 network calls.
- When it warns: emits advisory `warn` findings (`ui-unreachable-screen` or `ui-dead-end-screen`) at each screen's first `.ui.svg` line without modifying any file.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/ui-screen-connectivity](../../.pdd/cards/cli/ui-screen-connectivity.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `check_ui_screen_connectivity` | `{ root: text, files: text[], prompt_paths: text[], entry_paths?: text[] }` | `{ findings: LintFinding[], surfaces: { surface: text, entry_paths: text[], screen_count: int, reachable_count: int }[] }` | — | `fs.read` |

## External ports

- `fs.read` — takes `{ path }` (repo-relative path) and returns `{ content }` (or `{ text }`, or `null` when absent)

## Dependencies

- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## Checking a multi-screen app from start to finish

Maya builds a three-screen phone app under `prompts/phone/` with `inbox.prompt.md`, `start-work.prompt.md`, and `settings.prompt.md`, each showing a `.ui.svg` mockup under `## Appearance`. She adds two-way Markdown links between all three screens so a person can move from Inbox to Start Work or Settings and back again. When offline `pdd lint` runs, the checker groups all three screens into the `prompts/phone` surface, picks `prompts/phone/inbox.prompt.md` as the entry screen, and walks every outgoing screen link. It visits all 3 screens, confirms every screen links onward, and returns zero findings with `screen_count: 3` and `reachable_count: 3`. **Every screen in a multi-screen surface stays reachable from an entry screen and links onward unless explicitly marked terminal.**

### `check_ui_screen_connectivity`

Reads in-scope UI screen prompts, groups them by UI surface, walks screen-to-screen Markdown links from each surface's entry screen, and returns `{ findings, surfaces }`.

**Unreachable screens and unintentional dead ends emit one advisory `warn` finding per screen while single-screen surfaces, non-UI prompts, and marked terminal screens pass cleanly.**

```mermaid
flowchart TD
  A["Group UI screen prompts by surface"] --> B{"Multiple screens in surface?"}
  B -- No --> S["Pass single-screen surface"]
  B -- Yes --> C["Pick entry screen and walk links"]
  C --> D{"Screen reached from entry?"}
  D -- No --> W1["Warn screen is unreachable"]
  D -- Yes --> E{"Links out or marked terminal?"}
  E -- No --> W2["Warn screen is a dead end"]
  E -- Yes --> OK["Screen passes"]
```

To discover UI screens, inspect every `.prompt.md` path in `prompt_paths`. Skip any path under `.pdd/` or fixture subprojects (`fixtures/` or `testdata/`, at root or nested under any directory), and ignore paths that do not end with `.prompt.md`. Call `fs.read` with `{ path }` for each remaining prompt and read `content` (falling back to `text`; skip the path if `fs.read` returns `null` or no text). A prompt is a UI screen if and only if its `## Appearance` section (from the `## Appearance` heading until the next `# ` or `## ` heading or end of file, outside fenced code blocks) contains at least one `.ui.svg` image (`![...](...)`) or Markdown link (`[...](...)`) outside fenced code blocks (` ``` ` or `~~~`). Record `appearance_line` as the 1-based line number of that first `.ui.svg` reference under `## Appearance`. Ignore non-UI prompts completely; they never appear in `surfaces` and never emit findings.

Group discovered UI screens by UI surface directory:

- For `prompts/<part>/.../<name>.prompt.md` (when `<part>` is a subdirectory directly under `prompts/`), the surface is `prompts/<part>`.
- For `prompts/<name>.prompt.md` directly under `prompts/`, the surface is `prompts`.

For a single-screen surface (`screen_count: 1`), include it in `surfaces` with `entry_paths` containing that single screen path, `screen_count: 1`, and `reachable_count: 1`, and emit zero findings.

For each UI screen in a multi-screen surface (`screen_count >= 2`), extract outgoing screen links by scanning the entire prompt outside fenced code blocks (` ``` ` or `~~~`) and inline code spans (`` `...` ``) for non-image Markdown links `[label](target)` — excluding image syntax `![...]`. Strip any optional link title and any `#fragment` from `target`, ignore `http://`, `https://`, and `mailto:` URLs, and resolve the path relative to the prompt's directory (or repository root when starting with `/`), normalizing `./` and `..` segments. Keep only resolved targets that match another discovered UI screen in the same surface, ignoring self-links, non-UI prompts, screens in other surfaces, contracts, and `product/design.md`. Deduplicate outgoing targets per screen.

Resolve each multi-screen surface's `entry_paths` in this order:

1. If `entry_paths` is supplied and includes one or more paths matching discovered UI screens in this surface, use those matched paths, deduplicated and sorted lexicographically.
2. Otherwise pick one default entry screen by checking preferred home stems in exact priority order: `home`, `index`, `main`, `inbox`, `start`, `app`, `landing`, `overview` (matching `<stem>.prompt.md` case-insensitively; break ties lexicographically by path).
3. If no screen matches a preferred stem, pick the screen in that surface with the most distinct outgoing links to other screens in that surface (break ties lexicographically by path).

For example: in a surface containing `prompts/app/welcome.prompt.md` and `prompts/app/home.prompt.md`, `home` wins by default, while passing `entry_paths: ["prompts/app/welcome.prompt.md"]` overrides the entry to `["prompts/app/welcome.prompt.md"]`.

A screen is explicitly marked terminal when its YAML frontmatter sets `terminal: true` or `terminal-screen: true`, or when its body contains `<!-- pdd:terminal-screen -->` outside fenced code blocks.

From the surface's `entry_paths`, run breadth-first search across outgoing screen links within that surface. Record `reachable_count` as the number of distinct visited screens. Emit findings as [LintFinding](../../contracts/lint-and-prove.md#lintfinding) items with `severity: "warn"`, `category: "svg layout"`, `path` set to the screen's repo-relative path, and `line` set to `appearance_line`:

| Rule code | Severity | Category | When it triggers | Actionable message |
|---|---|---|---|---|
| `ui-unreachable-screen` | `warn` | `svg layout` | A screen in a multi-screen surface is not reached from `entry_paths` | Names the surface's entry screen(s) and the exact relative Markdown link to add so a person can reach this screen |
| `ui-dead-end-screen` | `warn` | `svg layout` | A reachable screen in a multi-screen surface has 0 outgoing links to other screens in that surface and is not marked terminal | Suggests adding a relative Markdown link back to the entry, parent, or sibling screen, or adding `<!-- pdd:terminal-screen -->` if intentionally terminal |

Do not also emit `ui-dead-end-screen` on an unreachable screen, even when that unreachable screen has zero outgoing links. For example: if `inbox` and `start-work` link each other while `settings` is left out, `settings` gets only `ui-unreachable-screen` and `reachable_count` is `2`.

Sort `surfaces` lexicographically by `surface`, and sort `findings` lexicographically by `path`, then numerically ascending by `line`, then lexicographically by `code`. The check runs offline with 0 AI calls, 0 network calls, and never modifies any file.
