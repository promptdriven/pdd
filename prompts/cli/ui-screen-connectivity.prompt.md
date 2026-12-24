# UI screen connectivity lint

Checks that every UI screen prompt in a multi-screen surface can be reached from an entry screen and links onward without dead ends, running offline with zero AI or network calls.

The Prompt Interpreter derives allowed screen transitions strictly from Markdown links inside each active screen prompt. A person can get stuck on a screen with no links or in a group of screens that only link to each other.

**In short**
- Starts when offline `pdd lint` or preflight checks UI screen prompts for multi-screen reachability, dead ends, and lightweight navigation edge classification.
- Limits: connectivity applies to surfaces with 2 or more UI screens; UI screen links add `0` bytes to the 64 KiB contract cap; skips `.pdd/`, `fixtures/`, and `testdata/` with 0 AI calls and 0 network calls.
- When it warns: emits advisory `warn` findings (`ui-unreachable-screen`, `ui-dead-end-screen`, or `ui-one-way-screen`) at each screen's first `.ui.svg` line (or line `1` for `kind: screen` without `.ui.svg`) without modifying any file.

![Inputs, outputs and dependencies of cli/ui-screen-connectivity](../../.pdd/cards/cli/ui-screen-connectivity.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `check_ui_screen_connectivity` | `{ root: text, files: text[], prompt_paths: text[], entry_paths?: text[], surface_roots?: text[] }` | `{ findings: LintFinding[], surfaces: { surface: text, entry_paths: text[], screen_count: int, reachable_count: int }[] }` | — | `screen_files.read` |
| `classify_ui_navigation_edges` | `{ caller_path: text, caller_is_ui_screen: bool, targets: { path: text, is_ui_screen: bool, bytes: int, external_ports?: text[] }[] }` | `{ navigation_edges: text[], contract_dependencies: text[], cycle_edges: text[], accounted_bytes: int, imported_ports: text[] }` | — | — |

## External ports

- `screen_files.read` — takes `{ path }` (repo-relative path) and returns `{ content }` (or `{ text }`, or `null` when absent)

## Dependencies

- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)

</details>

## Checking a multi-screen app from start to finish

Maya builds a three-screen phone app under `prompts/phone/` with `inbox.prompt.md`, `start-work.prompt.md`, and `settings.prompt.md`, each showing a `.ui.svg` mockup under `## Appearance`. She adds two-way Markdown links between all three screens so a person can move from Inbox to Start Work or Settings and back again. When offline `pdd lint` runs, the checker groups all three screens into the `prompts/phone` surface, picks `prompts/phone/inbox.prompt.md` as the entry screen, and walks every outgoing screen link. It visits all 3 screens, confirms every screen can return to the entry, and returns zero findings with `screen_count: 3` and `reachable_count: 3`. **Every screen in a multi-screen surface stays reachable from an entry screen and provides a way back unless explicitly marked terminal.**

### `check_ui_screen_connectivity`

Reads in-scope UI screen prompts, groups them by UI surface, walks screen-to-screen Markdown links from each surface's entry screen, and returns `{ findings, surfaces }`.

**Each unreachable screen, dead end, or screen with no route back to an entry emits one advisory `warn` finding.**

```mermaid
flowchart TD
  A["Group UI screen prompts by surface"] --> B{"Multiple screens in surface?"}
  B -- No --> S["Pass single-screen surface"]
  B -- Yes --> C["Pick entry screen and walk links"]
  C --> D{"Screen reached from entry?"}
  D -- No --> W1["Warn screen is unreachable"]
  D -- Yes --> E{"Links out or marked terminal?"}
  E -- No --> W2["Warn screen is a dead end"]
  E -- Yes --> R{"Can return or marked terminal?"}
  R -- No --> W3["Warn about missing return route"]
  R -- Yes --> OK["Screen passes"]
```

To discover UI screens, inspect every `.prompt.md` path in `prompt_paths`. Consider only paths also in `files`. Skip any path under `.pdd/` or fixture subprojects (`fixtures/` or `testdata/`, at root or nested under any directory), and ignore paths that do not end with `.prompt.md`. Call `screen_files.read` with `{ path }` for each remaining prompt and read `content` (falling back to `text`; skip the path if `screen_files.read` returns `null` or no text). A prompt is a UI screen if and only if either (1) its `## Appearance` section (from the `## Appearance` heading until the next `# ` or `## ` heading or end of file, outside fenced code blocks) contains at least one `.ui.svg` image (`![...](...)`) or Markdown link (`[...](...)`) outside fenced code blocks (` ``` ` or `~~~`), or (2) its leading YAML frontmatter (`---` ... `---` at the top of the file) declares `kind: screen`. Record `appearance_line` as the 1-based line number of that first `.ui.svg` reference under `## Appearance`, or `1` when a `kind: screen` prompt has no `.ui.svg` reference under `## Appearance`. Ignore `kind: native-only` and other non-UI prompts completely; they never appear in `surfaces` and never emit findings.

Normalize any supplied `entry_paths` by trimming whitespace and stripping one leading `./`, and normalize any supplied `surface_roots` by trimming whitespace, stripping one leading `./`, and stripping trailing `/` characters (ignoring empty strings).

Group discovered UI screens into surfaces in two steps:

1. **Explicit surface roots:** If `surface_roots` is supplied and one or more roots are directory ancestors of a screen path (`<root>/...`), assign that screen to the longest matching root in `surface_roots`. Explicit surface root buckets are never auto-split further.
2. **Default and nested directory grouping:** For every remaining screen, assign an initial coarse bucket:
   - For `prompts/<part>/.../<name>.prompt.md` (when `<part>` is a subdirectory directly under `prompts/`), the initial bucket is `prompts/<part>`.
   - For `prompts/<name>.prompt.md` directly under `prompts/`, the surface is `prompts`.
   - For other prompt paths, use their containing directory as the surface.

   Then recursively refine each coarse bucket under `prompts/<part>` (those not assigned by `surface_roots`):
   - If any screen in the bucket lives directly inside the bucket directory (`<dir>/<name>.prompt.md`), stop and keep `<dir>` as one surface.
   - Otherwise partition the bucket's screens by their immediate child directory (`<dir>/<child>`):
     - If there is only one child directory, recurse on `<dir>/<child>`. If that recursive refinement produces `2` or more surfaces, use those nested surfaces; otherwise keep the outer bucket name `<dir>`.
     - If there are `2` or more child directories, split `<dir>` into its child directories if and only if: (a) zero resolved screen navigation links cross between screens in different child directories, and (b) every child directory either contains at least one path in `entry_paths`, contains at least one screen whose filename stem (stripping `.prompt.md`, case-insensitive) matches a preferred home stem (`home`, `index`, `main`, `inbox`, `start`, `app`, `landing`, `overview`), or recursively refines into `2` or more surfaces. When both hold, recursively refine each child directory to produce the final nested surfaces; otherwise keep `<dir>` as one surface.

For example: `prompts/v2/workspace/home.prompt.md` and `prompts/v2/visitor/home.prompt.md` have no screens directly under `prompts/v2/`, no links crossing between `workspace/` and `visitor/`, and a preferred home stem in each child directory, so they split into `prompts/v2/visitor` and `prompts/v2/workspace`. By contrast, `prompts/app/tabs/home.prompt.md` and `prompts/app/modals/confirm.prompt.md` do not split because `modals/` has neither a home stem nor an explicit entry, so the unlinked modal stays in `prompts/app` and still warns `ui-unreachable-screen`. Similarly, if `prompts/flow/tabs/home.prompt.md` links one-way to `prompts/flow/settings/index.prompt.md`, the cross-directory link keeps both in `prompts/flow` so `settings/index.prompt.md` still warns `ui-dead-end-screen`.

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
| `ui-one-way-screen` | `warn` | `svg layout` | A reachable nonterminal screen has outgoing sibling links but no route back to any entry | Suggests adding a relative Markdown link back to an entry or to a screen that can return to an entry |

Emit at most one finding per screen. Marking a screen terminal exempts it from dead-end and return-route checks. Multiple links may form a valid return route. For example: if `inbox` and `start-work` link each other while `settings` is left out, `settings` gets only `ui-unreachable-screen` and `reachable_count` is `2`.

Sort `surfaces` lexicographically by `surface`, and sort `findings` lexicographically by `path`, then numerically ascending by `line`, then lexicographically by `code`. The check runs offline with 0 AI calls, 0 network calls, and never modifies any file.

### `classify_ui_navigation_edges`

Classifies a prompt's outgoing target links into lightweight UI navigation edges versus inlined contract and code dependencies, returning `{ navigation_edges, contract_dependencies, cycle_edges, accounted_bytes, imported_ports }`.

**Links to UI screen prompts act as lightweight navigation edges that contribute zero contract bytes, import zero sibling external ports, and never form UI-to-UI dependency cycles.**

Ignore self-links where `target.path` equals `caller_path`, and deduplicate `targets` by `path` (first occurrence wins). Sort every output string list (`navigation_edges`, `contract_dependencies`, `cycle_edges`, and `imported_ports`) lexicographically.

Classify each remaining target by `target.is_ui_screen`:

- When `target.is_ui_screen` is `true`, add `target.path` to `navigation_edges`. It adds `0` to `accounted_bytes` (never counted in the `65,536`-byte / 64 KiB contract cap and not transitively expanded into the caller's contract budget) and its `external_ports` are excluded from `imported_ports` (preventing cross-screen port leakage and `unknown-target` errors in single-screen tests). Exclude `target.path` from `cycle_edges` when `caller_is_ui_screen` is `true` so two-way UI screen links never trigger `prompt-dependency-cycle`; include `target.path` in `cycle_edges` when `caller_is_ui_screen` is `false` so cycles involving non-UI prompts remain flagged.
- When `target.is_ui_screen` is `false`, add `target.path` to `contract_dependencies`, add `target.bytes` to `accounted_bytes`, add `target.path` to `cycle_edges` if `target.path` ends with `.prompt.md`, and union any `external_ports` (when present) into `imported_ports` (deduplicated).

Links in `navigation_edges` stay in the multi-screen upload closure so the Prompt Interpreter can navigate across linked screens live. For example: when `prompts/phone/inbox.prompt.md` links 6 sibling UI screens totaling `72,000` bytes with sibling external ports plus a `2,400`-byte `product/design.md` contract, `accounted_bytes` is `2400`, `cycle_edges` is `[]`, `imported_ports` is `[]`, all 6 screens appear in `navigation_edges`, and `contract_dependencies` is `["product/design.md"]`.
