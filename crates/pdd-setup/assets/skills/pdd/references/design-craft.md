# UI design craft

Load alongside [ui-and-screens.md](ui-and-screens.md) when designing user-facing screens, `.ui.svg` mockups, and `## Appearance` sections. Match styling weight to the app's complexity.

## 1. Scope by app size

- **Compact single-screen apps & games:** Pick one cohesive palette, `>= 16px` readable type, `font-variant-numeric: tabular-nums` for scores/counters, and a compact inline `<style>` (~10–15 lines, 4–6 CSS tokens or direct hex colors). Do **not** copy dashboard tokens (`--positive`, `--negative`, `--ink-muted`), multi-view `aria-current`, charts, or seed tables unless the app actually needs them.
- **Multi-view & data-heavy products:** Apply the full design system below — `:root` token block (up to ~40 lines), persistent nav bar with `aria-current="true"`, realistic domain seed records, inline `<svg>` charts, and full empty/error/active states.

## 2. Visual hierarchy, tokens & states (scale to scope)

- **Visual direction & hierarchy:** Commit to one cohesive palette, clear contrast, and one primary focal region above secondary controls or cards. Keep CSS sanitizer-safe (inline `<style>`, `background-color`, zero external `@import` or `url(...)`).
- **Multi-view CSS tokens:** Under `## Appearance`, define `:root { ... }` naming `--surface`, `--surface-raised`, `--ink`, `--ink-muted`, `--accent`, `--accent-ink`, `--border`, `--positive`, `--negative`, `--radius`, and `--space-*` and reuse them across cards, controls, badges, and SVGs.
- **Multi-view navigation:** Give distinct views (e.g., Portfolio / Market / Activity) an explicit persistent nav bar or tab strip with `aria-current="true"` on the active view rather than cramming unrelated workflows onto one screen.
- **Realistic seed data & charts (data apps):** Populate default state and `.ui.svg` mockups with believable domain records (no `Lorem ipsum` or `Item 1`). Map inline `<svg>` charts into a fixed human-aspect `viewBox` (e.g. `0 0 600 240`, `preserveAspectRatio="xMidYMid meet"`) with labeled axes and legend.
- **Empty, error & interactive states:** Give empty states a clear heading and next action, show unmistakable error messages beside the control, and distinguish hover/focus/disabled states cleanly (use `aria-current="true"` for active tabs/nav links, not transient action buttons).
