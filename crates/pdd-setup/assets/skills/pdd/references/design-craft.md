# UI design craft

Load this reference alongside [ui-and-screens.md](ui-and-screens.md) when designing user-facing screens, `.ui.svg` mockups, and `## Appearance` sections.

## 1. Visual direction and hierarchy

- **Pick one intentional visual direction:** commit to a cohesive palette, contrast level, and density suited to the domain (editorial, financial desk, warm consumer, compact operations) instead of unstyled defaults or empty wireframe boxes.
- **Clear hierarchy:** anchor each screen with one focal region (primary KPI summary, hero workspace, or main action) above secondary cards, tables, and drawers. Align grids consistently and leave generous breathing room between sections.
- **Typography:** set body text to at least `16px` (`1rem`) with comfortable line height (`1.45–1.6`), clear display/heading weight contrast, and `font-variant-numeric: tabular-nums` on figures, currencies, prices, and table columns.

## 2. CSS design tokens

- Define one concise CSS token block (`:root { ... }`, up to ~40 lines) under `## Appearance` naming `--surface`, `--surface-raised`, `--ink`, `--ink-muted`, `--accent`, `--accent-ink`, `--border`, `--positive`, `--negative`, `--radius`, and `--space-*` tokens, and reuse them across cards, controls, badges, and SVG strokes.
- Keep every CSS rule sanitizer-safe: inline `<style>` with `background-color`, borders, hover/focus/active states, and zero external `@import` or `url(...)` loads.

## 3. Navigation for multi-view apps

- When a product naturally spans distinct views (such as Portfolio / Market / Activity, or List / Detail / Settings), give it an explicit persistent navigation bar or tab strip with clear active styling (`aria-current="true"`) instead of collapsing unrelated workflows onto one cramped screen.
- Keep view switching stateful in `render` / `handle_event` (or across linked screens in `app-map.json`) and pair secondary flows (create, trade, confirm, inspect) with clean dialogs, drawers, or sub-views.

## 4. Realistic seed data and charts

- **Realistic domain seed data:** populate default state and `.ui.svg` mockups with believable domain records (real-looking names, tickers, prices, dates, quantities, and mixed positive/negative deltas such as `+$245.10` / `−1.46%`) rather than `Lorem ipsum`, `Item 1`, or blank boxes.
- **Inline `<svg>` charts and visualizations:** map domain coordinates into a fixed human-aspect `viewBox` (such as `viewBox="0 0 600 240"` with `preserveAspectRatio="xMidYMid meet"`), draw subtle gridlines and labeled X/Y axes with readable ticks and units, use explicit `stroke-width` / `fill`, and give area/line/bar series a clear legend or callout.

## 5. Styled empty, error, and active states

- Style **empty states** with a clear heading, one-line explanation, and direct next action rather than a blank container.
- Style **error and validation states** with unmistakable contrast, an inline message next to the affected control or banner, and preserved user input.
- Style **active, selected, hover, focus, and disabled states** distinctly (`aria-current="true"`, visible focus rings, contrast changes) so live controls read as interactive at a glance.
