# Render structured object inputs and outputs as grouped tables

As a prompt reviewer reading a generated card on GitHub, I want typed object inputs and outputs drawn as grouped two-column tables with compact color-coded type pills and concise operation subtitles, so that I can scan required fields, optional fields, and types at a glance.

## Acceptance criteria

1. Running `pdd draw` on a prompt whose `Takes` cell is `{ room_id: string, board_seq?: integer or null, day_consent_requests?: array<open object> or null } (from room_state_record)` writes a static GitHub-safe SVG card with a header bar (`from room_state_record` teal badge and `1 req · 2 opt` count), required field `room_id` (`str`) above an `OPTIONAL (2)` band containing `board_seq?` (`int?`) and `day_consent_requests?` (`object[]?`), and zero `+N more` truncation.
2. A typed object cell with nested object or array-of-object fields (such as `remaining_active_humans: array<{ principal_id: string, joined_order: integer }>` or `summary: { agree: int, disagree: int }`) renders a compact structural pill (`array<object>` or `object`) with indented `↳` sub-rows up to 2 levels deep, while commas, colons, or brackets inside quoted literals or generic types (such as `"a, b: c"` or `Map<string, int>`) stay intact in readable untruncated pills.
3. A prompt with concise operation descriptions (from a table `Summary` column or the first sentence of `### <op>`) displays a subtle 1-line subtitle under the operation name in the center column and omits it cleanly when absent, while typed objects referencing contract links (such as `receipt?: [ProveReceipt](...)`) render as tables and still omit that contract from bottom `CONTRACTS`.
4. Plain prose, single tokens, pure contract pills, empty `{}`, malformed or unbalanced braces, and purely untyped `{ ok, item?, error? }` cells keep rendering as compact `920` px plain text or contract-pill boxes without failing the card; cards with structured tables expand dynamically up to `1120` px.
5. Running `pdd draw --check` verifies byte-for-byte determinism, WCAG text contrast `>= 4.5` in both light and dark themes, zero overlaps or arrow crossings, and full presence of every parsed field name, displayed type pill, and source or union qualifier without requiring literal `{`, `}`, `,`, or `:` punctuation.

## What must not change

- `pdd draw` remains offline with zero AI, network, or browser calls, keeps non-structured cards `920` px wide, and fails closed without writing to disk on any layout or contrast problem.
