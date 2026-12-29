# Auto-fix mechanical lint issues

As a developer authoring PDD prompts locally, I want `pdd lint --fix` to apply safe deterministic mechanical fixes and re-run lint, so that routine card sync, UI design links, and path normalization resolve cleanly without weakening checks.

## Acceptance criteria

1. **sync-missing-prompt-card** Running `pdd lint --fix` when `.pdd/cards/order.prompt.svg` is missing regenerates the card via `pdd draw`, reports `prompt-card-sync` in `fixes_applied`, and exits with code 0.
2. **insert-ui-design-link** When `product/design.md` exists and `prompts/home.prompt.md` links `views/home.ui.svg` without linking `product/design.md` under `## Dependencies`, `pdd lint --fix` inserts `- [product/design.md](../product/design.md)` cleanly and reports `ui-design-link`.
3. **normalize-mechanical-links** When a prompt contains a `./` relative prefix, an unambiguous exact-case link mismatch (`../contracts/Orders.md`), a repo-root path (`contracts/orders.md`), or lacks a trailing newline, `pdd lint --fix` normalizes them cleanly and passes lint.
4. **preserve-semantic-failures** When a prompt contains a nonexistent link target or missing contract anchor (`../contracts/orders.md#missing`), `pdd lint --fix` leaves that defect untouched and still fails with exit code 1.
5. **idempotent-second-run** Running `pdd lint --fix` on an already-clean prompt performs zero writes and returns an empty `fixes_applied` list.
6. **reject-incompatible-modes** Running `pdd lint --fix` with `--no-fix`, `--remote`, `--graph`, or `--ai` (or `--no-fix` with `--remote`, `--graph`, or `--ai`) exits with code 2, prints an error on stderr, and writes nothing; `pdd lint --help` documents both `--fix` and `--no-fix`.
7. **default-safe-subset-excludes-ui-design-link** Running plain local `pdd lint` without `--fix` fixes `prompt-card-sync`, `link-path-normalize`, `link-case-fix`, and `trailing-newline`, while leaving `ui-design-link` (and repo-root `relative-link-fix`) untouched until explicit `--fix` is passed.

## Rules to check

- Mechanical auto-fixes never weaken lint rules or invent semantic content. Forbidden: deleting failing checks, inventing missing contract sections, or mutating files on incompatible flag combinations.
