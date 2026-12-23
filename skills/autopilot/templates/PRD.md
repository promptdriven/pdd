# Product Requirements & Decisions

> Keep this `PRD.md` high-level ("what", never "how") and **<= 4,000 tokens** (warn `> 4,000`, refuse `> 5,000`). Module maps live in `product/plan.md`. Autopilot reads `PRD.md` strictly from `origin/<base>` as the primary authority for product direction and scope — outranking noisy or ambiguous issue prose — and requires human merge to change it.

## Who and why

- **W1.** `<Primary users and the core outcome they need.>`
- **W2.** `<Maintainers or operators and the proof or guarantees they rely on.>`

## Core loops

- **L1.** `<Primary user workflow from start to finish.>`
- **L2.** `<Verification, recovery, or operational loop.>`

## Principles

- **P1.** Extend an existing command, screen, or format before adding a new verb, flag, file format, or config key.
- **P2.** Prompt Space comes before Code Space for every behavior change.
- **P3.** Prove every change end-to-end on the real built surface, never only on mocks.
- **P4.** Delete dead code instead of keeping compatibility shims.

## Non-goals

- **N1.** `<Explicit out-of-scope product surface.>`
- **N2.** Live deploys, releases, IAM, or billing mutations without a person.

## Ownership

| Area | Owner | Routing |
|---|---|---|
| `<Core product surface>` | `this repository` | Keep and build here. |
| `<External or sibling area>` | `<public-safe alias>` | Route cross-repo issues using aliases only on public repos. |
