# Build a whole product

Describe what you want to build and author the product map, plan and contracts
in your repository. `pdd product` tracks the plan, topological waves, GitHub
issues and PR progress. Each planned slice runs through `/pdd` in your coding
agent or queues for `pdd autopilot`.

Read the map and answer its questions. Approve the map when it describes what
you want.

| Path | Map | Plan |
|---|---|---|
| single part | One cohesive part | Keep the map; run one feature slice. |
| multi-part | Decoupled parts with shared boundaries | Parts, boundaries, contracts and scoped runs. |
| sliced rollout | Broad cross-part rollout | Also vertical slices: slice 1 makes one thin journey work through all parts. |

Choose a path from architecture boundaries rather than fixed Story counts. Keep
each planned run scoped to one cohesive part or contract boundary; runs with
more than 12 Stories receive an advisory warning.

## Files

The [product guide](../skills/pdd/references/product.md) covers the product map and plan tables.

| Path | Contents |
|---|---|
| `product/map.md` | Parts, Stories, journeys, rules to check and open questions |
| `product/plan.md` | Boundaries, planned runs, `After every tap` operations, the prompt inventory and optional `Through:`, `Base:` and `Issue:` settings |
| `prompts/<part>/*.prompt.md` | Plain-English prompts with links to exact contract sections under `## Dependencies`, such as `../../contracts/orders.md#order` |
| `contracts/world.md` | An index of contract files and a `Who writes what` table that links world keys to their records |
| `contracts/<topic>.md` | An authored Mermaid `erDiagram` under `## Entity map` and field and rule tables under `## Records` and `## Messages` |
| `contracts/seed-world.json` | Starting data for runs and tests |
| `product/architecture.md` | Concise, diagram-first Markdown you write with a system overview (parts, stores, and external systems in one Mermaid `flowchart LR` for 3+ parts), journeys, and one-line design rules. PDD preserves this file. |

Keep Stories in `user_stories/`, checks in `test/`, and screen references in
`views/` next to each screen prompt (`prompts/<part>/views/` in multi-part
repos). Keep the part maps for multi-part product mode in `app/maps/`.

`plan PR` means `product/plan.md` is present on the integration base branch.
Planned-run needs wait for the implementation PR to merge by default, or for the
prompt PR (or implementation PR) to merge when `product/plan.md` sets
`Through: prompt-pr` or when `--through prompt-pr` is passed. Explicit starts
show unmet needs as advice without blocking you.

Review the plan PR's parts and contracts. Single-part runs test other parts as
fakes from their contracts and leave `contracts/` unchanged. A final run, for
example `all`, composes every part's maps and prompts in `pdd --product` and uses a
cross-part `verify.paths` recipe with `pdd prove` to check the implementation wiring.

## Check the plan

Run `pdd product status` to parse the map and plan, audit `## Prompts` inventory
drift and unwired `## Boundaries` operations, and report structural problems
such as duplicate IDs or unknown references. It makes no interpreter calls,
though it reads GitHub for issue and PR status.

Review the shared contract tables and seed with the map and boundaries. Walk
through normal, refusal and empty-world examples, and confirm that each
required domain boundary and ownership rule is represented. Once prompts and
Story tests exist, run offline `pdd lint` to check prompt structure, rules and
contract wiring, and `pdd test` to verify behavior.

## Start and track runs

After the plan PR is merged and its integration base branch is available locally,
use the run names in your plan, for example `catalog-1` and `checkout-1`.

```sh
pdd product next
pdd product start catalog-1
pdd product start checkout-1 --no-run
pdd product status
pdd product status --json
```

`pdd product next` groups planned runs into deterministic topological waves
(`Wave 1`, `Wave 2`, ...). Runs in the same wave can run in parallel or in
order. `pdd product start RUN` finds the exact run marker in
an existing trusted issue (including closed issues) before creating one, pins
the integration base commit SHA when available locally, and prints a concise
`/pdd` handoff for your coding agent (or runs with `pdd autopilot tick --issue N`).
`--no-run` prepares or reuses the scoped issue without starting a run. A new
issue names the run's Stories, part folder and contract files, and lists
`product/architecture.md` when that file exists.

The marker search reads bounded pages, including closed issues. A run belongs to
an issue by a repository owner, member or collaborator, or by the authenticated
GitHub user. An outsider's marker does not claim your run. If trusted duplicates
exist, `pdd product` chooses the issue with a matching local run first, then the
oldest issue, and warns. Long issue titles compact to stay within GitHub's
256-character limit while preserving every Story ID and text in the issue body.

Status counts current passing Stories per part and slice, shows stale results,
waves, PRs and what can start next. A stale pass used older files and needs
another check. On another machine, status reads `Prompt tests` lines in the
run's PR and labels those results `from PR #N`; remote lines are reported
progress rather than locally verified passes. Name each Story file with its map
ID first, for example `P01-menu.md`. `LATER` Stories do not count toward planned
progress. No result files are committed, and these commands make no interpreter
calls.

Only the run's own same-repository PRs count. Status takes check results from
the latest eligible PR with named results, so a code PR without them does not
hide a prompt PR's checks. A run's need is satisfied by a merged same-repository
PR carrying `<!-- pdd-product: run=<RUN> stage=code -->`, a normal merged
same-repository PR that closes the run's issue (`Closes #N` without a prompt-only
stage marker), or a merged PR carrying `<!-- pdd-product: run=<RUN> stage=prompt-pr -->`
when targeting `prompt-pr`. Use `--base BRANCH` (or `Base: BRANCH` in
`product/plan.md`) to target a non-default integration branch. For merged work,
current and stale compare with the base branch's files; if that base is
unavailable locally, status warns and leaves those results unverified. Needs
cycles show their closed path in `status` and `next` as advice without hiding
unrelated ready runs.

Run a cross-part journey after the parts it needs are ready. Run its Story
checks, explore the composed product in `pdd --product`, and use `pdd prove`
with an unmocked cross-part `verify.paths` recipe to check the implementation.
Status tracks journeys separately from each part's Stories.
