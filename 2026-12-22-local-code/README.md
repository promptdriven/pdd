# Local code in PDD: a TypeScript fix and a `pdd.door.v2` example

## `4256-typescript.patch`

> **This patch has a bug.** It passes a left-out argument as `null`, so a default such as `qty = 1` does not apply. Use [`4256-fix.patch`](../2026-12-23-local-code-fixes/README.md) on top of it. #4256 already includes this patch.

For [#4256](https://github.com/promptdriven/pdd/pull/4256), made against `8a49800f8`. Run this from that branch:

```sh
curl -sL https://raw.githubusercontent.com/promptdriven/pdd/attachments/2026-12-22-local-code/4256-typescript.patch | git apply
```

It changes `runtime-jit/hybrid-host.mjs` in two ways.

- Typed, default and destructured parameters now map to input names. A destructured one is named by position, such as `arg0`.
- Each import loads from the target that the planner already resolved.

It adds two tests, and both fail without the change. The 14 existing tests in `hybrid-host.test.mjs` and `migration-batch.test.mjs` still pass.

Imports without an extension also need #4250 to list the imports of every pinned file. Today `edges` covers the selected modules only.

## `door-v2-example`

The sample shop, unchanged, running behind `pdd.door.v2`. The door pool comes from the published Runtime Client. The hosted side is a stand-in. It needs Node 22.16 or later.

```sh
git clone --depth 1 --branch attachments https://github.com/promptdriven/pdd pdd-attachments
cd pdd-attachments/2026-12-22-local-code/door-v2-example
npm install
node run.mjs
```

It should print totals of 14 and 12.6, then `null`, then `OUT_OF_STOCK`.

| File | What it does |
| --- | --- |
| [`run.mjs`](door-v2-example/run.mjs) | Sets up the routes and runs four calls. |
| [`worker.mjs`](door-v2-example/worker.mjs) | The long-lived process that speaks the protocol. The #4256 executor and its database adapters belong here. |
| [`inner.cjs`](door-v2-example/inner.cjs) | Runs project code. It has no stdout, so nothing the code prints can reach the protocol, and replies need no prefix. |

- Version 2 lets local code call a prompt partway through, using `invoke`. Version 1 refuses that message.
- `src/inventory.js` has no prompt. The route uses the path that `targetPrompt()` reserves for it, `prompts/inventory.prompt.md`.
- The protocol refuses path parts with brackets, such as `[id]`, so those names need escaping.
