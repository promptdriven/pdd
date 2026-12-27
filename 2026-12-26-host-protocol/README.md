# One host, any language: changes for #4314

Five patches for [#4314](https://github.com/promptdriven/pdd/pull/4314) at `8cf49610ab`. Each has a test that fails without it. With all five, the sample shop gives the right answers in JavaScript, Python and Rust. A script stands in for the hosted prompts, so nothing here ran against the live service.

| Patch | Today | With it |
| --- | --- | --- |
| 1. A program that waits for a prompt takes another call | Code that calls a prompt that calls the same program stops with `door-transport-busy`. With one program per module, a coupon counts twice and the total is 8. | 11 |
| 2. The build gets the setup too | Rust swaps modules when it builds, but the build sees no setup. When only the swaps change, the old build is used again. A door written before the setup frame stops with `door-invalid-frame`. | Rust builds from the same setup as the others. Older doors still work. |
| 3. An expected error keeps earlier writes | A cart takes two of three teas, then finds no milk. On its own the code leaves one tea, but the host puts them back. The case ends there, with no record. | One tea is left. The case goes on and has a record. |
| 4. A copied database keeps the fixed time and its latest rows | A `default current_timestamp` column gets the real time. Rows still in the `-wal` file are missing. | Both are right |
| 5. SQL rows are lists | `select a.id, b.id` gives one value. | Both values, the column names and the new row's ID |

[`today.rs`](today.rs) prints the middle column on #4314 without the patches.

## Apply them

```sh
# From the branch of #4314
git fetch origin attachments
git archive FETCH_HEAD 2026-12-26-host-protocol | tar x -C /tmp
git am --3way /tmp/2026-12-26-host-protocol/patches-4314/*.patch
```

## The setup

`modules` lists every module of the case, so one program can run them all. It can replace `file`, `export`, `params` and `substitutions`. In Python:

```json
{ "modules": {
  "prompts/basket.prompt.md": { "file": "shop/basket.py", "operations": { "fill": ["lines"] } },
  "prompts/stockroom.prompt.md": {
    "file": "shop/stockroom.py", "operations": { "take": ["sku", "qty"] },
    "swap": { "kind": "prompt", "prompt": "prompts/stockroom.prompt.md" },
    "errors": { "OUT_OF_STOCK": "shop/errors.py#OutOfStock" } } } }
```

- `errors` says what the code raises. Basket code that catches `OutOfStock` doesn't catch a plain `OUT_OF_STOCK`: JavaScript and Python stop, and Rust doesn't build. The adapter uses it in both directions.
- The build and the program find the same JSON through `PDD_DOOR_SETUP`. A new setup means a new build, except when only the time or the record changes.
- `imports` still needs the importing file as well. `./db` can mean a different file in each folder.

## For #4315

`patches-4315` has the same five for #4315 at `7aa02b60a3`, and a sixth. Today a Story step that expects `OUT_OF_STOCK` fails on local code with "Story failed: OUT_OF_STOCK". The sixth lets it pass.

`run()` still returns an `Err` for an expected error, so `pdd --call` can't report one as an answer. `turn()` returns the error with its record.

## Run the shop

You need Node 22.15 or later, Python 3.9 or later, and Rust.

```sh
# From a checkout of promptdriven/pdd
git fetch origin attachments && git worktree add --detach ../pdd-attachments FETCH_HEAD
git fetch origin pull/4314/head && git worktree add --detach ../pdd-4314 8cf49610ab
bash ../pdd-attachments/2026-12-26-host-protocol/any-language/run.sh ../pdd-4314 ../any-language-work
```

It adds the five patches and one test file to `../pdd-4314`. The adapters are small and only run code:

- JavaScript blocks while it waits, so it can't answer a second call to an async function.
- Rust handles plain functions and simple types, not methods, generics or lifetimes.
