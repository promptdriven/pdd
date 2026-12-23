# One host, any language

The same small shop, written in JavaScript, Python and Rust, runs through the Rust host from [#4314](https://github.com/promptdriven/pdd/pull/4314) with no change to the host. Only the adapter differs.

| Run | Expected |
| --- | --- |
| A checkout prompt calls the shop's inventory and pricing code | 14, and one of three teas left |
| The shop's checkout code calls a pricing prompt that gives 10% off | 12.6, and one tea left |
| Either, with one tea in stock | `OUT_OF_STOCK`, and the stock does not change |
| Checkout code calls a pricing prompt, which calls the shop's tax code | 21, and one tea left |

All of these pass in all three languages. A small script stands in for the hosted prompts, so nothing here ran against the live service.

## Run it

You need Node 22.15 or later, Python 3.9 or later, and Rust.

```sh
# From a checkout of promptdriven/pdd
git fetch origin attachments && git worktree add --detach ../pdd-attachments FETCH_HEAD
git fetch origin pull/4314/head && git worktree add --detach ../pdd-4314 b2f0026afc
bash ../pdd-attachments/2026-12-23-local-code-fixes/any-language/run.sh ../pdd-4314 ../any-language-work
```

It adds one test file to `../pdd-4314`. Everything else goes in the work folder.

## What an adapter does

1. Load the module.
2. Match the named inputs to the function's parameters.
3. Swap the database module, and any module that is now a prompt, for functions that ask the host.
4. Return the result, or the error code.

JavaScript (61 lines) and Python (79 lines) swap a module as it is imported. Rust (176 lines) cannot, so the adapter prepares a copy of the project. A swapped function keeps its signature and types and gets a new body. The copy needs a rebuild when an interface changes, but not when a prompt changes.

## Limits

- Each module needs its own program. If checkout and tax share one, the last run above stops with `door-transport-busy`. Separate programs do not share what a module keeps in memory.
- The Rust adapter handles plain functions and simple types. It does not handle methods, generics or lifetimes.
- There is no sandbox and no check that files are unchanged. Those belong in the host.
- The adapters only run code. Planning still needs a file reader for each language.

## The builder in #4316

Its instructions name no language, and their example is Python. Asked for a new module, the model wrote Python in 3 of 3 runs on the Rust shop and 3 of 3 on the JavaScript shop. PDD then refused all six answers, because their `pdd.json` had the wrong shape.

With `"start":["<program>","<argument>"]` as the example, and this added, 9 of 9 runs on the Rust, Python and JavaScript shops used the project's language:

> Look at the project first. Use the language, build tool and style of the code around it, and never add a new language.

PDD still refuses the Rust answers with `unowned target`, because a new Rust module needs a line in the existing `src/lib.rs`. It also refuses three of the other six, because their `pdd.json` leaves out the build command.
