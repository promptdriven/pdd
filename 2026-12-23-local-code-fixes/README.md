# Local code in PDD: failing tests and suggested fixes

For the five PRs updated on 22 December. Each one has a tests patch, whose new tests all fail on the commit below, and a fix patch.

| PR | Tested at | New tests | Still fail with the fix |
| --- | --- | --- | --- |
| [#4271](https://github.com/promptdriven/pdd/pull/4271) comparison | `a820bf3bdb` | 8 | 0 |
| [#4268](https://github.com/promptdriven/pdd/pull/4268) capture | `b628a681f4` | 6 | 2 with the #4254 fix, 3 without |
| [#4256](https://github.com/promptdriven/pdd/pull/4256) executor | `32539aaffc` | 23, and 3 controls that pass | 0 |
| [#4254](https://github.com/promptdriven/pdd/pull/4254) generation | `d8fbb65df8` | 11 | 1 |
| [#4250](https://github.com/promptdriven/pdd/pull/4250) planner | `b7ce30989c` | 6 | 5 |

**#4271 and #4268 should not merge without their fix**, because they change commands people use today. Nothing uses the other three yet.

Each PR's own tests pass with its fix. With all five PRs and fixes merged on `main` at `db60237ef`, so do all the Rust tests in `pdd-core`, `pdd-runtime` and `pdd-cli` and all the Node tests. One test in #4268 needed a new expected result, which is in its fix. Nothing here ran against the live service.

> **The TypeScript patch from 22 December has a bug.** It passes a left-out argument as `null`, so `qty = 1` gives 0. `4256-fix.patch` corrects it.

## Use a patch

From the PR's branch:

```sh
A=https://raw.githubusercontent.com/promptdriven/pdd/attachments/2026-12-23-local-code-fixes
curl -sL $A/4271-tests.patch | git apply
curl -sL $A/4271-fix.patch | git apply
```

| PR | Run the new tests |
| --- | --- |
| #4271 | `cargo test -p pdd-cli --test js_port_runtime_cli review_` |
| #4268 | `node --test test/review-4268.test.mjs` |
| #4256 | `node --test test/review-4256.test.mjs` |
| #4254 | `cargo build -p pdd-cli && node --test test/review-4254.test.mjs` |
| #4250 | `cargo test -p pdd-core --test review_4250` |

The fixes also update the matching prompts.

## #4271: runs that agree fail

`pdd test --target both` exits 1 although both sides agree. On `main`, the first four cases below pass.

| Case | Cause | Fix |
| --- | --- | --- |
| Criteria named like `AC1` | PDD uploads `ac-sha256-…` in their place, and the answer comes back with that ID. | Map each ID back, per test file. |
| A second run without `--fresh` | A saved pass has no measured values. | Never reuse a saved pass for a comparison. |
| Long, large or private values, and length checks | The service cuts strings at 256 characters and lists at 32 items, and hides fields such as `token_count`. A length check returns the whole value. | Compare everything the service did show. Compare lengths as lengths. |
| A step with `"target": "prompt"` | The code never runs it, so its results count as extra. | Leave those results out. |
| `contains` passes and `equals` fails on one path | The failure list has no operator, so the wrong check gets the failure. This is also wrong on `main`. | Read failures from the measured checks. |
| Long text with `─` or `é` in a disagreement | The report cuts it in the middle of a character and crashes. `main` has the same line, but reaches it less often. | Cut between characters. |

The tests use a fake server that returns values whole, which is why CI is green. We compared 75 kinds of agreeing checks, using the service's real grading: `main` agrees on 75, the PR on 52, and the PR with this fix on 73. A changed value is still caught.

The other two are integers above 2^53, which the Runtime Client reads as ordinary JSON numbers, and field names that start or end with a space.

## #4268: `pdd test --jit` can accept a wrong program

When two tests give the same input and expect different answers, both are now dropped, in every project. Say a test adds tea twice and expects 1, then 2. With both dropped, a program that always answers 1 passes.

**Fix:** drop them only for operations that are being migrated. Test 12 in `case-capture.test.mjs` then expects both to stay when the local records are missing. The fix also stops a crash on 64-bit IDs.

Still open, before anything calls capture:

- **State in memory is lost.** Each step runs in a new process, so a counter starts again. Run a case's steps in one process.
- **Dates are frozen as facts.** Both runs happen on the same day, so an answer with today's date looks stable. Run the second one with the clock moved ahead. SQLite's own `current_timestamp` needs a wait of over a second between runs.
- **Column types are not recorded.** `cents / 100` on an integer column is captured as 7, but the recorded rows give 7.99. There is no test for this one.

## #4256: wrong answers and real writes

What the fix changes:

- A left-out argument stays left out. In 218 calls compared with the real functions, the PR gave 31 wrong answers and the fix gives none.
- Code works on a copy of a local SQLite file. Today a `COMMIT` in the code ends the protecting transaction, and the real file changes. Code that opens its own SQLite file is refused.
- An answer that follows a refused network call is refused too. Today the code can catch the error, and its fallback counts as the real answer.
- Code that uses the db module without `await` gives `effect-not-awaited`, not an answer. Today `row.stock < qty` is false on a promise, so out of stock looks like a success.
- `insert ... returning` gives its rows, and a delete that starts with `with` needs the write grant.
- A prerequisite that reads files or uses the network still needs an adapter.
- Constants, classes, wrapped functions, rest parameters and re-exports are not offered as calls, because every call to them is refused.
- Results over about 145 KB arrive.
- Code that calls a prompt gives `not-local-code`, not `source-changed`.

Merging this down into #4268 gives one conflict, in the code that runs each statement. `4256-fix-on-4268.patch` is that merge, already resolved, for the #4268 branch.

## #4254: tests that contradict each other

In the sample shop, buying two teas should give `{"total": 14}` in one test and `OUT_OF_STOCK` in another, and neither test mentions the stock.

What the fix changes:

- **Each test states its starting stock** in `initial_world`. This also tells `pdd jit` where each case starts. It reverses one line of `migration-batch.prompt.md`, so please check it. Only rows that a person wrote as a seed go in. Rows from a real database stay local, so two of those tests can still contradict each other. Capture should ask for a small seed then.
- `.pdd/migrate/.gitignore` keeps drafts out of `git status` and the project's own `pdd lint`, which fails today if the project does not ignore `.pdd/`.
- The approved-test check reads `lte`, `gte`, `exists` and `/body#json:/total`, compares steps in order, and stops when it cannot compare the starting stock.
- A file that a person adds to the staged folder blocks the next run, as an edit does. Today it is moved away with no message.

Still open: a prompt that lists exactly one port, as one for `src/report.js` would, fails `pdd lint` with `invalid-simulation-binding`. Its tests need a binding for that call, so capture has to record calls between modules too.

## #4250: a broken file can look ready

If `db.js` imports a missing file, selecting `checkout.js` blocks it. Selecting `checkout.js` and `db.js` together makes checkout ready. The fix is three lines.

The other five tests cover less common cases, so they can follow later. In two real apps, 5,370 of 5,381 imports and 3,974 of 4,146 exported functions matched the TypeScript compiler, and the planner was right about whether Node can load 1,202 of 1,204 files.

| Test | What it covers |
| --- | --- |
| `review_2` | TypeScript that Node cannot load, with no warning. The common one is `import { Line }` where `Line` is an interface. |
| `review_3` | An `import_map` entry for `./util` changes `./util` in every folder. |
| `review_4` | Six ways to export hide a new parameter from callers, such as `export { quote }`. |
| `review_5` | Six project layouts drop a local import with no message, such as Vite's `tsconfig.app.json`. |
| `review_6` | Seven valid forms are blocked, such as a comment inside import braces. |

## One host for every language, with #4314

PDD has to work in any language, so JavaScript should be one adapter and not the design. [`any-language`](any-language) runs the same small shop in JavaScript, Python and Rust through #4314's Rust host, with no change to the host. Prompts call code and code calls prompts in all three. Its README also covers the language problem in the #4316 builder.

`door-v2-join.mjs` is an earlier step, for JavaScript only. It puts #4256's executor behind the message loop in #4314's `door-v2-js.mjs`. It gives 14 for the quote, reserves two of three teas, then refuses two more with `OUT_OF_STOCK`.

On its own, `door-v2-js.mjs` passes the whole input as the first argument. That suits new code, but not existing functions: `quote(lines)` gets `{ lines: [...] }` and fails.

## CI does not run two checks

- "the staged checkout passes pdd lint" is skipped, because that job has no `pdd` program.
- `test/migration-batch-named-input.test.mjs` is not in `test:tooling`.

Both pass here.
