# Local code in PDD: follow-up, 24 December

All the fixes from [23 December](../2026-12-23-local-code-fixes) are in, and all 57 of those tests pass on the current branches. The tests here cover what is new since then.

| PR | Tested at | New tests | Still fail with the fix |
| --- | --- | --- | --- |
| [#4254](https://github.com/promptdriven/pdd/pull/4254) generation | `c3878d3bb6` | 2 | 0 |
| [#4268](https://github.com/promptdriven/pdd/pull/4268) capture | `7778cad3f3` | 4 | 2 |

Nothing uses either one yet. With both fixes, all the other tests of both PRs pass too.

From the PR's branch:

```sh
A=https://raw.githubusercontent.com/promptdriven/pdd/attachments/2026-12-24-local-code-follow-up
curl -sL $A/4254-tests.patch | git apply
curl -sL $A/4254-fix.patch | git apply
node --test test/review-4254-b.test.mjs
```

For #4268, use the two `4268` patches and `test/review-4268-b.test.mjs`.

## #4254: a wrong prompt passes

When a prompt lists its calls, the generated tests answer those calls but only check what the prompt returns. We ran the sample shop's tests through the service's own interpreter, offline, with a script in place of the model:

| Checkout prompt | Today | With the fix |
| --- | --- | --- |
| Correct | passes | passes |
| Takes the stock twice | passes | fails |
| Never takes the stock | passes | fails |
| Takes one tea instead of two | passes | fails |
| Prices an order it can't fill | passes | fails |

**Fix:** each step also checks how often each listed call was made. A call that the original code never made is logged with `port.write`, so it counts. An empty list of answers isn't enough: the service gives the prompt an error, doesn't count the call, and carries on.

A failed call is now answered as `{ "error": { "code": "OUT_OF_STOCK" } }`, which is what a prompt gets when a prompt it calls fails. `pdd lint` accepts the new tests.

Still open:

- A prompt that lists no calls gets no such check and no warning, even when the original code writes.
- A call that two prompts of one batch both list gets no check.

## #4268: what capture can't record yet

| Test | Problem | Fixed here |
| --- | --- | --- |
| 1 | An insert that also stores the time is refused, even when the code never returns the time. The cause is the moved clock, which we suggested. In two real databases, 65 of 73 tables have a column that defaults to the current time. | No |
| 2 | A recorded table loses its key, its defaults and its unique rule. The same insert returns `{"id": 1, "state": "open"}` at first, and nulls when it starts from the recorded table. | No |
| 3 | `(unixepoch(?) - unixepoch(?)) / 86400` on two fixed dates is refused as clock-dependent. The replacement `unixepoch` returns a decimal number. | Yes |
| 4 | `lines.map(price)` records the call without its values, because `map` passes two extra arguments. | Yes |

Suggestions for the other two:

- **Test 1:** run each case at one fixed time and record that time with it. Use the moved clock only to find answers that depend on the date.
- **Test 2:** record the `create table` statement. That keeps the column types too.

`4268-fix.patch` also lets `discoverOperations` read a migrated test that has the new call checks from #4254.
