# Existing code whose database module is replaced, 29 December

When the Host answers for a project's database module, some existing code gets a wrong answer with no error. We ran the same small functions twice: once as they are, and once through the adapter.

| Files | Apply to | Today | With the fix |
| --- | --- | --- | --- |
| `4256-tests.patch`, `4256-fix.patch` | [#4256](https://github.com/promptdriven/pdd/pull/4256) at `fd982d1a4` | 6 of 6 fail | 6 pass, and so do the 88 adapter tests that were there |
| `python-tests.patch` | `main` at `84bd76fba` (PDD 0.2.13) | 3 of 3 fail | No fix yet |

A test passes when the adapter gives the real answer or refuses the call.

**Who can hit this today?** No `pdd` command answers for a replaced database yet. In 0.2.13, `pdd door check` refuses such a query with `door-local-test-only`. The JavaScript cases without a database (tests 2, 3, 5 and 6) already go wrong in 0.2.13 when a project has a hand-written setup.

## JavaScript, from the branch of #4256

```sh
A=https://raw.githubusercontent.com/promptdriven/pdd/attachments/2026-12-29-replaced-databases
curl -sL $A/4256-tests.patch | git apply
node --test test/review-4256-b.test.mjs    # 6 fail
curl -sL $A/4256-fix.patch | git apply
node --test test/review-4256-b.test.mjs    # 6 pass
```

## Python, from `main`

```sh
A=https://raw.githubusercontent.com/promptdriven/pdd/attachments/2026-12-29-replaced-databases
curl -sL $A/python-tests.patch | git apply
node --test test/review-python-database.test.mjs    # 3 fail
```

You need Node 22.16 or later and Python 3. The tests use a small stand-in for the Host. The real Host gives the same wrong answers when its test databases are on, as in PDD's Rust tests.
