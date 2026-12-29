# Projects where only some prompts have code, 27 December

Three tests that fail on `main`, and a change we tried for the last one. They failed in PDD 0.2.12 and still fail in 0.2.13 (`84bd76fba`), with the same errors. The comments on the two issues explain the problems.

| Test | Issue | On `main` |
| --- | --- | --- |
| `a_story_can_use_local_code_and_a_prompt_without_code` | [#4247](https://github.com/promptdriven/pdd/issues/4247) | `Story failed: revision-mismatch` |
| `local_code_that_can_call_a_prompt_without_code_is_not_blocked` | [#4247](https://github.com/promptdriven/pdd/issues/4247) | `blocked: missing-binding` |
| `a_prompt_can_be_built_while_another_prompt_has_no_code` | [#4248](https://github.com/promptdriven/pdd/issues/4248) | `no complete Story proof for selected prompt` |

The service and the builder are stand-ins, so nothing here ran against the live service.

## Run the tests

You need Node 22.16 or later, Python 3 and Rust.

```sh
# From a checkout of main
A=https://raw.githubusercontent.com/promptdriven/pdd/attachments/2026-12-27-mixed-stories
npm ci --ignore-scripts
curl -sL $A/tests.patch | git apply
cargo test -p pdd-cli --test js_port_runtime_cli_2 prompt_without_code
cargo test -p pdd-cli --test js_port_runtime_cli_2 another_prompt_has_no_code
```

`tests.patch` is for 0.2.13. For 0.2.12, use `tests-0.2.12.patch`, which has the same three tests.

## The change for #4248

```sh
curl -sL $A/4248-trial-change.patch | git apply
```

A build then only has to pass the Stories that call its prompt. In 0.2.12, the third test passed with this change, and so did the 60 builder tests that were already there. One of those 60 needs Node outside `/usr/local/bin`, with or without this change. The change applies to 0.2.13 too, but we haven't run those tests there.

This is a trial, not a finished fix. It misses Stories that reach the prompt only through another module.
