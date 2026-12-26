# Contributing to PDD

Thank you for helping. Small changes are welcome: a typo fix, a clearer sentence, a regression test, or a well-scoped issue.

**Well-defined, reproducible issues are one of the highest-impact ways to contribute.** A crisp bug report or enhancement with grounded command output, clear acceptance criteria, and verification steps is often more valuable than an unaligned pull request, because maintainers — and PDD's autonomous workflow (`/autopilot`), once triaged and approved — can turn well-specified issues into reviewed pull requests end-to-end. Follow [`docs/ISSUES.md`](docs/ISSUES.md) (written for both people and coding agents) or open one from the [issue forms](https://github.com/promptdriven/pdd/issues/new/choose).

Not sure where to start? Ask on [Discord](https://discord.gg/Yp4RTh8bG7) or browse [open issues](https://github.com/promptdriven/pdd/issues).

## Claiming an Issue (Target Date Required)

Before starting work on an issue, check **existing assignees**, open pull requests, and existing comments so two contributors do not duplicate work. Then comment on the issue with:

1. **Your target date (`YYYY-MM-DD`)** — when you plan to open a pull request.
2. **A brief plan** — 1–3 lines describing your approach and any scope question that needs alignment before coding.

Example comment:

```text
Claiming this — target PR date: YYYY-MM-DD.
Plan: update the owning prompt and Story, add a CLI regression test, and verify with `pdd prove`.
```

- **Assignment confirms the claim:** Commenting signals your claim to maintainers and other contributors, and a maintainer assigns the issue to you to confirm it. (When picking new issues, Autopilot skips issues that already have an assignee or an open same-repo PR linked by an `issue-<N>` branch name or a `Closes #N`/`Fixes #N`/`Resolves #N`/`Refs #N`/`(#N)` reference in the PR title or body — not GitHub's sidebar link alone. It ignores open pull requests from forks (when `head.repo.full_name` differs from the target repo) and comments from untrusted accounts (outside repo owners, members, collaborators, and configured `trusted_users` or `stage_approvers`), so fork contributors rely on maintainer assignment to protect their claim.)
- **Filing and implementing it yourself?** Fill in the optional `Target date` field of the [bug](https://github.com/promptdriven/pdd/issues/new?template=bug.yml) or [feature](https://github.com/promptdriven/pdd/issues/new?template=feature.yml) form and post a short claim comment after submitting so your claim is visible in the thread and a maintainer can assign the issue to you.
- **Timeline changed or blocked?** Post a quick update with a revised target date, or unclaim the issue so another contributor can pick it up.
- **No update past the target date:** If a claimed issue passes its target date with no update, maintainers may check in and reassign or finish it so the project keeps moving.

## Prerequisites and setup

PDD is a 10-crate Rust workspace (`crates/pdd-*`) paired with a thin Node.js npm launcher (`bin/`), a PyPI native wheel launcher (`python/`), the Client JIT and runtime runner host (`runtime-jit/`), and two bundled skills (`skills/pdd/` and `skills/autopilot/`).

You need:

- **Rust** pinned in [`rust-toolchain.toml`](https://github.com/promptdriven/pdd/blob/main/rust-toolchain.toml) (`1.100.0`, with `clippy` and `rustfmt`)
- **Node.js >= 22.16.0** (for `@promptdriven/runtime-client`, `runtime-jit/`, and tooling tests)
- **Git**

Clone, install JS dependencies, and build the Rust CLI:

```sh
git clone --depth 1 https://github.com/promptdriven/pdd.git
cd pdd
npm ci --ignore-scripts
cargo build --locked -p pdd-cli
./target/debug/pdd --help
```

To invoke the npm launcher against your locally built binary:

```sh
PDD_NATIVE_BIN="$PWD/target/debug/pdd" node bin/pdd.mjs --help
```

*Need full Git history? Run `git fetch --unshallow`.*

## Make a change

1. **Check alignment and claim the issue.** Review `PRD.md` (when present in the repository) and [`product/plan.md`](https://github.com/promptdriven/pdd/blob/main/product/plan.md#product-decisions) (`## Product Decisions`). For new features, update `product/plan.md` first (`product/plan.md` -> Prompt Space -> Code Space). Prefer extending an existing command or flag over adding a new top-level verb, flag, or file format; new public contracts, changed defaults, and breaking changes need maintainer alignment first. If you are working on an issue, comment with your target date before starting.
2. **Create a topic branch** off `main`.
3. **Start in Prompt Space for behavior changes.** Find the owning prompt in order: run `./target/debug/pdd owner <path>`, check for a top-of-file `Prompt:` header, and search `prompts/` by command or subsystem name (`git grep -l "<name>" prompts/`). Update the owning `.prompt.md` (and Story when applicable; native-only adapters with `kind: native-only` have zero Stories and are verified with real-machine native checks per [Ports and native code](skills/pdd/references/ports-and-native.md)) before changing product code. Before writing or editing a prompt or Story, read the full [Prompting guide](skills/pdd/references/prompting.md) (and [Story guide](skills/pdd/references/stories.md) for Stories). Do not create a second set of prompt rules.
4. **Refresh prompt cards, lint, and prove in Prompt Space.** Whenever you change a prompt's `Inputs, outputs & dependencies` table, run `./target/debug/pdd draw` and verify with `./target/debug/pdd draw --check`. Run `./target/debug/pdd lint` (and `./target/debug/pdd lint --diff origin/main`) to verify prompt structure, contracts, and Story coverage offline. For new features and behavior changes, run the applicable Prompt Space checks (`./target/debug/pdd test` and live preview `./target/debug/pdd <PROMPT.md|STORY|.>`), share the results, and get maintainer approval on the contract before moving to Code Space. If Prompt Interpreter access is unavailable or a check fails, report the blocker and wait for an explicit maintainer opt-out before writing product code (see [`AGENTS.md`](AGENTS.md) and [`WORKFLOW.md`](https://github.com/promptdriven/pdd/blob/main/WORKFLOW.md)).
5. **Change non-product files directly.** Docs, tests, issue templates, CI workflows, and lockfiles have no owning prompt.
6. **Add a test and prove real behavior in Code Space.** Take expected values from the prompt and Story — never copy what the code prints. Use Rust tests for CLI behavior and Node tests for launcher and tooling behavior, and exercise changed CLI behavior on the built `./target/debug/pdd` binary.
7. **Run the checks.**

## Run tests and checks

Run one focused Rust test target:

```sh
cargo test --locked -p pdd-cli --test cli_dispatch
```

Run the full workspace test suite, Node tooling tests, formatting, clippy, docs check, prompt checks, and offline proof:

```sh
cargo test --locked --workspace
npm run test:tooling
npm test
cargo fmt --all --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked -p pdd-cli --test docs
./target/debug/pdd draw --check
./target/debug/pdd lint
./target/debug/pdd lint --diff origin/main
./target/debug/pdd prove --base origin/main
```

`npm test` runs `cargo test --locked --workspace && npm run test:tooling`. It is 100% offline — it needs no account, no live service, and no AI calls.

## Open a pull request

Open your PR against `main` and include:

- Why you made the change and which behavior changes.
- Exact test commands you ran and their real results.
- Anything not proved yet (`Not proved:`).
- `Closes #N` for each issue the PR finishes (use `Refs #N` if more work remains).

Keep changes small, and keep prompts, `.prompt.svg` cards, tests, and code in the same PR. Never commit credentials, private logs, operational reports, internal repository names, Prompt Interpreter session links (`.../s/...`), or personal data. A merge requires review against [`REVIEW.md`](https://github.com/promptdriven/pdd/blob/main/REVIEW.md) and a green `npm test`.

## Changing docs

- Docs describe `pdd` as it works today — history and change notes go in GitHub release notes (`cargo test --locked -p pdd-cli --test docs` enforces this).
- Command tables in `docs/cli.md` are generated from `crates/pdd-cli/src/catalog/routes.rs`. After editing the catalog, run `PDD_WRITE_CLI_DOCS=1 cargo test --locked -p pdd-cli --test docs`.
- When adding or removing a page under `docs/`, update `docs/index.md` and `"files"` in `package.json`.

## License

Contributions are under the [MIT license](LICENSE). Keep applicable notices.

## Details for maintainers

<details>
<summary><b>Review rules</b></summary>

Show what changed after feedback, including any unresolved point. A proposed contract requires the person's actual decision before treating it as accepted. Report drafted expectations, executed tests, and manual observations separately. A passing example is not proof about other projects; ordinary tests are not formal verification.

Prepare a PR with the reason for the change, the behavior affected, actual test commands/results, and remaining limits. Publish or merge only through the authorized repository workflow. Review and a green public full suite are required before publication of public source. Keep operational reports, private logs, and credentials outside the tree.

Explain the useful outcome in a Story and author expected cases from that contract rather than copying the implementation's answer. Choose a [workflow](docs/workflows.md) when helpful.

</details>

<details>
<summary><b>Package checks</b></summary>

Keep skill files concise and run `npm run test:tooling` to verify skill structure, frontmatter, and embedded bundles in `crates/pdd-setup/src/skills/bundled.rs`. The test suite is the authoritative source for current skill structure and packaging rules.

Documentation and packaging changes must preserve a complete skill bundle so canonical guides, skill entrypoints, references, and example links resolve from a clean extracted package. To inspect a package without installing globally:

```sh
mkdir -p /tmp/pdd-pack-check
npm pack --ignore-scripts --pack-destination /tmp/pdd-pack-check
```

Use a fresh temporary directory if that destination already contains prior artifacts. Extract the returned archive into another clean directory, inspect its files, and test the launcher against your built binary with `PDD_NATIVE_BIN`. Do not publish to npm or change a global `pdd` to test packaging.

</details>

<details>
<summary><b>Scope of the package</b></summary>

Keep the package self-contained, with no hosted services, private dependencies, operational fixtures, or credentials in source or package artifacts. An optional proposal for a future capability is not an implemented public command.

</details>

<details>
<summary><b>Tooling test isolation</b></summary>

Node tooling tests in `test/*.test.mjs` isolate user state by importing `test/helpers/test-home.mjs` before modules under test. It allocates a temporary `HOME`, strips inherited state and agent config overrides, and blocks accidental OS account-home lookups (`PDD_TEST_ACCOUNT_HOME`) unless an injected fake is provided. Run a focused tooling test with:

```sh
node --import ./test/helpers/test-home.mjs --import ./test/helpers/test-net-guard.mjs --test test/<file>.test.mjs
```

</details>
