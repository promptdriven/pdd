# Contributing to PDD

Welcome — we're glad you're here. Every contribution helps, whether it's a typo fix, a clear bug report, a regression test, or a full feature PR.

- **Questions or ideas?** Ask on [Discord](https://discord.gg/Yp4RTh8bG7) or start a thread in [GitHub Discussions](https://github.com/promptdriven/pdd/discussions).
- **Spotted a bug or have a proposal?** Filing a crisp, reproducible issue is one of the highest-impact ways to contribute — see [`docs/ISSUES.md`](docs/ISSUES.md) or pick an [issue template](https://github.com/promptdriven/pdd/issues/new/choose).
- **Community standards:** All participation follows our [Code of Conduct](https://github.com/promptdriven/pdd/blob/main/CODE_OF_CONDUCT.md) and [Governance](https://github.com/promptdriven/pdd/blob/main/GOVERNANCE.md).

---

## Quick setup for using PDD

If you're contributing to a PDD project (or testing PDD inside your coding agent — **Codex**, **Claude Code**, or **Antigravity**), install the CLI and run `pdd setup`:

```sh
npm install -g @promptdriven/pdd && pdd setup
```

*(Using Python? `uv tool install pdd-cli && pdd setup` works too.)*

`pdd setup` installs the `/pdd` and `/autopilot` skills, checks prerequisites, and configures MCP for your coding agent. Run `pdd doctor` anytime to verify your local environment.

To build and develop the `pdd` CLI itself from source, see [Pathway D: Rust CLI development from source](#d-rust-cli-development-from-source) below.

---

## Choose your pathway

| If you want to… | Start here | Prompt Space needed? |
|---|---|---|
| Fix a typo, doc page, template, or CI workflow | [Pathway A: Docs & small fixes](#a-docs-or-small-non-product-fix) | No |
| Report or fix a bug | [Pathway B: Bug report or bug fix](#b-bug-report-or-bug-fix) | Only if the owning prompt/spec is wrong |
| Add a feature or change product behavior | [Pathway C: New feature (Prompt Space → Code Space)](#c-new-feature-prompt-space-to-code-space) | **Yes — always first** |
| Build and test the Rust CLI locally | [Pathway D: Rust CLI development from source](#d-rust-cli-development-from-source) | For behavior changes |

### A. Docs or small non-product fix

Docs, issue/PR templates, CI workflows, lockfiles, and pure test upkeep have no owning prompt.

1. Check ownership before editing:
   ```sh
   pdd owner <path>
   ```
2. Edit the file directly on a topic branch off `main`.
3. Confirm only non-product files changed and verify offline before opening your PR *(use `./target/debug/pdd` if running from a source build per [Pathway D](#d-rust-cli-development-from-source))*:
   ```sh
   pdd status --changed
   pdd lint --diff origin/main
   cargo test --locked -p pdd-cli --test docs
   ```

### B. Bug report or bug fix

1. **Report or claim first.** Follow [`docs/ISSUES.md`](docs/ISSUES.md) for bug reports. If fixing an existing issue, [claim it with a target date](#claiming-an-issue-target-date-required) so work isn't duplicated.
2. **Reproduce before fixing.** Capture the defect with the smallest failing test (or contrast command) on the real surface before touching implementation code:
   ```sh
   ./target/debug/pdd prove contrast --base origin/main --test "<failing-cmd>" --expect "<defect-output>"
   ```
3. **Check prompt ownership.** Find the owning prompt via `./target/debug/pdd owner <path>`, a top-of-file `// Prompt:` header, or `git grep -l "<name>" prompts/`.
   - **Prompt/spec is wrong:** update the owning `prompts/*.prompt.md`, `user_stories/*.md`, and scenario JSON first (see Pathway C).
   - **Prompt is already right (pure code bug):** fix the code with Red→Green TDD and add a permanent regression test so the defect cannot return.
4. **Prove the fix** on the real built `./target/debug/pdd` binary and run the full offline suite.

### C. New feature: Prompt Space to Code Space

PDD is built with PDD: **prompts own behavior; code is verified output.**

1. **Align on scope first.** Check [`PRD.md`](https://github.com/promptdriven/pdd/blob/main/PRD.md) and [`product/plan.md`](https://github.com/promptdriven/pdd/blob/main/product/plan.md#product-decisions) (`## Product Decisions`). Prefer extending an existing command or flag over adding a new top-level verb, flag, or file format. For new features, update `product/plan.md` first *(if you want early feedback on a major breaking or public-contract change, an issue comment or optional staged Prompt Space PR is welcome, though not required)*.
2. **Author in Prompt Space first.** Before reading or changing product code, read [`skills/pdd/references/prompting.md`](skills/pdd/references/prompting.md) and [`skills/pdd/references/stories.md`](skills/pdd/references/stories.md). Update or create:
   - Owning `prompts/*.prompt.md`
   - `user_stories/*.md`
   - Scenario JSON (`tests/*.json`; in this repo, CLI runtime scenarios live in `test/runtime/*.json`)
3. **Draw, lint, test, and preview in Prompt Space.**
   ```sh
   ./target/debug/pdd draw                   # refresh .pdd/cards/*.prompt.svg when I/O tables change
   ./target/debug/pdd draw --check           # verify cards are up to date
   ./target/debug/pdd lint                   # offline structure, contract, and Story checks
   ./target/debug/pdd lint --diff origin/main
   ./target/debug/pdd test [STORY...]        # verify Stories on the Prompt Interpreter
   ./target/debug/pdd <PROMPT.md|STORY|.>    # run a live preview before writing code
   ```
   Review the prompt diff, Story criteria, live preview, and passing Prompt Space results yourself — you do **not** need to pause and wait for maintainer approval before moving to Code Space. *(A staged Prompt Space PR is optional — useful only if you want early maintainer alignment on a large breaking or new public contract — never required.)* If Prompt Interpreter checks fail or access is unavailable, stop and report the blocker instead of skipping ahead without proof (see [`AGENTS.md`](AGENTS.md)).
4. **Implement, verify in Code Space, and open one complete PR.**
   - Write code that matches your verified prompt and keep `// Prompt:` ownership lines current.
   - Take expected test values from the prompt and Story — **never** copy what your code happens to print.
   - Exercise changed CLI behavior on the real built `./target/debug/pdd` binary, run the offline suite (`npm test`), and run `./target/debug/pdd prove --base origin/main`.
   - Keep prompts, `.prompt.svg` cards, Stories, tests, and code together in **one complete, verified PR** for maintainers to review.

### D. Rust CLI development from source

PDD is a 10-crate Rust workspace (`crates/pdd-*`) paired with a thin npm launcher (`bin/`), PyPI wheel launcher (`python/`), Client JIT & runtime host (`runtime-jit/`), and two bundled skills (`skills/pdd/` and `skills/autopilot/`).

**Prerequisites:**

- **Rust** pinned in [`rust-toolchain.toml`](https://github.com/promptdriven/pdd/blob/main/rust-toolchain.toml) (`1.100.0`, with `clippy` and `rustfmt`)
- **Node.js >= 22.16.0** (for `@promptdriven/runtime-client`, `runtime-jit/`, and tooling tests)
- **Git**

**Build from source:**

```sh
git clone --depth 1 https://github.com/promptdriven/pdd.git
cd pdd
npm ci --ignore-scripts
cargo build --locked -p pdd-cli
./target/debug/pdd --help
```

*(Need full Git history for diffs or `pdd prove`? Run `git fetch --unshallow`.)*

Test the npm launcher against your local binary:

```sh
PDD_NATIVE_BIN="$PWD/target/debug/pdd" node bin/pdd.mjs --help
```

**Run tests and checks:**

```sh
# Focused Rust test target
cargo test --locked -p pdd-cli --test cli_dispatch

# Full offline suite (Rust workspace + Node tooling; zero account, network, or AI calls)
npm test

# Formatting, lints, docs parity, prompt cards, and offline proof
cargo fmt --all --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked -p pdd-cli --test docs
./target/debug/pdd draw --check
./target/debug/pdd lint
./target/debug/pdd lint --diff origin/main
./target/debug/pdd prove --base origin/main
```

---

## Claiming an issue (target date required)

Before starting work on an issue, check **existing assignees**, open pull requests, and comments so two people don't duplicate effort. Then comment on the issue with:

1. **Your target date (`YYYY-MM-DD`)** — when you plan to open a pull request.
2. **A brief plan (1–3 lines)** — your approach and any scope question to align on first.

```text
Claiming this — target PR date: YYYY-MM-DD.
Plan: update the owning prompt and Story, add a CLI regression test, and verify with `pdd prove`.
```

- **Assignment confirms the claim:** A maintainer assigns the issue to you after you comment. Fork PRs rely on maintainer assignment so automated triage knows the issue is claimed.
- **Filing and implementing yourself?** Fill in the optional `Target date` field on the [bug](https://github.com/promptdriven/pdd/issues/new?template=bug.yml) or [feature](https://github.com/promptdriven/pdd/issues/new?template=feature.yml) form and leave a short claim comment after submitting.
- **Plans changed or blocked?** Post a quick updated target date, or unclaim the issue so someone else can pick it up. If a target date passes with no update, maintainers may check in and reassign it.

---

## Opening a pull request & blind review

Open your PR against `main` using the [PR template](https://github.com/promptdriven/pdd/blob/main/.github/PULL_REQUEST_TEMPLATE.md). Keep changes focused and include:

- **Why & what changed** (including any behavior or contract change).
- **Exact verification commands** you ran and their **real observed results** (including live runs on `./target/debug/pdd` for CLI changes).
- **`Not proved:`** — an honest list of anything you could not verify locally.
- **`Closes #N`** for each issue the PR completes (use `Refs #N` if follow-up work remains).

Every PR is reviewed against [`REVIEW.md`](https://github.com/promptdriven/pdd/blob/main/REVIEW.md) — including a **blind read-only audit** checking public hygiene, prompt-first parity, real binary proof, and zero weakened tests or security checks — and requires a green `npm test` before a maintainer merges. See [`WORKFLOW.md`](https://github.com/promptdriven/pdd/blob/main/WORKFLOW.md) for protected paths and repository policy.

---

## Security & privacy hygiene

This is a public repository. **Never** commit or paste into issues, PRs, fixtures, or logs:

- Personal tokens, API keys, credentials, or `gh auth token` output
- Private runtime URLs or Prompt Interpreter session links (`.../s/...`) — anyone with a session link can access it and spend its calls
- Internal or private repository names, internal hostnames, operational reports, or personal data (PII)

**Suspected security vulnerability?** Do **not** open a public issue or PR. Report it privately via the [GitHub private advisory form](https://github.com/promptdriven/pdd/security/advisories/new) or email **security@promptdriven.ai**. See [`SECURITY.md`](https://github.com/promptdriven/pdd/blob/main/SECURITY.md) for response targets and coordinated disclosure.

---

## Changing docs

- Describe `pdd` **as it works today** — release history belongs in [GitHub Releases](https://github.com/promptdriven/pdd/releases) (`cargo test --locked -p pdd-cli --test docs` enforces this).
- Command tables in `docs/cli.md` are generated from `crates/pdd-cli/src/catalog/routes.rs`. After editing the catalog, regenerate them with:
  ```sh
  PDD_WRITE_CLI_DOCS=1 cargo test --locked -p pdd-cli --test docs
  ```
- When adding or removing a page under `docs/`, update [`docs/index.md`](docs/index.md) and `"files"` in [`package.json`](package.json).

<details>
<summary><b>Maintainer & packaging notes (skills, <code>npm pack</code>, isolated tooling tests)</b></summary>

- **Bundled skills:** Skills live strictly in `skills/pdd/` and `skills/autopilot/` and are embedded directly into `crates/pdd-setup/src/skills/bundled.rs` via `include_str!`. Keep `pdd-skills:` frontmatter matching `package.json` `version` and run `npm run test:tooling` to verify skill caps, links, and bundles.
- **Inspecting the npm tarball locally:** Test packaging cleanly without installing globally or publishing:
  ```sh
  mkdir -p /tmp/pdd-pack-check
  npm pack --ignore-scripts --pack-destination /tmp/pdd-pack-check
  ```
  Extract the tarball into a fresh directory and test `bin/pdd.mjs` with `PDD_NATIVE_BIN="$PWD/target/debug/pdd"`.
- **Self-contained package scope:** Keep source and package artifacts free of hosted services, private dependencies, operational fixtures, and credentials.
- **Tooling test isolation:** Node tests in `test/*.test.mjs` isolate `HOME` and network state via `test/helpers/test-home.mjs`. Run a single test file with:
  ```sh
  node --import ./test/helpers/test-home.mjs --import ./test/helpers/test-net-guard.mjs --test test/<file>.test.mjs
  ```

</details>

---

## License

Contributions to PDD are licensed under the [MIT license](LICENSE).
