# Contributing to PDD

Thank you for helping. Small changes are welcome: a typo fix, a clearer sentence, or a test that catches a bug.

Not sure where to start? Ask on [Discord](https://discord.gg/Yp4RTh8bG7) or open an [issue](https://github.com/promptdriven/pdd/issues).

## Prerequisites and setup

PDD is an 11-crate Rust workspace (`crates/pdd-*`) paired with a thin Node.js npm launcher (`bin/`), the Client JIT and runtime runner host (`runtime-jit/`), and two bundled skills (`skills/pdd/` and `skills/autopilot/`).

You need:

- **Rust** pinned in [`rust-toolchain.toml`](rust-toolchain.toml) (`1.100.0`, with `clippy` and `rustfmt`)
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

1. **Create a topic branch** off `main`.
2. **Change the prompt first.** Check ownership with `pdd owner <path>`. Update the owning `.prompt.md` before changing product code. Before writing or editing a prompt or Story, read the full [Prompting guide](skills/pdd/references/prompting.md) (and [Story guide](skills/pdd/references/stories.md) for Stories). Do not create a second set of prompt rules.
3. **Refresh prompt cards.** Whenever you change a prompt's `Inputs, outputs & dependencies` table, run `./target/debug/pdd draw` and verify with `./target/debug/pdd draw --check`.
4. **Change non-product files directly.** Docs, tests, CI workflows, and lockfiles have no owning prompt.
5. **Add a test** when behavior changes. Take expected values from the prompt and Story — never copy what the code prints. Use Rust tests for CLI behavior and Node tests for launcher and tooling behavior.
6. **Run the checks.**

## Run tests and checks

Run one focused Rust test target:

```sh
cargo test --locked -p pdd-cli --test cli_dispatch
```

Run the full workspace test suite, Node tooling tests, formatting, clippy, prompt checks, and docs check:

```sh
cargo test --locked --workspace
npm run test:tooling
npm test
cargo fmt --all --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked -p pdd-cli --test docs
./target/debug/pdd draw --check
./target/debug/pdd lint
```

`npm test` runs `cargo test --locked --workspace && npm run test:tooling`. It is 100% offline — it needs no account, no live service, and no AI calls.

## Open a pull request

Open your PR against `main` and include:

- Why you made the change and which behavior changes.
- Exact test commands you ran and their real results.
- Anything not proved yet (`Not proved:`).
- `Closes #N` for each issue the PR finishes (use `Refs #N` if more work remains).

Keep changes small, and keep prompts, `.prompt.svg` cards, tests, and code in the same PR. Never commit credentials, private logs, or reports. A merge requires review and a green `npm test`.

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
