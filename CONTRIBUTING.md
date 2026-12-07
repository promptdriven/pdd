# Contributing to PDD

Thank you for helping. Small changes are welcome: a typo fix, a clearer sentence, or a test that catches a bug.

Not sure where to start? Ask on [Discord](https://discord.gg/Yp4RTh8bG7) or open an [issue](https://github.com/promptdriven/pdd/issues).

## Set up in 2 minutes

You need **Node.js 22.16** or newer (**22.20+** for Autopilot) and Git. There is no build step, and the only runtime dependency is `@promptdriven/runtime-client`.

```sh
git clone --depth 1 https://github.com/promptdriven/pdd.git
cd pdd
npm ci --ignore-scripts
node bin/pdd.mjs --help
```

*Need full Git history? Run `git fetch --unshallow`.*

## Make a change

1. **Create a topic branch** off `main`.
2. **Change the prompt first.** Most files in `src/` are owned by a prompt in `prompts/`. Check ownership with `node bin/pdd.mjs owner src/FILE.mjs`. Update the prompt before changing code. Before writing or editing a prompt or Story, read the full [Prompting guide](skills/pdd/references/prompting.md) (and [Story guide](skills/pdd/references/stories.md) for Stories). Do not create a second set of prompt rules.
3. **Change non-product files directly.** Docs, tests, and config have no owning prompt.
4. **Add a test** when behavior changes. Take expected values from the prompt and Story — never copy what the code prints.
5. **Run the checks.**

## Run tests and checks

Run one focused test file:

```sh
node --import ./test/helpers/test-home.mjs --import ./test/helpers/test-net-guard.mjs --test test/cli.test.mjs
```

Run the full suite, architecture check, and CLI docs check:

```sh
npm test
npm run check:arch
cargo test -p pdd-cli --test docs
```

`npm test` is 100% offline — it needs no account, no live service, and no AI calls.

## Open a pull request

Open your PR against `main` and include:

- Why you made the change and which behavior changes.
- Exact test commands you ran and their real results.
- Anything not proved yet.
- `Closes #N` for each issue the PR finishes (use `Refs #N` if more work remains).

Keep changes small, and keep prompts, tests, and code in the same PR. Never commit credentials, private logs, or reports. A merge requires review and a green `npm test`.

## Changing docs

- Docs describe `pdd` as it works today — history and change notes go in GitHub release notes (`cargo test -p pdd-cli --test docs` enforces this).
- Command tables in `docs/cli.md` are generated. After editing `crates/pdd-cli/src/catalog/routes.rs`, run `PDD_WRITE_CLI_DOCS=1 cargo test -p pdd-cli --test docs`.
- When adding a new page under `docs/`, also add it to `docs/index.md` and to `"files"` in `package.json`.

## License

Contributions are under the [MIT license](LICENSE). Keep applicable notices.

## Details for maintainers

<details>
<summary><b>Review rules</b></summary>

Show what changed after feedback, including any unresolved point. A proposed contract requires the person's actual decision before treating it as accepted. Report drafted expectations, executed tests, and manual observations separately. A passing example is not proof about other projects; ordinary tests are not formal verification.

Prepare a PR with the reason for the change, the behavior affected, actual test commands/results, and remaining limits. Publish or merge only through the authorized repository workflow. Review and a green public full suite are required before publication of public source. Keep operational reports, private logs, and credentials outside the tree.

Explain the useful outcome in a Story and author expected cases from that contract rather than copying the implementation's answer. Choose a [workflow or recipe](docs/workflows.md) when helpful.

</details>

<details>
<summary><b>Package checks</b></summary>

Keep skill files concise and run `npm test` (including `test/skills.test.mjs` and `test/cli.test.mjs`) to verify skill frontmatter, canonical guide parity, and packed package contents. The test suite is the authoritative source for current skill structure and packaging rules.

Documentation and packaging changes must preserve a complete skill bundle so canonical guides, skill entrypoints, references, recipes, and example links resolve from a clean extracted package. To inspect a package without installing globally:

```sh
mkdir -p /tmp/pdd-pack-check
npm pack --ignore-scripts --pack-destination /tmp/pdd-pack-check
```

Use a fresh temporary directory if that destination already contains prior artifacts. Extract the returned archive into another clean directory, run its local CLI, and inspect its files. Do not publish to npm or change a global `pdd` to test packaging.

</details>

<details>
<summary><b>Scope of the package</b></summary>

Keep the package self-contained, with no hosted services, private dependencies, operational fixtures, or credentials in source or package artifacts. An optional proposal for a future capability is not an implemented public command.

</details>

<details>
<summary><b>Test homes</b></summary>

Tests that use default home paths load `test/helpers/test-home.mjs` before production modules, either in the entrypoint or through a shared fixture. It gives each test process a private temporary HOME and clears inherited state and agent config directory overrides. Explicit fixture homes still select their own default state paths. It also clears inherited `PDD_SUITE_QUEUE`, `PDD_VM_SUITE_LOCK`, and `SUITE` before test code runs so tests can set their own fixture queue selectors. The assigned `PDD_CHECK_CPUS` hint stays available. Import the helper first when adding a test without a shared fixture. `npm test` also preloads it alongside `test/helpers/test-net-guard.mjs`. The owning process removes its temporary home on exit. OS account-home lookup requires an injected `userInfo` fake; an un-injected lookup fails the process with `PDD_TEST_ACCOUNT_HOME`, even if the caller catches the error.

The runtime workspace fixture uses `f.env.HOME` for its private home. It leaves `<parent>/home` available for tests that need a separate consumer home.

Run a focused file with `node --import ./test/helpers/test-home.mjs --import ./test/helpers/test-net-guard.mjs --test test/<file>.test.mjs`. The home isolation regression uses synthetic caller folders and the existing GitHub and interpreter fakes. It needs no account or live service.

</details>

<details>
<summary><b>Subprocess tests with large output</b></summary>

The offline native-launch and subprocess transport tests exercise responses larger than 64 KiB, including nonzero exits. Simulated child programs set `process.exitCode` and let buffered stdout/stderr drain before exit. The parent reads complete replies before parsing JSON; keep the full arguments, full-access flags, and exit-status assertions. These tests make no model calls.

</details>

For repository structural maintenance, see `docs/refactor-runbook.md` in the source repository.
