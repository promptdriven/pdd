# Ports, CLI boundaries, and native code

Read this guide when a module touches outside effects, exposes a CLI, or adopts part of an existing codebase. Start with the [prompt layout and ownership rules](prompting.md).

## External effects

Declare effects such as a database, filesystem, HTTP service, clock, random values, IDs, and subprocesses as inputs or `<port>.<op>` operations under `## External ports`. List which operation calls them in its `Calls` cell. Provide native bindings in an adapter and use the [Story harness](story-harnesses.md) to mock ports in Prompt Space. Non-behavioral logs, metrics, and traces need no mock unless their output is part of the user contract.

For example, a reservation handler uses `stock.get`, `stock.put`, and `audit.emit`. Its prompt states the response, stock change, and audit effect. The HTTP socket wrapper owns transport. Exercise the handler directly with the [API scenario](story-harnesses.md#api-example).

## Checkable CLIs

Use `# <cmd>`, avoiding `pdd`, `node`, `gh`, and `git` for the command name. Put `` Entry: `main({ argv, stdin? })` `` below `## Commands` and above the table. Return `{ exit_code, stdout, stderr }`, end output lines with `\n`, and never use exit `125`. Use the real command in the Story and drive `main` with `argv` in Prompt Space. The [CLI example](story-harnesses.md#cli-example) checks output, exit status, and writes.

## Native-only adapters

Use YAML frontmatter for physical or OS effects that bound ports cannot reproduce, such as live sockets, fsync, OS signals, subprocess TTYs, or native cryptography. Set `kind: native-only` and a `reason:` that names the effect. An adapter has zero Stories. Put behavioral decisions in a checkable domain prompt and link it from the adapter, following the [dependency rules](prompting.md#3-dependency-declarations-and-kind-native-only).

For repository artifacts without code headers, declare actual paths in `owns:` (a single path or YAML list, checked strictly even for invalid paths), an `` Own `path` `` body line, or a relative Markdown link to the artifact. Use exact case. On `Own` prose lines, lint strips `#fragment` suffixes (skipping `#fragment` spans whose prefix has neither `/` nor `.`, such as `Server#start()`), skips URI schemes (`https://...`, `file:/...`, `mailto:...`), `/...`, `../...`, and `..` traversals cancelling non-indexed punctuated segments, normalizes repo-relative paths, and checks visible artifacts regardless of case plus non-indexed spans whose segments avoid whitespace and shell/URL/glob punctuation (except existing indexed directory prefixes such as `app/@modal/` or `src/R&D/`, or `+`/`@` beneath an existing indexed ancestor directory, so deleted files or removed subfolders like `app/@modal/page.tsx`, `src/routes/about/+page.svelte`, `assets/icons/logo@2x.png`, and `src/@types/global.d.ts` still warn while unindexed `@scope/provider`, `image/svg+xml`, or `!src/provider.py` stays skipped) that are repo-relative paths (`src/file.rs`, `./file.custom`) or bare root filenames (not starting with `.`) with recognized lowercase extensions or manifest prefixes (`Dockerfile.`, `Caddyfile.`, `Containerfile.`, `Makefile.`), while skipping leading-dot extension literals (`.prompt.md`, `.ui.svg`), versions, non-matching hostnames (`https://docs.rs` if a TLD matches an extension), and dotted symbols whose suffix is uppercase or not a recognized lowercase extension (`threading.Lock`, `pkg.JSON`, `socket.socket`); use `./` or frontmatter `owns:` for missing root dotfiles or files with uncommon extensions. Reserve dependency links for the prompts and contracts the module uses. Bare output paths in tables and generated URLs do not declare ownership.

Keep the same page and plain domain headings. Give enough detail to build the adapter from its prompt alone.

1. Follow one person through a real run using actual commands, times, and IDs. Give exact wire formats, DDL or SQL, files, locking, and timings where each matters and explain what it is for. Add rules the run does not show.
2. Use one failure table with `What goes wrong | What the person or caller sees | What the adapter does next`.
3. Finish with a short numbered list of real-machine checks that names what to run and what it must show. Use the actual boundary. [Native verification](verification.md#3-native-test-strategy-by-work-kind)

## Brownfield adoption

Adopt a clean module with at most 3 ports and no direct ORM or SDK singletons, extract a pure decision core into its own prompt-owned file, or make a surgical code fix with a failing-first test. Keep 100% ownership for each adopted code file and leave unrelated files in place.

A hybrid PR can combine prompt-owned modules with small edits to unowned wiring, routes, ORM adapters, or migrations. Verify the unowned changes natively. Preserve the intended [replacement semantics](prompting.md#4-behavioral-preservation-and-numerical-meaning) and apply the [brownfield review rules](review.md#5-brownfield-convergence-guardrails) when auditing an existing codebase.
