# Code Space: implementation, ownership, and verification

Read this guide only when the person explicitly asks to write code, or when fixing a code bug whose prompt is already right. Prompts remain the source of truth. Put prompts and code in one PR unless the person asks to review prompts first.

## 1. 100% Ownership and top-of-file headers

A prompt owns 100% of each source file it generates. Put the sole ownership header in the first 4 KiB (after any shebang, directive, build tag, or license), followed by a blank line:

- JS, TS, Go, Rust, C, C++, Java, Swift, Kotlin: `// Prompt: prompts/<name>.prompt.md`
- CSS: `/* Prompt: prompts/<name>.prompt.md */`
- Python, shell, Ruby, YAML, TOML, systemd units: `# Prompt: prompts/<name>.prompt.md`
- HTML, XML, Markdown: `<!-- Prompt: prompts/<name>.prompt.md -->` · JSX/MDX: `{/* Prompt: prompts/<name>.prompt.md */}`

Keep tests (`test/`, `tests/`, `*.test.*`), fixtures, data files, lockfiles, manifests, CI configs, and docs unowned by code headers.

## 2. Native-only adapters (`kind: native-only`)

Use YAML frontmatter (`kind: native-only` and `reason:` naming the physical effect) only for OS/hardware boundaries bound ports cannot fake (live sockets, `fsync`, OS signals, subprocess TTYs, native crypto). Adapters have zero Stories; keep decisions in a checkable domain prompt linked under `## Dependencies`. Declare unheadered owned files via `owns:`. Include one real run, a failure table (`What goes wrong | Caller sees | Adapter does next`), and real-host checks.

## 3. Existing repositories (brownfield)

Adopt a clean module (`<= 3` ports, no hidden singletons), extract a pure decision core into a prompt-owned file, or apply a surgical test-first fix. Preserve observable behavior, domains, units, defaults, ordering, ties, and errors. Hybrid PRs may include small edits to unowned wiring, routes, or migrations; verify natively.

## 4. Native verification and `pdd prove`

Prompt tests (`pdd test`) prove the prompt. Code Space proves the **real user surface** in the repo's native test runner (real CLI binary, HTTP server/handler, browser flow, real DB/OS boundary — not mocked-only stubs):

- **Features:** Map every approved Story criterion 1:1 to native tests, including refusals and unchanged-state checks.
- **Bug fixes (red -> green):** Write a failing test first against unpatched code, record `Defect:` and `Not caught because:`, fix the root cause, and verify pass (or `pdd prove contrast --base REF --test CMD --expect TEXT`).
- **Invariants & property checks:** Add property or seeded-fuzz tests directly against production code for parsers, math/money, state machines, auth/permissions, or concurrency.
- **Feature Map (`pdd.json`) & exit check:** Keep `verify.test` and `verify.checks[]` (`id`, `name`, `when`, `run`, `needs`) current. Run `pdd lint --diff`, native tests, and `pdd prove` (ask before personal credentials or paid services).
- **Deliberate-break check & review:** On non-trivial changes, temporarily flip 1–3 logic conditions in production code, verify at least one test fails, revert, and re-run green. Run a blind read-only review ([Review](review.md)) with clean paths and zero builder chat. Report gaps under `Not proved: <item> (<reason>)`.
