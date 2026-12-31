# Ports, CLI boundaries, and native code

Read when a module touches outside effects, exposes a CLI, wraps native-only OS or hardware behavior, or adopts existing code. Start with [Prompting](prompting.md).

## External effects

Declare outside dependencies — databases, filesystems, HTTP/RPC services, clocks, randomness, IDs, queues, subprocesses, or sensors — as inputs or `<port>.<op>` operations under `## External ports`, listed in the calling operation's `Calls` cell. Implement real bindings in a native adapter and simulate ports in Prompt Space via [Story harnesses](story-harnesses.md). Non-behavioral logs, metrics, and traces need no mock unless part of the public contract.

For example, an order handler calls `stock.get`, `stock.put`, and `audit.emit`; its prompt defines reply, stock change, and audit event, while a transport adapter owns sockets or framing ([API example](story-harnesses.md#api-example)).

## Checkable CLIs

Title the prompt `# <cmd>` (avoiding colliding tools like `pdd`, `node`, `gh`, `git`). Put `` Entry: `main({ argv, stdin? })` `` below `## Commands` and above the table. Return `{ exit_code, stdout, stderr }`, end output lines with `\n`, and avoid exit `125`.

`main({ argv, stdin? })` and `{ exit_code, stdout, stderr }` are Prompt-Space protocol in every language; the real binary keeps its native entry point (`fn main`, `func main`, `static void main`, `@main`, `int main`, etc.) and is verified natively ([Verification §3](verification.md#3-native-test-strategy-by-work-kind)).

Write the Story using the real CLI command and drive `main` with `argv` in Prompt Space. Probe headlessly with `pdd prompts/<cmd>.prompt.md --call main --input '{"argv":[...]}' --json` or `pdd prompts/<cmd>.prompt.md -- <args...>` ([CLI example](story-harnesses.md#cli-example)).

## Native-only adapters

Use YAML frontmatter (`kind: native-only` and `reason:` naming the effect) for physical, OS, or runtime mechanics simulated ports cannot reproduce: live sockets/TLS, fsync and crash durability, OS signals, subprocess TTYs, hardware registers/sensors, native UI toolkits, or native cryptography. Adapters carry zero Stories.

**Decision twin principle:** keep behavioral decisions in a checkable domain prompt and give every native-only boundary rule a deterministic decision twin — for example, "stores no plaintext" (unchanged `world`), "outbound-only" (`["calls", "<inbound_port>", "=", 0]`), or "keeps credentials out of payloads" (`not_contains` on a synthetic sentinel). Prompt Space proves the decision twin; real-host checks prove the mechanism. Link the domain prompt from the adapter ([Prompting §3](prompting.md#3-dependency-declarations-and-kind-native-only)).

For headerless artifacts (manifests, unit files, linker scripts, dotfiles), declare exact repo-relative paths via frontmatter `owns:` (single path or list; preferred for dotfiles or uncommon extensions), an `` Own `path` `` line, or a relative link. Reserve `## Dependencies` for prompts and contracts.

Use the standard layout and domain headings so the adapter can be built from its prompt alone:

1. Walk through one real run with exact commands, wire formats, DDL/SQL, paths, locking, and timings, then state rules the run does not show.
2. Add one failure table: `What goes wrong | What the person or caller sees | What the adapter does next`.
3. End with numbered real-machine checks naming what to run and what it must show ([Verification §3](verification.md#3-native-test-strategy-by-work-kind)).

## Brownfield adoption

Adopt a cohesive module (at most 3 ports, no direct ORM/SDK singletons), extract a pure decision core into a prompt-owned file, or apply a surgical test-first fix. Keep 100% ownership on adopted files and leave unrelated files untouched. Hybrid PRs may pair prompt-owned modules with small natively verified edits to unowned wiring, routes, adapters, or migrations. Preserve [replacement semantics](prompting.md#4-behavioral-preservation-and-numerical-meaning) and follow [brownfield guardrails](review.md#5-brownfield-convergence-guardrails).
