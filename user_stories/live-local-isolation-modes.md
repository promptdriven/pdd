# Isolate untrusted repos, native Windows, and coding agents

As a developer evaluating untrusted repositories or running coding agents across macOS, Linux, and Windows, I want VM isolation, native Windows sandboxing, and whole-agent sandboxing to fail closed when unavailable, so that untrusted code never escapes to my host.

## Acceptance criteria

1. **vm-mode-explicit-and-untrusted** `--sandbox vm` or an `untrusted` repo prepares and runs in VM isolation (`sandbox_mode: "vm"`), reporting "Proved" and exit 0 when the VM backend returns `mode: "vm"` and the check passes.
2. **vm-fails-closed-no-downgrade** When `--sandbox vm` is requested or a repo is `untrusted` and the VM backend is unavailable, fails self-test, or attempts to downgrade to OS mode, PDD never runs in OS sandbox: it prints "Blocked by VM sandbox. Run pdd doctor.", starts zero checks, reports "Not proved", and exits 3; explicitly passing `--sandbox os` on an `untrusted` repo exits 2 before preparation.
3. **native-windows-sandbox** On native Windows, a ready AppContainer sandbox passes live checks with "Proved" and exit 0, while an unavailable or failing Windows sandbox prints "Blocked by sandbox. Run pdd doctor.", starts zero checks, and exits 3.
4. **whole-agent-sandbox** `--agent-sandbox` wraps the coding agent inside PDD's sandbox (`agent_sandbox: true`), reporting "Proved" and exit 0 when passing and failing closed with "Blocked by sandbox. Run pdd doctor." and exit 3 when unavailable.
5. **agent-sandbox-forbids-unsafe** Combining `--agent-sandbox` with `--unsafe-no-sandbox`, or passing an invalid `--sandbox` value, exits 2 before starting any sandbox.
