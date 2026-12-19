# Route warm sessions to real code with safe fallback

As a developer running an interactive PDD session across a warm repository, I want verified units to run in local code with zero AI calls while edited or opted-out units fall back to the hosted interpreter, so that warm turns stay fast without risking stale answers or duplicate effects.

## Acceptance criteria

1. **all-surfaces-enable-real-code** Interactive shell (`try-shell`), UI server (`try-serve`), and MCP (`mcp`) sessions — along with `try-call`, `try-page`, and `check` — enable real-code routing by default with reason "enabled" when no opt-out flag is set.
2. **escape-hatches-force-interpreter** Passing `--no-jit`, passing `--interpreter-only`, running two-target parity (`--target both` with reason "target-both-parity"), or turning off server JIT ("server-jit-disabled") disables real-code routing and forces the hosted interpreter.
3. **warm-hanoi-shell-zero-ai-calls** A warm `hanoi` interactive shell runs a legal move (`A` to `C`) as real code with 0 AI calls while advancing the board and revision from 0 to 1, and keeps the board and revision at 1 when an illegal move (`hanoi move B C`) returns a domain error.
4. **mid-session-prompt-edit-isolates-fallback** Editing the `payments` prompt mid-session switches only `payments` to the hosted interpreter with reason "prompt-changed" and 1 AI call while sibling `orders` continues on real code with 0 AI calls.
5. **mixed-world-continuity-and-effect-safety** Alternating real-code and hosted-interpreter turns keeps one shared world and monotonic revision from 1 to 2, while an unknown timeout after a side effect started fails closed with "uncertain-effect", leaves the world and revision at 2, and forbids both retry and fallback.
6. **accounting-separates-real-code-from-token-cache** The session summary reports exact total turns (5), real-code turns (2), hosted-interpreter turns (3), AI calls spent (3), AI calls saved (2), and sorted unique fallback reasons ("code-unverified", "prompt-changed"), while keeping provider cached-token percentage (95) strictly separate from AI calls saved.

## Rules to check

- Two-target parity runs never validate local code against local code. Forbidden: enabling real-code routing when `--target both` is active.
- Uncertain side effects never replay or silently change routes. Forbidden: retrying, falling back, or mutating the world after an unknown outcome with a started side effect.
- Provider prompt caching never counts as zero-AI local execution. Forbidden: adding provider cached-token percentage to AI calls saved.
