# Debugging Prompt-Space and long-running failures

When a multi-step prompt run, interactive UI preview, or long-running test fails, inspect state and step through execution with the debugger instead of adding print-style instrumentation and re-running the whole app from step 1.

## 1. Choose the right debugging surface

| Failure kind | First tool to use | Why |
|---|---|---|
| Saved prompt-graph trace (`graph-trace.jsonl`) | `prompt-runtime debug` (or `prompt-runtime program debug`) | Steps frames, hits node breakpoints, and inspects inputs/results/world with **0 AI calls**. |
| Live Prompt Interpreter session (Web UI, CLI, or Routes) | Sim API (`/s/<token>/api/sim/*`) + docked DevTools, `POST /s/<token>/api/undo`, or `pdd mcp` (`try_state`, `try_observe`, `try_run`) | Sets action/prompt breakpoints and `app.*`/`screen.*` watchpoints, diffs before/after state, and rolls back screens without restarting. |
| Late step fails in a multi-step scenario (`prompt-runtime run`) | `--save-prompt-checkpoints` + `--resume-from DIR --resume-step N` | Reuses saved steps `1..N-1` and re-runs only the failing suffix `N..end` (debug evidence only). |
| Interactive CLI exploration with rollback | `prompt-runtime program session` (`:undo`, `:save PATH`) | Tests commands step by step and undoes bad transitions without restarting from an empty world. |
| Hosted `pdd test` failure or interrupted run | `pdd test --read --details` | Reads full failure diagnostics and step diffs without spending new AI calls (honor the two-strike stop rule in [SKILL.md](../SKILL.md)). |
| Long-running native code-space test | Native language debugger (`node --inspect-brk`, `pytest --pdb`, `dlv`, `rust-lldb`) | Inspects live memory/variables at the failing frame instead of repeating multi-minute edit-print-rerun loops. |

## 2. Step saved prompt traces with zero AI calls (`prompt-runtime debug`)

Replay any saved `graph-trace.jsonl` (and optional adjacent `graph-state.json`) directly from the terminal with zero evaluator, provider, or resource calls:

```bash
# Jump to a node breakpoint and inspect recorded input, result, and world
prompt-runtime debug \
  --trace /path/to/evidence/graph-trace.jsonl \
  --mode into \
  --steps 20 \
  --breakpoint prompts/orders.prompt.md--op-submit--hex-7375626d6974 \
  --inspect frame_input \
  --inspect result \
  --inspect world
```

- **Flags:**
  - `--trace PATH` *(required)*: path to `graph-trace.jsonl`. If a matching sibling `graph-state.json` exists, the debugger verifies `run_id`, `sequence`, and `trace_head_sha256` before reading final-state fields.
  - `--mode into|over` *(default `into`)*: `into` advances to the next transition at any call depth; `over` skips deeper child frames until the current frame resumes or finishes.
  - `--steps N` *(integer `>= 1`, default `1`)*: maximum transitions to advance; stops early without error at trace end.
  - `--breakpoint NODE_ID` *(repeatable)*: jumps directly to the next candidate transition matching any listed `node_id` (unknown node IDs return a typed `unknown-breakpoint` refusal).
  - `--inspect FIELD` *(repeatable)*: `frame_input`, `pending_call`, `result`, or `world`.
- **Reading the JSON output:** prints one JSON line (`verdict`, `run_id`, `visited`, `current`, `inspected`). Each inspected value carries provenance (`source`: `"trace"`, `"final-state+trace-digest"`, or `"final-state"`, plus `as_of_sequence` and optional `temporal_scope`). A missing or non-final field records `{"refusal": {"code": ...}}` under that single key without failing the rest of the command.
- `prompt-runtime program debug` exposes the exact same command under the `program` command group.

## 3. Live Prompt Interpreter debugging (Sim API & DevTools)

Start a live preview with `pdd <STORY|PROMPT.md> --no-open --no-wait` (or `pdd mcp` `try_open` / `try_state` / `try_observe` / `try_run`). Keep `/s/<token>/` private — never paste preview URLs or session tokens into files, PRs, issues, logs, or shared channels.

Every live preview exposes a docked DevTools panel and the `/s/<token>/api/sim/*` JSON API on process `proc-main`:

### Breakpoints and watchpoints

Manage breakpoints with `GET`, `POST`, `PATCH`, and `DELETE` on `/s/<token>/api/sim/processes/proc-main/breakpoints` (up to `200` per session):

| `kind` | `target` example | Behavior |
|---|---|---|
| `action` | `action:<pub_id>` or repeatable action target | Pauses before dispatching a matching queued/paused action (one-shot instance targets expire once the row leaves `queued`/`paused_breakpoint`). |
| `prompt_entry` | `prompts/cart.prompt.md` | Enforced pause when execution enters that prompt file. |
| `watchpoint` | `screen.display`, `app.balance`, or `<key>` | Evaluated after each action (including `api/tick`); records a watchpoint hit and sets `pause_next_action` when the watched key changes. |
| `prompt_exit`, `prompt_exit_before`, `prompt_exit_after`, `semantic` | Prompt path or plain-English condition | Saved as `status: "stored"` markers for inspection and UI tracking (not enforced as pre-dispatch pause gates). |

```bash
# Set a watchpoint on app state and a prompt-entry breakpoint (keep $TRY_BASE private)
curl -fsS -X POST "$TRY_BASE/api/sim/processes/proc-main/breakpoints" \
  -H 'Content-Type: application/json' \
  -d '{"kind":"watchpoint","target":"app.balance"}'

curl -fsS -X POST "$TRY_BASE/api/sim/processes/proc-main/breakpoints" \
  -H 'Content-Type: application/json' \
  -d '{"kind":"prompt_entry","target":"prompts/checkout.prompt.md"}'
```

### Execution control, stepping, and queue surgery

- **Pause before every action & adjust snapshot window:**
  `PATCH /s/<token>/api/sim/processes/proc-main/settings` with `{"pause_before_every_action": true, "heap_window_k": 16}` (`heap_window_k` keeps full before/after snapshots for the last `1..200` actions; default `8`).
- **Step, continue, skip, or stop:**
  `POST /s/<token>/api/sim/processes/proc-main/control` with `{"command": "continue" | "step" | "skip" | "stop"}`.
  - `step`: execute the paused action and pause again before the next action.
  - `skip`: drop the currently paused action without spending AI calls (`paused_breakpoint` state only).
  - `stop`: cancel an active, blocked, or paused action.
- **Remove queued actions before dispatch (`0` AI calls):**
  `DELETE /s/<token>/api/sim/actions/<action_id>` (or `POST .../actions/<action_id>/remove`). Stop a single running action with `POST .../actions/<action_id>/stop`.

### Live State Inspector, Timeline, and Prompts (`0` AI calls)

- `GET /s/<token>/api/sim/processes/proc-main/actions/<action_id>/inspector`: returns exact before/after `world` and `screen` state diffs (from `web_observations`, including `api/tick` updates) and `step_output` for the last `heap_window_k` actions.
- `GET /s/<token>/api/sim/processes/proc-main/timeline`: chronological execution and watchpoint event feed.
- `GET /s/<token>/api/sim/processes/proc-main/prompts`: read-only list of repo `.prompt.md` files with operations and active breakpoint flags.
- `GET /s/<token>/api/sim/actions`, `GET /s/<token>/api/sim/tools`, `GET /s/<token>/api/sim/processes/proc-main/stats`: inspect activity queue, available Web UI / CLI / Routes doors, and call/budget stats.

### Screen snapshot and rollback (`undo` instead of restarting)

- **Roll back the last action atomically:** `POST /s/<token>/api/undo` restores both the previous application `world` and the synchronized screen blueprint map (`_screen_blueprints_by_shell`) without restarting the session. Retry a different click, route, or payload directly from the rolled-back screen.
- **Close the UI page cleanly (`0` AI calls):** `POST /s/<token>/api/app/close` closes the active Web UI page while keeping the session alive.
- **Replay a saved interactive session:** use `prompt-runtime program session --repository . --evidence-dir <OUTSIDE_DIR> --cap N` with `:undo`, `:save <PATH>`, `:help`, and `:quit`, and replay saved sessions with `prompt-runtime program replay-session --repository . --saved <PATH> --evidence-dir <OUTSIDE_DIR> --cap N`.
- **Approval rule:** Never call `POST /s/<token>/api/sim/actions/<id>/save-as-test` or `pdd mcp` `try_save_case` to invent expected values without the person's explicit request.

## 4. Resume multi-step runs from the first changed step

When step `9` of a `10`-step simulated scenario fails during `prompt-runtime run`, save checkpoints once and resume only the suffix instead of paying for steps `1..8` on every retry:

```bash
# 1. Capture private per-step checkpoints outside the repository
prompt-runtime run \
  --repository . \
  --scenario tests/checkout.json \
  --evidence-dir /tmp/pdd-debug-ev1 \
  --report /tmp/pdd-debug-r1.json \
  --save-prompt-checkpoints

# 2. After fixing step 9 in the scenario, resume from step 9 (reuses steps 1..8)
prompt-runtime run \
  --repository . \
  --scenario tests/checkout.json \
  --evidence-dir /tmp/pdd-debug-ev2 \
  --report /tmp/pdd-debug-r2.json \
  --resume-from /tmp/pdd-debug-ev1 \
  --resume-step 9
```

- **Eligibility and boundaries:**
  - Requires simulated resources, `samples=1`, and non-acceptance mode (`--acceptance` refuses).
  - Always writes to a fresh `--evidence-dir` and `--report` outside both the repository and the source evidence directory.
  - Marks the output `evidence_kind="resumed-debug"` (`fresh_samples=0`). Resumed runs are for fast debugging only — run a normal fresh `pdd test` after fixing the defect to produce valid acceptance evidence.
  - **When a fresh run is required:** Editing a `.prompt.md` file, interface, model, or earlier scenario prefix invalidates checkpoint reuse (fail-closed refusal before dispatch). After editing prompts, start a fresh preview (`pdd <STORY|PROMPT.md> --new`) or run `pdd test`.

## 5. Code-space debuggers for long-running tests

For fast unit tests (`< 10s`), normal Red→Green TDD is already quick. For slow integration, E2E, or stateful native tests (`> 30s` setup or replay), attach the native debugger at the failing step rather than editing code to print logs and re-running repeatedly:

- **Node.js:** `node --inspect-brk --test test/<file>.test.mjs`
- **Python:** `pytest --pdb -k <case>` or `python3 -m pdb ...`
- **Go:** `dlv test ./pkg/... -- -test.run TestName`
- **Rust:** `rust-lldb` / `rust-gdb` on the compiled test binary (`cargo test --no-run`)

Remove any temporary breakpoints or scratch files outside the repo before running `pdd prove`.
