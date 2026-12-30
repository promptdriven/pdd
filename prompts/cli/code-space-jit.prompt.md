# Code-Space JIT freshness and local execution

PDD checks what changed before it lets a workspace run local code.

A clone can carry unsafe commands. A handwritten edit can also turn a passing example into a bug. Neither should silently change what the team approves.

**In short**
- Saving, opening, resuming or calling a unit checks its prompt and its implementation.
- Two hashes and a local receipt let verified sessions run with 0 AI calls.
- Conflicting edits stay intact. A development run never proves the prompt.

![Inputs, outputs and dependencies of cli/code-space-jit](../../.pdd/cards/cli/code-space-jit.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `classify_code_unit_freshness` | `{ baseline?: Snapshot, current: Snapshot, receipt?, interpret_only?, declared_unowned?, new_prompt?, private_newer? }` | `{ state, route, reason, reverse, rebuild, adopt }` | — | — |
| `workspace_trust` | `{ workspace, commands: text[], local?, team_record?, built_here?, approve?, stories_passed?, env?: text[], ambient?, dotenv? }` | `{ local, ask, route, mint, ai_calls?, environment, database }` | — | — |
| `plan_execute_real_dispatch` | `{ states: text[], kind, build?, start, warm, shell?, language?, door_check? }` | `{ execute, commands, fast_path, ai_calls?, network, server_flag, lifetime?, transport?, restart_on?, probe?, hooks?, protocol?, pool?, plugin, invoked?, actions?, transaction?, setup_sent?, clock?, resource?, declared_error?, recorded?, persistent_process?, reason? }` | — | — |
| `reconcile_edit` | `{ prior, event, code?, prompt?, removed?, dependency_changed?, private_newer?, incomplete?, bound?, granted?, auto_generate?, hold?, worker_code?, origin?, observed?, cart?, approved_premium? }` | `{ snapshot, route, proof, invalidated, cancel_build, jobs, writes, adopted, reason, failure?, proposal? }` | — | — |

- Snapshot contains `{ prompt?: text, contract?: text, code?: text, callee_body?: text, inputs?: map<path,text> }`.
- Local trust contains `{ workspace, commands, asked, trusted, receipt }`. Environment maps contain text values.
- Door check contains `{ id: int, reply_id: int or text, stderr?, setup?: { modules?, file?, export?, params?: text[], imports?, substitutions?, file_hashes?, fixed_time?, record?: bool }, setup_ack?, invoke?, invoke_error?: { code, declared?: bool }, caller_caught?: bool, actions?: text[], resource?, allowed_resources?, local_test_mode?: bool, statement?, sql?, sql_kind?, params?, fixed_time?, record?: bool, timed_out?: bool, steps?: int, failed? }`.
- Edit history (`prior` and returned `snapshot`) contains `{ unit, callers: text[], code, prompt, state, phase, regular?: int, charges: int }`. Revisions are text. Example prices are integer cents.

## Dependencies

- [Team verification evidence](../../contracts/verification-records.md#verificationrecord)

</details>

## Dana tries a cart change

Dana opens a project she built with PDD. The cart and checkout both match her local receipts. She runs `pdd .` and gets a regular cart total of `1000` cents without a network call. She saves a refactor. PDD immediately shows pending verification for the cart and invalidates checkout's dependent proof. Her unrelated profile module stays ready.

## One decision for both directions

### `classify_code_unit_freshness`

**Prompt-JIT (#4136–#4141), reverse sync (#4264) and Code-Space JIT (#4246–#4248) use the same seven states on every change and before dispatch.**

```mermaid
flowchart TD
  A["Inspect current files"] --> B{"Safe baseline or known new unit?"}
  B -- No --> C["Explain missing evidence"]
  B -- Yes --> D{"Which side changed?"}
  D -- Both --> E["Preserve conflicting edits"]
  D -- Prompt --> F["Interpret current prompt"]
  D -- Code --> G["Invalidate and refresh"]
  D -- Neither --> H{"Local proof and permission?"}
  H -- Yes --> I["Run locally"]
  H -- No --> F
```

Reuse the per-file evidence semantics of `crates/pdd-core/src/verification_records.rs`. Compare two hashes against the last known baseline. Per-file differences identify the changed side even when several inputs moved together.

- `prompt_hash` covers the owner and referenced contracts. A caller depends on the callee's contract. An edit confined to `callee_body` changes the callee alone.
- `proof_hash` covers **all** target `inputs`, including tagged code, untagged helpers, lockfiles, configuration, Stories and their cases, toolchain, OS and verifier version. Compare paths and contents. Normalize CRLF and CR to LF in text on every OS before comparing either hash. Reject distinct paths differing only by case before matching.

Read the first applicable row. Snapshot fields represent file contents or immutable revisions. Optional flags default to `false`. A known new prompt has no prior implementation. A declared unowned target has an explicit binding and no former owner.

| Evidence | State | Route | Reason |
|---|---|---|---|
| Case collision, lost owner, previously present code gone, other required file gone, or no reliable baseline outside the two known exceptions | `missing-or-unknown` | `interpreter` when a valid prompt survives, otherwise `blocked` | `case-collision`, `missing-owner`, `missing-code`, `missing-input` or `unknown-baseline` |
| Both owner or contract and code changed, tracked edit beneath newer private code, or a competing edit during capture | `conflict` | `interpreter` | `concurrent-edit` |
| `interpret-only` marker or genuinely new prompt without code | `prompt-only` | `interpreter` | `interpret-only` or `no-code` |
| Existing declared unowned code | `declared-unowned` | `local` within grants | `bound-target` |
| Owner or referenced contract changed alone relative to owned code | `stale` | `interpreter` | `prompt-changed` |
| Owned code changed alone relative to the prompt | `unverified` | `blocked` for verified use | `code-changed` |
| Other proof inputs changed or no matching passing local receipt | `unverified` | `blocked` pending local verification | `proof-changed` or `receipt-required` |
| Both hashes match a passing local receipt | `ready` | `local` | `verified` |

Here `interpreter` means the Cloud Prompt Interpreter. Never execute stale code. Report the offending paths with the diagnostic. Only the owned-code-only row sets `reverse` to `true`. Only `stale` sets `rebuild` to `true`, meaning eligibility under #4248's frequency gate, subject to generation policy. Never compile `interpret-only` prompts. No automatic decision adopts code (`adopt` is `false`). Adoption requires an explicit request under #3255/#4141. Deletion never triggers first build or broad adoption.

## Who can start a command

### `workspace_trust`

**A teammate's passing record cannot grant permission to run a command on this machine.**

Only `pdd test` writes `.pdd/records/<stem>.json`. Treat `team_record` as team evidence alone. Read trust and passing execution receipts from local state outside Git under `~/.local/state/pdd/...`. All operations take host observations. Repository data cannot supply local decisions, grants, worker identity or verification outcomes.

For a specific workspace and exact command list, return updated `local` for the next turn. A changed workspace or changed commands discard prior permission, question and receipt. A local PDD build with its passing receipt (`built_here`) runs without asking. Otherwise:

- On first encounter ask once (`ask: true`) and remember the question. Until explicit approval, `pdd .` and `pdd mcp` stay on `interpreter`. Ignore claims of passing Stories while untrusted.
- Approval enables `local-stories`. A teammate runs fast local Stories once with `0` AI calls. Only a passing run for the exact current pair creates a new receipt (`mint: true`). Failure leaves local execution disabled.
- A valid receipt selects `local` with `0` AI calls. Subsequent calls neither ask nor mint again. Otherwise `ask` and `mint` default to `false`. Recheck both hashes and grants at use.

Prompt Space Try starts with an empty `environment`. Copy just the present ambient variables explicitly named in `pdd.json`'s `env`. Never load `.env` (`dotenv`) or inherit live credentials by default. Supply an isolated `scratch` test database. Apply these limits to child processes too.

## One executor for four boundaries

### `plan_execute_real_dispatch`

**When all required units are `ready`, Rust runs them directly with `fast_path: true`, `0` AI calls, no server flag and no network round-trip.**

Use the same executor for both JITs. A warm artifact can start a fresh session. Its inputs are the current tracker results for every required unit and the trusted target binding. Empty, missing or changed bindings cannot start a process. Reconcile disk changes before using the plan. Any other state disables the fast path. Respect each unit's route in mixed sessions, including transactional writes. A local unowned binding or pinned development permission never confers verified status.

Run `build` once per `proof_hash` and door setup when needed, for example `cargo build`, `go build`, `tsc` or `gradle assemble`. A door's build and program both find its setup in the JSON file that `PDD_DOOR_SETUP` names, because Rust and other compiled languages can swap a module only when they build. `fixed_time` and `record` alone never cause a build. A successful cold plan lists build then direct `start` in `commands`. A warm artifact skips build. Start the binary, jar or script directly. Reject `cargo run`, `go run`, `npm run` and `gradle run` as starts → `indirect-start`. A failed build stops before start. Reuse a running session process until its lifetime ends.

| v1 kind | Lifetime | Transport and behavior |
|---|---|---|
| `cli` | `turn` | Start a fresh process in a scratch directory. Send `argv` and `stdin`, collect `stdout`, `stderr` and `exit_code`. Use `pipe` for Stories and a real `tty` for `--shell`. |
| `http` | `session` | One local `http` server with a `ready` probe. Offer optional JSON hooks `["state.load","state.dump"]`. Restart between Stories and on code changes (`["story","code"]`). |
| `mcp` | `session` | One standard `JSON-RPC` process. |
| `door` | `session` | Persistent `NDJSON` through `DoorPool` with protocol `pdd.door.v2`. |

Reserve `page` for v1.1 Playwright/DOM → `reserved-page`. Reject unknown kinds → `unsupported-boundary`. Every refusal has `execute: false`, empty `commands` and no fast path. On success `execute` is `true`. For local execution `network` and `server_flag` are `false` (no hosted contact). Always return `plugin: false`. JavaScript/TypeScript (`door-v2-js.mjs`), Python (`door-v2-py.py`), Rust (`pdd_door` temporary-copy shim builder), Go (`pdd_door` Go temporary-copy shim builder), Java (`pdd-door.jar` temporary-copy shim builder), C# (`pdd_door` temporary-copy .NET builder), and C/C++ (`pdd_door` temporary-copy C/C++ shim builder) all run on this same shared `pdd.door.v2` Host, alongside future Swift and Kotlin adapters. No language-specific plugins.

Use `pdd door check` to test the binding. Ignore host stderr. Before the first `call` frame on a door process that has a setup or a fixed time (or uses a bundled JS, Python, Rust, Go, Java, C# or C/C++ door adapter: `door-v2-js.mjs`, `door-v2-py.py`, `pdd_door`, `pdd-door.jar`, `pdd_door.dll`, or `target/pdd-door-cpp/pdd_door`), the Host sends one `setup` frame carrying `{ v: "pdd.door.v2", setup }` with target `file`, `export`, ordered `params`, `imports`, module `substitutions` (swapping a module for a `prompt` or `database` resource), pinned SHA-256 `file_hashes`, optional UTC `fixed_time` and `record` opt-in. A program written before this frame existed gets only `call` frames. `modules` lists every module of the case by prompt path, so that one program can run them all: its `file`, its `operations` with their parameter names in order, a `swap` when a prompt or a database answers instead, and `errors` from each code to what the code raises, such as `{ "OUT_OF_STOCK": "shop/errors.py#OutOfStock" }` in Python, `{ "OUT_OF_STOCK": "src/errors.rs#StockError::OutOfStock" }` in Rust, `{ "OUT_OF_STOCK": "shop/errors.go#ErrOutOfStock" }` in Go, `{ "OUT_OF_STOCK": "shop/OutOfStock.java#OutOfStock" }` in Java, `{ "OUT_OF_STOCK": "Shop/Errors.cs#OutOfStock" }` in C#, or `{ "OUT_OF_STOCK": "src/errors.hpp#OutOfStock" }` / `{ "OUT_OF_STOCK": "src/errors.h#ERR_OUT_OF_STOCK" }` in C/C++. The adapter raises or returns that typed error for its callers, and turns it back into the code when the project's own code fails. The adapter acknowledges with `setup_ok` or `ready` before accepting `call` frames. Reject an invalid, refused or repeated setup → `door-invalid-frame`, or report the adapter's setup error such as `door-hash-mismatch`. When `setup` is sent and acknowledged, return `setup_sent: true`.

**The bundled JavaScript adapter (`door-v2-js.mjs`) gives existing code the answers it gets from its real modules, or refuses the call.** This holds when the setup's `modules` swap a file that the code imports:

- From a swapped database module, `query` and `all` give rows with named fields, `get` gives one row or `null`, and `run` gives `{ "changes": n }`. A statement that returns rows, such as `insert ... returning`, gives its rows from `run` too. SQL parameters may come as one array or one by one. Two columns with one name are refused.
- Any other function of that module is refused when it is called. A constant cannot be imported from it: the module that imports one does not load, and only calls to that module fail.
- The code must wait for each swapped call. If it returns first, or reads a field of the promise, the call is refused, even when the code catches the error.
- Named arguments end at the last one that the caller gave, so defaults apply. A function that names one more parameter than its operation lists gets the ports there.
- A result with `NaN`, an infinite number or a missing array item is refused. A function that returns nothing gives `null`.
- `throw new Error('OUT_OF_STOCK')` counts as the declared error `OUT_OF_STOCK`, as an error with that `code` does.
- `./db` and `./db.js` find the one pinned file they can mean, such as `db.ts`. `imports` names the file for an alias, such as `@/db`.

Each refusal is `door-application-error`, and the adapter writes the reason to stderr. A named `substitutions` database keeps the Host's own reply, `{ columns, rows }`. The adapter does not block the network, files or other programs.

The bundled Python adapter (`door-v2-py.py`) enforces `--root` workspace containment, verifies pinned `file_hashes` before loading and serves verified project modules through a fail-closed import hook (`door-hash-mismatch` on any tampered, escaped or unpinned project import), redirects `stdout` to `stderr`, binds inputs to function parameters by name while leaving omitted parameters unset, runs sync and async functions, swaps `modules` and `substitutions` for `prompt` invokes or `database` SQL queries (re-exporting any error classes defined in swapped modules), freezes `time` and `datetime`/`date` to `fixed_time`, handles re-entrant `call` frames while awaiting a nested `invoke`, and sanitizes undeclared or runtime exceptions to `door-application-error`. The bundled Rust adapter (`pdd __pdd-door-build-rust` building `target/pdd-door/target/debug/pdd_door`) reads `PDD_DOOR_SETUP`, verifies pinned `file_hashes` at build time and again on the runtime `setup` frame, copies the crate into `target/pdd-door` while rewriting only changed `.rs` files so unchanged modules avoid unnecessary recompilation, preserves original function signatures while substituting `prompt` and `database` function bodies, rewrites lexical `SystemTime::now()` calls (including `use` and `type`-alias paths across the crate and its intra-project path dependencies, while metavariable-indirected `<$T>::now()` macro definitions should call `pdd_door::system_time_now()` directly) to honor `fixed_time` without rebuilding when only `fixed_time` or `record` changes, keeps pinned builds offline by default (unless `PDD_DOOR_ALLOW_NETWORK=1` is set) and targets standalone crates or workspace roots (rejecting crates inside an enclosing parent workspace with `rust-door-unsupported-workspace`), binds JSON fields by parameter name (treating omitted `Option<T>` parameters as `None`), maps typed error variants bidirectionally, catches panics and undeclared errors as `door-application-error`, and serves re-entrant calls on one persistent process per case. The bundled Go adapter (`pdd __pdd-door-build-go` building `target/pdd-door-go/bin/pdd_door`) reads `PDD_DOOR_SETUP`, verifies pinned `file_hashes` at build time and again on the runtime `setup` frame, copies the Go module into `target/pdd-door-go` with an isolated `GOCACHE` while rewriting only changed `.go` files so unchanged packages stay cached, preserves original function and method signatures while substituting `prompt` and `database` bodies (supporting both SQL helper functions and standard `database/sql` handles), rewrites non-shadowed `time.Now()`, `time.Since()` and `time.Until()` calls across the module and its intra-project local `replace` modules to honor `fixed_time` without rebuilding when only `fixed_time` or `record` changes, enforces `GOWORK=off`, `GOENV=off`, `GOFLAGS=""` and `GOTOOLCHAIN=local` while keeping builds offline by default (`GOPROXY=off`, `GOSUMDB=off`, empty `GOPRIVATE`/`GONOPROXY`/`GONOSUMDB` unless `PDD_DOOR_ALLOW_NETWORK=1` is set) and rejects external `replace` paths or multiple `package main` targets, isolates the NDJSON wire FD from `os.Stdin`/`os.Stdout`, binds JSON fields by parameter name, maps sentinel and typed Go errors bidirectionally, catches panics and undeclared errors as `door-application-error`, and serves re-entrant calls on one persistent process per case. The bundled Java adapter (`pdd __pdd-door-build-java` building `target/pdd-door-java/pdd-door.jar`, started directly via `java -jar target/pdd-door-java/pdd-door.jar`) reads `PDD_DOOR_SETUP`, detects plain `.java`, `src/`, Maven (`src/main/java`), and Gradle (`src/main/java`) source layouts, verifies pinned `file_hashes` at build time and again on the runtime `setup` frame (`door-hash-mismatch` on any tampered, missing, escaped or unpinned project source), compiles changed `.java` sources with `javac -parameters` into an owned temporary copy and packages a zero-dependency executable JAR, preserves original class and method signatures while substituting `prompt` invokes and `database` SQL helpers (`sql.local_query`, `sql.execute`, and zero-dependency `java.sql.Connection` proxies over the wire), rewrites lexical `java.time` (`Instant.now`, `LocalDate.now`, `LocalDateTime.now`, `OffsetDateTime.now`, `ZonedDateTime.now`, `Clock.systemUTC`, `Clock.systemDefaultZone`), `System.currentTimeMillis`, and `new Date()` clock calls to honor runtime `fixed_time` without rebuilding when only `fixed_time` or `record` changes, isolates protocol stdio by redirecting `System.out` to `System.err` and replacing `System.in` with an empty stream, binds JSON inputs by parameter name via reflection, maps declared Java exceptions bidirectionally, sanitizes undeclared exceptions to `door-application-error`, and serves persistent multi-step and re-entrant calls on one JVM process per case. The bundled C# (.NET) adapter (`pdd __pdd-door-build-csharp` building `obj/pdd-door/out/pdd_door.dll` and apphost `obj/pdd-door/out/pdd_door`) reads `PDD_DOOR_SETUP`, verifies pinned `file_hashes` across `.csproj`, MSBuild props/targets/config, and `.cs` sources at build time and again on the runtime `setup` frame, copies project inputs into `obj/pdd-door` while writing only changed files for cached offline `dotnet build` (using zero external NuGet dependencies via built-in `System.Text.Json` and reflection, `--no-restore` when warm, and empty package sources when pinned offline unless `PDD_DOOR_ALLOW_NETWORK=1` is set), preserves original signatures while substituting `prompt` and `database` method bodies, isolates the NDJSON wire on duplicated stdio handles while redirecting `Console.Out` to `stderr` and `Console.In` to empty input, binds JSON fields by parameter name with optional defaults across sync and async `Task`/`ValueTask` methods, honors `fixed_time` across `TimeProvider` and `DateTime`/`DateTimeOffset` clock properties without rebuilding when only `fixed_time` or `record` changes, maps typed exception classes bidirectionally while sanitizing unexpected exceptions to `door-application-error`, and serves persistent multi-step and re-entrant calls on one process per case. The bundled C/C++ adapter (`pdd __pdd-door-build-cpp` building `target/pdd-door-cpp/pdd_door`) supports both C (`.c`/`.h`) and C++ (`.cpp`/`.cc`/`.cxx`/`.hpp`) projects with zero external third-party library dependencies: it auto-detects the available compiler (`g++`/`clang++` for C++, `gcc`/`clang` for C), discovers single-file, multi-file and `Makefile`/`CMakeLists.txt` include paths, verifies pinned SHA-256 `file_hashes` at build time and again on the runtime `setup` frame, caches incremental object builds in `target/pdd-door-cpp` while rewriting only changed sources, provides `pdd_door.h` / `pdd_door.hpp` shims for named parameters, `prompt` and `database` substitutions, multi-DB SQL grants and `fixed_time` UTC clock overrides (without rebuilding when only `fixed_time` or `record` changes), isolates the persistent `pdd.door.v2` wire FD from `stdin`/`stdout`, maps declared errors bidirectionally while catching crashes, signals or undeclared exceptions as `door-application-error`, handles re-entrant calls, and spawns compilers directly with zero shell execution.

On stdout, one JSON frame per line carries `{v,id,call}` with increasing positive safe integer `id` and `call` holding `prompt`, `op`, `input`. Match the exact integer on replies. Reject malformed, string or mismatched IDs → `door-invalid-frame`. Give setup or call timeouts their own distinct code → `door-timeout` (never `door-invalid-frame`) so callers and capture know an interrupted write has an unknown outcome and never retry. Finish with `result` or `error`. One persistent door process runs all sequential steps of a case (`setup` once at start, then increasing call IDs preserving in-memory module state until teardown at case end); when `steps` is `2` or more, return `persistent_process: true`.

Allow a declared nested `invoke` with the same call shape, returning `invoke_result` to the parent. While a program waits for that answer it can receive another `call` with its own `id`, such as checkout code whose pricing prompt calls the shop's coupon code. It answers that call first. Reject cycles (`door-cycle`) and undeclared targets (`door-invoke-denied`). When a nested call fails with an error code in the callee's declared errors (such as `OUT_OF_STOCK`), send `{ id, error: { code, declared: true, message?, details? } }` back to the calling adapter so the caller can catch it and continue normally (`declared_error` set to that code, `execute: true` and `transaction: "retain"` unless the caller fails). Keep what the callee wrote before the error, because ordinary code and hosted prompts keep it too. A reservation that takes two teas and then finds no milk leaves two fewer teas. When a step of a case ends in a declared error, report the error with the step's record and run the next step. Undeclared nested errors (`declared: false` or omitted) still fail and roll back the entire run with `execute: false`, `reason: "door-application-error"` and `transaction: "rollback"`.

A `port` carries `op` and `args` and receives `reply` or `error`. Allow declared `key-value.get`, `key-value.set`, `key-value.delete`, `collection.list`, `collection.put`, `collection.delete`, `collection.append`, `clock.now`, `compute`, `sql.execute` and local-test-only `sql.local_query`. A Host session can mount multiple named database resources, each with its own isolated test copy and independent `read`/`write` grants. Both `sql.execute` (defaulting `resource` to `"default"` when omitted) and `sql.local_query` (requiring `resource`) route to that named resource; fail closed on any unknown or ungranted resource → `door-resource-denied`, and refuse queries exceeding the resource's `read` or `write` grant → `door-sql-grant-denied`.

`sql.execute` requires an allowlisted statement identifier and separate array or object `params`; reject raw SQL or missing parameters → `door-invalid-action`. `sql.local_query` accepts `{ resource, sql, params }` only when `local_test_mode` is `true` against an isolated test DB copy; refuse it outside local test mode → `door-local-test-only`, reject multi-statement or administrative SQL or missing parameters → `door-invalid-action`, classify single-statement reads vs writes against the resource's grants, and return `{ columns, rows, rowCount, affectedRows, lastInsertId }`. Each row is a list in the order of `columns`, because two columns can share a name and Python, Rust and Go read them by position. `lastInsertId` is null after a read.

When `fixed_time` (an RFC 3339 UTC timestamp on `door_check` or `setup`) is configured, return that exact timestamp in `clock`, send it in `setup` for the language clock, return it from `clock.now`, and make it the clock of every mounted test database: `clock_now()`, `'now'` and `CURRENT_TIMESTAMP`, including the column defaults, triggers and views that a copied database already has. A copy includes the rows still in its `-wal` file. When `record` (on `door_check` or `setup`) is `true`, set `recorded: true` and record detailed nested call inputs/outputs/errors, DB query parameters/rows, and per-resource before/after table snapshots; when `record` is `false` or omitted, set `recorded: false` and keep the lightweight summary with zero snapshot overhead. Return `resource` when a named database resource is targeted. The check summarizes the nested target as `invoked` and accepted `actions` in order. Across nested calls, `retain` successful hybrid effects within the scratch session. On failure or comparison-only turns, `rollback` the whole transaction including database writes across all mounted resources.

## A save starts reverse sync

### `reconcile_edit`

**A human code edit immediately invalidates the old proof and queues #4264 before another invocation, usage hint or frequency threshold.**

Apply the same tracker to active `save` events and missed changes on `open`, `resume` and before `dispatch`. Carry the previous snapshot forward, replacing supplied revisions with current disk values. The phase describes pending work for this revision. It never selects another freshness state machine.

- For a code-only change, show `unverified` and `pending`. Invalidate the unit followed by its affected callers, cancel obsolete builds (`cancel_build: true`) and queue `["reverse-sync"]` with phase `queued`. Leave unrelated modules alone. Coalesce rapid saves to the latest immutable snapshot before expensive work. Hold incomplete or unparseable edits as `held` with reason `incomplete`.
- If `prior.phase` is `blocked`, refuse every `dispatch` of that known-broken revision, even when `bound` and `granted` are both `true`. Keep `snapshot.phase` at `blocked` and return `route: "blocked"`, `proof: false` and `jobs: []`. This takes precedence over `local-dev`.
- While pending, #4247 and #4138 may dispatch just the pinned, explicitly `bound` and `granted` revision as `local-dev` marked `unverified`. A missed save discovered at dispatch queues work and permits that same development turn. Missing permission blocks dispatch → `permission`. Never substitute the old prompt as equivalent, stamp ready or count development output toward prompt truth.
- A `hold` of `offline`, `code-only`, `budget`, `permission` or `resource` preserves work as `held` with that reason. A held operation is `blocked` with no new jobs or charges. A completed save after an incomplete edit queues the latest revision. Reserve reverse authoring and parity spend against the shared workspace cap before provider use. Turning off `jit.auto_generate` (`auto_generate: false`) disables forward generation alone. Neither setting grants provider access.
- At funded `capture`, #4262 gathers fresh observations and independently grounded challenges before #4137 refreshes the current owner, Story links and vectors. Return `["observe","challenge","refresh-owner","refresh-links","refresh-vectors"]` in order and phase `capturing`. Increment `charges` by `1` for the reservation once. Keep staged changes outside normal discovery and uploads. Preserve the approved prompt, cases and source evidence.
- A second code edit during capture, independent prompt or contract edit against pending code, or tracked edit under a newer private implementation → `conflict` for both state and phase. Preserve both revisions, cancel obsolete work and use `interpreter`. A late result whose pinned `worker_code` no longer matches or whose work was superseded → `obsolete`. Ignore it even when only the prompt changed. Only a matching expected revision and authenticated `worker` origin identify a `worker-write`. Never suppress a human edit. Resume interrupted work from its checkpoint without duplicate jobs, charges or generation loops.
- Removal of `owner` or `implementation` → `missing-or-unknown`, phase `idle`, reason `missing-owner` or `missing-code`. Use `interpreter` for a surviving prompt or `blocked` for a missing owner. Dependency-only proof drift → `unverified`, phase `idle`, reason `proof-changed`. Invalidate affected proof without reverse authoring, adoption or first build.

At `compare`, use #4139 strict hosted comparison and applicable property checks against approved behavior. An explicitly approved `approved_premium` amount applies only to a `premium` cart. Always compare a `regular` cart against the approved `snapshot.regular` price.

On any regression, change `snapshot.phase` from `capturing` to `blocked` and keep `snapshot.state` at `unverified`. Block execution and promotion with `route: "blocked"` and `reason: "intent-required"`. Record the failing input's `cart`, approved `expected` price and `observed` price together in `failure`. Return the observed price separately as `proposal`. Preserve the approved prompt and prices.

For example, even with a `900`-cent premium discount price, a `regular` cart charged `900` instead of `1000` enters the `blocked` phase. Return `failure: {"cart":"regular","expected":1000,"observed":900}` and `proposal: 900`.

Compatible results keep unchanged prompt text, refresh provenance (`["refresh-provenance"]`) and await `review` while still `unverified`. Only #4141 may publish a verified update under normal project review. Across these events `proof` stays `false`, published `writes` and `adopted` stay `[]`. Return only new jobs and invalidations this turn, otherwise empty lists. Without new obsolete work, `cancel_build` is `false`.
