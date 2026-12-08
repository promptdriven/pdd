# Client JIT CLI bridge

Own `crates/pdd-runtime/src/jit.rs` and `crates/pdd-cli/src/dispatch/jit.rs`. Connect the opt-in Client JIT commands of the Rust `pdd` binary to the Node.js Client JIT host (`runtime-jit/bridge.mjs`). Every other `pdd` command stays pure Rust and never starts Node.

## Domain decisions

1. **Opt-in only.** Only `pdd jit status|compile|invalidate` and `pdd test --jit` start Node. Plain `pdd test`, `pdd test --no-jit`, `pdd lint`, `pdd status`, `pdd accounts`, `pdd prove`, `pdd setup` and every other route never look up, check or start `node`.
2. **`--no-jit` is the default made explicit.** `pdd test --no-jit ...` runs exactly the ordinary hosted Check with the same options, as if `--no-jit` were absent. `--jit` together with `--no-jit` is a usage error (exit `2`).
3. **Argument guards come first.** The dispatcher refuses bad arguments with exit `2` before it looks for Node or the bridge:
   - `pdd jit invalidate` needs exactly one of `PROMPT` or `--all`.
   - `pdd test --jit` accepts Story operands and `--json` only. Any other `pdd test` option with `--jit` is refused with `pdd test --jit accepts only STORY operands and --json.`
4. **Node preflight.** Find `node` by walking the absolute entries of the caller's `PATH` in order (no shell). Run `node --version`. Accept only a `vN.N.N` answer with major `>= 22`. When `node` is missing, cannot run, answers something else, or is older than 22, print one line to stderr and exit `2`:
   `Client JIT requires Node.js 22+ (regular pdd commands do not need Node).`
   The line is always exactly this text. It never includes paths, versions or environment values.
5. **Bridge location**, first match wins:

| Order | Source | Rule |
|---|---|---|
| 1 | `PDD_JIT_BRIDGE_PATH` | When set and non-blank, it alone decides. Resolve a relative value against the working directory. It must be a regular file, else exit `2` with `PDD_JIT_BRIDGE_PATH does not name a file.` |
| 2 | Package root | `<package root>/runtime-jit/bridge.mjs` (the npm launcher sets `PDD_PACKAGE_ROOT`). |
| 3 | Executable ancestors | `<dir>/runtime-jit/bridge.mjs` for the executable's directory and up to 4 parents (covers a source checkout's `target/<profile>/pdd`). |

   - The current working repository is never searched. A cloned repository must not be able to make `pdd` run its own `runtime-jit/bridge.mjs`.
   - No match: exit `2` with `Client JIT host not found. Install @promptdriven/pdd from npm or set PDD_JIT_BRIDGE_PATH.`
6. **Environment for the bridge.** The child gets the caller's environment plus four resolved values (an inherited `PDD_JIT_ROOT` or `PDD_JIT_WORKSPACE` is replaced):
   - `PDD_STATE_DIR`: the same runtime state directory `pdd test` uses (explicit `PDD_STATE_DIR` wins). A state directory error exits with its own code and message.
   - `PDD_RUNTIME_URL`: the validated runtime origin (`DEFAULT_RUNTIME_URL` when unset). An invalid value exits `2` with the origin validator's message.
   - `PDD_JIT_ROOT`: the repository root: the canonical Git root of the working directory, or the canonical working directory outside Git. The same path goes to the bridge as `--root ROOT`.
   - `PDD_JIT_WORKSPACE`: the workspace ID of that root, never a path: `repo-` + the first 16 lowercase hex characters of SHA-256 of the UTF-8 root path. This is the bridge's own default for `--root ROOT`, so `pdd` and a direct bridge run share one inventory. On Windows, drop the `\\?\` prefix before hashing.
   - `PDD_RUNTIME_CLIENT_PATH` and every other variable pass through unchanged.
7. **Output and exit code.** stdin is inherited. stdout and stderr are forwarded line by line through the shared secret redactor ([Shared secret redaction](secret-redaction.prompt.md)). With `--json`, stdout is read whole: valid JSON is redacted value by value and written byte for byte when nothing changed; other text goes through the text redactor. The child's exit code becomes `pdd`'s exit code. A child stopped by a signal exits `1`. A failure to start the child exits `2`.

## Public contract

Bridge argv (one subprocess, `shell: false`, working directory unchanged):

```text
node <bridge.mjs> status     --root ROOT [--json]
node <bridge.mjs> compile    --root ROOT [PROMPT] [--operation OP] [--force] [--provider NAME] [--json]
node <bridge.mjs> invalidate --root ROOT (PROMPT | --all) [--json]
node <bridge.mjs> test       --root ROOT [STORY...] [--json]
```

Rust surface of `jit.rs`:

| Item | Contract |
|---|---|
| `JitCommand` | `Status`, `Compile`, `Invalidate`, `Test`; `as_str()` gives the bridge word. |
| `JitRequest { command, args: Vec<String>, json: bool }` | `args` follow `--root ROOT` verbatim. |
| `workspace_root(cwd) -> PathBuf` | Root rule of decision 6. |
| `workspace_id_for(root) -> String` | Workspace ID rule of decision 6; never contains `/` or `\\`. |
| `parse_node_version(&str) -> Option<(u64, u64, u64)>` | Accepts trimmed `v22.14.0` or `22.14.0`; `None` for anything else. |
| `node_version_supported(&str) -> bool` | `true` only when parsed and major `>= 22`. `v18.0.0` → `false`; `v22.14.0` → `true`. |
| `find_node(env) -> Option<PathBuf>` | PATH walk from decision 4. |
| `check_node(env) -> NodeCheck` | `Supported { path, version }`, `Missing`, or `TooOld { version }`. |
| `locate_bridge(env, cwd, package_root, current_exe) -> BridgeLocation` | `Found(PathBuf)`, `OverrideMissing`, or `NotFound`, per decision 5. |
| `run_jit(&JitRequest, &JitRunOptions) -> i32` | Order: Node preflight → bridge location → state dir and runtime URL → spawn → forward. |

Catalog routes (see [Local command catalog](command-catalog.prompt.md#client-jit-routes)) parse the CLI words. `crates/pdd-cli/src/dispatch/jit.rs` turns a parsed plan into a `JitRequest` and applies decision 3.

## Dependencies

- [Local command catalog](command-catalog.prompt.md#client-jit-routes): route ids, options and help forms.
- [Shared secret redaction](secret-redaction.prompt.md): text and JSON redaction of forwarded output.
