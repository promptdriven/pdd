# Try a workspace without running stale or untrusted code

As a cart maintainer, I want to try a teammate's changes locally, so that I can work quickly without trusting commands from a checkout.

## Acceptance criteria

1. **choose-route** In `pdd .`, matching local proof runs the cart locally. A new or interpret-only prompt uses the Interpreter. A contract edit makes code stale, a code edit leaves it unverified, and competing edits show a conflict. A bound unowned tool stays unowned.
2. **protect-proof** A line-ending change or a callee's private rewrite keeps the cart ready. Changed build inputs require fresh proof. A case collision, deleted file or unknown baseline blocks local use with a reason.
3. **trust-workspace** A teammate's passing record cannot start a command. Until I approve, `pdd .` and `pdd mcp` use the Interpreter. Ask once per workspace and again for changed commands. Run local Stories once with zero AI calls for my receipt. My own PDD build needs no prompt.
4. **isolate-try** Try exposes only the allowed theme and a scratch database. It hides live credentials and the project's `.env` values.
5. **start-artifact** An all-ready session runs locally with zero AI calls or server contact. Build once, then start the artifact directly for terminal, HTTP, MCP and Door sessions. Refuse build-tool launchers and the reserved page boundary.
6. **share-door** JavaScript, Python, Rust, Go, Java, C# and C/C++ use the same persistent `pdd.door.v2` Host protocol across all steps of a case: one start-up `setup` frame with metadata, file hashes, fixed UTC clock and recording opt-in; multi-database named `resource` routing with `sql.execute` and local-test-only `sql.local_query` read/write grants; declared nested errors caught without failing the run while undeclared errors roll back; distinct `door-timeout` on timeouts; and rejection of mismatched replies or unparameterized SQL.
7. **sandbox-door** Shared `DoorPool` guest processes run inside an OS-enforced sandbox that blocks outbound network sockets, writes outside the case's scratch directory (including `/tmp` escapes, sibling paths and project files), and child-process spawning across JavaScript, Python and Rust while keeping stdio NDJSON and Host-mediated SQL working, and `door-v2-js.mjs` safely loads read-only project-contained `node_modules` npm packages without weakening source-file `file_hashes` or `--root` containment.
