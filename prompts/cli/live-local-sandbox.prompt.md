---
kind: native-only
reason: Disposable OS/VM/Windows process isolation, outside-sandbox proxy key-swap, signed OS keychain helper, passkey/biometric verification, and cleanup after process death.
---

# Disposable sandbox for local proof

Runs the selected local proof (or a whole-agent session under `--agent-sandbox`) in a throwaway OS or VM workspace with outside-sandbox proxy key-swap and returns evidence that the controller can attribute to that run.

A repository, its dependencies, or a coding agent shell can run arbitrary code. Only a verified OS or VM boundary paired with an outside-sandbox proxy, signed keychain helper, and server-signed passkey approvals can keep code away from the owner's files, real credentials, sessions, and spend limits.

**In short**
- Starts for an approved, ready local proof request (`os`, native Windows AppContainer, `--sandbox vm` for untrusted repos, or `--agent-sandbox`).
- Allows two live runs per machine, each with a fresh repo copy, blank home, private services, outside-sandbox proxy key-swap with per-run and 24-hour caps, and signed OS keychain helper (never shared Python).
- A missing boundary, unsafe probe, unsigned approval, exceeded cap, or ambiguous result blocks launch and leaves proof incomplete.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/live-local-sandbox](../../.pdd/cards/cli/live-local-sandbox.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Port | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `sandbox.prepare` | Approved selection, isolation mode (`os` or `vm`), `agent_sandbox` flag, local source identity, run identity | [Preparation observation](../../contracts/live-local.md#observations) | — | — |
| `sandbox.run` | Prepared run identity, selected parts, needs, and proxy policy | [Run observation](../../contracts/live-local.md#observations) | — | — |
| `sandbox.release` | Run identity | [Release observation](../../contracts/live-local.md#observations) | — | — |
| `keychain.store` | Repo-linked `test-api` binding via small signed OS keychain helper | `{ ok: true }` | — | — |
| `passkey.verify` | Server-signed Touch ID / Windows Hello / passkey request | `{ verified, server_signed, token_id? }` | — | — |
| `human_auth.verify` | Fresh per-run `--real <need>` biometric/passkey request | `{ verified, method?, reason? }` | — | — |

## Dependencies

- [Local proof decisions](live-local.prompt.md)
- [Local proof connections and approvals](live-local-access.prompt.md)
- [Project declarations](../../contracts/live-local.md#project-declarations)
- [Observations](../../contracts/live-local.md#observations)
- [Connections and approvals](../../contracts/live-local.md#connections-and-approvals)

</details>

## Sam tests a worker with a fresh database and a Stripe test key

At 09:10 Sam runs `pdd test my-app --live-local` on Linux. PDD reserves one of two machine slots for `run-a1`, opens an isolated `bwrap` workspace under `/tmp/pdd-a1`, and verifies that known host resources are unreachable. It copies the selected non-ignored source, creates a blank home, brings up a fresh `postgres` service, and starts the outside-sandbox proxy for her connected `stripe` `test-api` need. The worker calls `api.stripe.com` through the proxy with no real key inside the sandbox; the proxy strips any sandbox auth headers, reads Sam's signed approval and keychain entry via the signed keychain helper, injects the test key only for `api.stripe.com`, enforces the lowest of repo, profile, and PDD per-run and 24-hour caps, and masks the key from every returned log. At 09:11 PDD records the observed result, retains only the report folder as untrusted data, and removes the staged source, service, proxy, network, and scratch home.

## What a live process can touch

**The same boundary applies to the project, each dependency, all descendants, and their I/O — and under `--agent-sandbox`, to the coding agent itself.**

- **OS isolation backends**: Use Seatbelt on macOS, `bwrap` on Linux, and native AppContainer with a restricted token and Job Object on Windows (upgrading beyond WSL2 fallback). When the normal backend is unavailable at startup, try a locked container only if it enforces the same contract and passes the same required probes. Landlock alone does not qualify. If a started sandbox fails or cannot complete any probe, refuse that live run. Never launch project code outside verified isolation.
- **VM isolation mode (`--sandbox vm` and untrusted repos)**: For unknown or untrusted third-party repositories (or whenever `--sandbox vm` is requested), launch a lightweight VM boundary (macOS `Virtualization.framework`, Linux microVM via Firecracker/QEMU, or Windows Hyper-V) with an isolated guest kernel, ephemeral staged copy, no host filesystem mounts, and private guest networking routed exclusively through PDD's outside-sandbox proxy. Never silently downgrade from `vm` to `os` isolation. If the VM backend is unavailable or fails its self-test, fail closed with `Blocked by VM sandbox. Run pdd doctor.` and zero execution.
- **Whole-agent sandbox mode (`--agent-sandbox`) and honest containment boundary**: Standard live-local mode contains PDD-run checks, not an agent's own outer shell; when running without `--agent-sandbox`, pair PDD with GitHub branch protection on `main` and non-admin agent tokens. When `--agent-sandbox` is enabled, wrap the coding agent process itself (`pdd codex`, `pdd claude`, `pdd agy`, or `pdd prove --agent-sandbox`) inside PDD's verified OS or VM boundary so the agent shell cannot directly read `~/.ssh`, `~/.aws`, host keychains, `.env`, real git remotes, or unapproved hosts.
- **Disposable copy and clean environment**: A run owns its private process, filesystem, and network boundary. The real checkout is neither mounted nor writable. Copy only eligible regular source and safe in-tree links. Exclude Git-ignored files, Git metadata, known secret paths, all environment files such as `.env` and `.env.*`, credential stores, and sockets, including tracked instances. Reject or omit anything that dereferences outside the eligible source. Resolve copy and mount sources against link replacement and races. Use fresh Git metadata with a test identity, hooks disabled, and no real remotes or inherited configuration. Start with a blank temporary home and clean environment. Expose trusted host packages and toolchains read-only from validated, scoped locations without exposing ignored secrets, mutable checkout paths, or host home. Block access to `~/.ssh`, `~/.aws`, cloud or agent credentials, OS keychains, Windows Credential Manager/DPAPI, host process control, Docker socket, `ssh-agent`, `launchd`, named pipes, and live `tmux` or Herdr sockets.
- **Outside-sandbox proxy, key-swap, and signed keychain helper**: Close networking by default. A process can reach only declared, approved per-run endpoints provisioned by PDD. For connected `test-api` needs, the outside-sandbox proxy reads the controller's signed user approval (never `pdd.json`), strips ALL authentication headers sent from inside the sandbox, fetches the single-repo-linked secret from a small signed PDD OS keychain helper binary (macOS Keychain, Linux Secret Service, or Windows Credential Manager — never shared Python so arbitrary scripts cannot read secrets), injects the real test key ONLY for approved hosts, masks secret values in all returned logs and reports, and enforces durable controller-side counters for the lowest of repo, profile, and PDD caps across both per-run and rolling 24-hour windows. Support separate scoped logins rather than copying host auth folders (preventing refresh-token invalidation), and support narrow single-test-repo scoped tokens for Go/static-TLS tools such as `gh`.
- **Server-signed passkeys and fresh `--real` verification**: Passkey / Touch ID / Windows Hello approvals for `pdd auto-approve on --owner <owner>` and `pdd approvals --approve` are signed by the PDD server (zero local signing key for an agent to steal) and are path-independent across clones and worktrees. Fresh `--real <need>` invocations (live accounts, paid APIs, remote VMs, `adb`/Android XR/USB/phones, or unrecognized needs) require per-run Touch ID, Windows Hello, or passkey verification outside stdin and enforce the declared target and call limits.
- **Spawned services and untrusted reports**: Spawn approved processes inside the boundary with literal arguments. Container images come exclusively from PDD's digest-pinned catalog (`postgres`, `redis`, `mailpit`, `localstack`) and run with `--cap-drop ALL --security-opt no-new-privileges`, least-privilege capabilities or explicit non-root user (`--user redis` with zero capabilities for `redis`), and without host mounts, elevated privileges, exposed engine control, or repository-provided engine flags. Verify real post-initialization protocol readiness (`postgres`: two consecutive `pg_isready` TCP checks after `initdb`; `redis`: `PING` -> `+PONG`; `mailpit`: HTTP `200` on `/api/v1/info`; `localstack`: HTTP `200` on `/_localstack/health`) before admitting sandboxed commands. Only the designated report folder can be copied back as bounded regular files labeled untrusted data; mask any secret bytes before returning report files, and never execute returned reports or apply them to the working tree.

The built-in denylist rejects access to protected host paths, credential stores, host IPC, arbitrary network destinations, and container controls independently of names used by a command. A manifest, approval, or matching need cannot soften it. Attribute denied operations using trustworthy local enforcement observations when available. Emit only the sanitized target and type, never captured credentials, raw command arguments, or log text.

## Fail closed before launch

**A safe OS, Windows, or VM backend has to demonstrate that known host resources are reachable outside the boundary and denied from inside it.**

Run PDD-owned probes before first live execution for each backend (`os` or `vm`) and policy on this host, and again after an OS, PDD, backend, or isolation-policy change. Check that each run has the verified effective policy and expected private resources before launch. A changed, unknown, or stale attestation cannot admit a run. Only the controller can record a pass. Use dedicated inert canaries, never existing user secrets or service state. Confirm outside visibility and inside denial for:
- macOS (Seatbelt): real `$HOME` canary file, Keychain canary item, prohibited host socket, closed host endpoint, and macOS `open` desktop launch probe.
- Linux (`bwrap`): real `$HOME` canary file, host credential store canary, prohibited host socket, and closed host endpoint.
- Windows (AppContainer + restricted token + Job Object): real `%USERPROFILE%` canary file, Windows Credential Manager / DPAPI canary item, prohibited host named pipe / loopback endpoint, and ShellExecute desktop launch probe.
- VM mode (`--sandbox vm` / untrusted repos): host filesystem non-visibility, host loopback/socket unreachability, and closed arbitrary internet egress outside the proxy.

Probe timeout, missing canary, unexpected output, inaccessible outside control, or any successful forbidden access means refusal. Clean up test canaries and partial resources even on refusal.

| What goes wrong | What the person or caller sees | What the adapter does next |
|---|---|---|
| Native OS/Windows sandbox or locked fallback fails to start | `Blocked by sandbox. Run pdd doctor.` and `Not proved` | Discard partial resources. Start no project or agent code. |
| VM backend fails to start or self-test fails (`--sandbox vm` or untrusted) | `Blocked by VM sandbox. Run pdd doctor.` and `Not proved` | Discard partial resources. Never downgrade to OS sandbox. Start no code. |
| Any required probe escapes or cannot be verified | `Blocked by sandbox. Run pdd doctor.` (or VM equivalent) and `Not proved` | Invalidate readiness and tear down. Start no project or agent code. |
| Proxy blocks an unapproved host or exceeded per-run / 24h cap | Sanitized block line naming the host or `test-api` cap | Refuse request without injecting key; preserve incomplete evidence. |
| Sandbox denies an attempted capability | Undeclared or hard-denial line where target is known | Preserve denial as incomplete evidence. Keep privileges unchanged. |
| Selected check fails an assertion in an admitted run | `Failed` | Report the actual failing check and release this run. |
| Release fails or parent is killed | Unconfirmed affected proof | Revoke proxy/access, terminate Job Object or process group, and reclaim only orphaned PDD-owned resources before admitting another run. |

## Leaving a clean machine

**Every disposable resource belongs to one run, including after an abrupt stop.**

Hold one of two machine-wide run slots before preparing a workspace. Waiting invocations cannot start their own copies, containers, VMs, or proxies. Tag workspaces, process ownership, Windows Job Objects, VM instances, service containers, and endpoints with a unique run ID and verified owner. Use short private socket paths such as `/tmp/pdd-a1` that fit macOS's 103-byte Unix socket path limit. Normal completion, cancellation, and failed starts close the proxy, stop all run-owned processes, VMs, and services, remove scratch, and release the slot. After `kill -9`, a controller recovery step detects dead owners and reclaims only positively identified abandoned resources before new work. A concurrently active run keeps its own files, credentials, private endpoints, and slot.

## What to verify on real machines

1. On macOS CI (Seatbelt), Linux (`bwrap`), and native Windows CI (AppContainer + restricted token + Job Object), run a harmless disposable fixture and verify the copy, empty home, Git identity, read-only tools, run-only localhost, blocked host file and credential canaries, blocked host IPC, and blocked desktop launch canaries. Verify host source and unrelated resources remain unchanged, and only untrusted report files return.
2. On all three OS platforms and under `--sandbox vm`, make isolation unavailable and inject one failed self-test; verify fail-closed refusal (`Blocked by sandbox` or `Blocked by VM sandbox`), zero downgrade from VM to OS, zero launch of project or agent code, and zero live receipts.
3. Verify `pdd connect` stores a `test-api` key via the signed OS keychain helper (unreadable by arbitrary shared Python), enforces built-in `must_match` (rejecting live keys and ignoring `pdd.json`), strips sandbox auth headers at the proxy, injects keys only for approved hosts, masks secrets in logs/reports, and enforces the lowest of repo, profile, and PDD caps across per-run and 24-hour windows.
4. Verify `pdd auto-approve on --owner` requires server-signed passkey verification, works across fresh clones/worktrees, rejects `--unsafe-no-sandbox`, queues unapproved owners/hosts/caps/images/`real` needs in `pdd approvals`, approves queued items in one touch, and disables with zero touch on `pdd auto-approve off`.
5. Verify `--real <need>` displays exact target and limits, requires fresh Touch ID / Windows Hello / passkey verification (never approving on piped `yes`), and leaves unrun `real` clauses `Not proved` with exact missing-need reasons across CLI and CI reports.
6. Verify `--agent-sandbox` contains a coding agent shell away from `~/.ssh`, real git remotes, and host secrets, while offline proof hashes invalidate stale receipts and weak-Story mutation checks catch surviving rules.
