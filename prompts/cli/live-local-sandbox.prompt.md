---
kind: native-only
reason: Disposable OS process isolation, local sockets, and cleanup after process death.
---

# Disposable sandbox for local proof

Runs the selected local proof in a throwaway workspace and returns evidence that the controller can attribute to that run.

A repository and its dependencies can contain arbitrary code. Only a verified operating system boundary can keep that code away from the owner's files, sessions and services.

**In short**
- Starts for an approved, ready local proof request.
- Allows two live runs per machine, each with a fresh repo copy, home and private services.
- A missing boundary, unsafe probe or ambiguous result blocks launch and leaves proof incomplete.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/live-local-sandbox](../../.pdd/cards/cli/live-local-sandbox.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Port | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `sandbox.prepare` | Approved selection, local source identity, run identity | [Preparation observation](../../contracts/live-local.md#observations) | — | — |
| `sandbox.run` | Prepared run identity, selected parts and needs | [Run observation](../../contracts/live-local.md#observations) | — | — |
| `sandbox.release` | Run identity | [Release observation](../../contracts/live-local.md#observations) | — | — |

## Dependencies

- [Local proof decisions](live-local.prompt.md)
- [Project declarations](../../contracts/live-local.md#project-declarations)
- [Observations](../../contracts/live-local.md#observations)

</details>

## Sam tests a worker with a fresh database

At 09:10 Sam runs `pdd test my-app --live-local` on Linux. PDD reserves one of two machine slots for `run-a1`, opens an isolated `bwrap` workspace under `/tmp/pdd-a1`, and verifies that known host resources are unreachable. It copies the selected non-ignored source, creates a blank home, and brings up a fresh `postgres` service. The worker can reach the database endpoint for `run-a1` and run the approved `git` binary in the disposable copy. At 09:11 PDD records the observed result, retains only the report folder as untrusted data, and removes the staged source, service, network and scratch home.

## What a live process can touch

**The same boundary applies to the project, each dependency, all descendants, and their I/O.**

- Use Seatbelt on macOS and `bwrap` on Linux. When the normal backend is unavailable at startup, try a locked container only if it enforces the same contract and passes the same required probes. Landlock alone does not qualify. If a started sandbox fails or cannot complete any probe, refuse that live run. An unsupported host, including native Windows in P0, without a conforming backend is unavailable. Never launch project code outside verified isolation.
- A run owns its private process, filesystem and network boundary. The real checkout is neither mounted nor writable. Copy only eligible regular source and safe in-tree links. Exclude Git-ignored files, Git metadata, known secret paths, all environment files such as `.env` and `.env.*`, credential stores and sockets, including tracked instances. Reject or omit anything that dereferences outside the eligible source. Resolve copy and mount sources against link replacement and races. Use fresh Git metadata with a test identity, hooks disabled and no real remotes or inherited configuration.
- Start with a blank temporary home and a clean environment assembled for the run. Exclude credentials, account state, agents and inherited descriptors. Trusted host packages and toolchains may be exposed read-only from validated, scoped locations, including selected `node_modules` dependencies without exposing ignored secrets, mutable checkout paths or the host home. Everything writable is disposable scratch. No access to the owner's `~/.ssh`, `~/.aws`, cloud or agent credentials, keychains, host process control, Docker socket, `ssh-agent`, `launchd`, or live `tmux` and Herdr sockets.
- Close networking by default. A process can reach only declared, approved per-run endpoints provisioned by PDD. Give each admitted consumer a read-only mapping from need and endpoint names to its run-local addresses. A custom process's declared port belongs to its private service boundary and never opens a host listener. An outside-sandbox PDD proxy forwards only to fixed endpoints for that run through a private, run-bound channel. The runner cannot provide destinations, invoke host methods, reuse proxy authority or reach another run, host loopback (including `localhost:5432`), DNS or internet. PDD validates both run identity and endpoint on each request, including forwarded traffic, and revokes access before teardown.
- Spawn approved processes inside the boundary with literal arguments. Container images come exclusively from PDD's digest-pinned catalog and run without host mounts, elevated privileges, exposed engine control or repository-provided engine flags. An unavailable approved image is a missing capability. Readiness inspects trusted host binary identity outside the repo without executing repo-controlled code, including path entries, symlinks, shims and injected environment. Runtime tool access is inside the sandbox, and a tool's processes inherit its boundary.
- Only the designated report folder can be copied back. Accept only bounded regular files in that folder beneath the report root, with the same no-escape rules as the staged copy. Label all returned content as untrusted data. Never execute it, interpret it as instructions or apply it to the working tree. The controller observes status over its own run-bound control path. Report files, printed claims and a child process cannot create proof receipts or override a recorded denial.

The built-in denylist rejects access to protected host paths, credential stores, host IPC, arbitrary network destinations and container controls independently of names used by a command. A manifest, approval or a matching need cannot soften it. Attribute denied operations using trustworthy local enforcement observations when available. Emit only the sanitized target and type, never captured credentials, raw command arguments or log text. General boundary denials with no reliable target remain generic and incomplete.

## Fail closed before launch

**A safe backend has to demonstrate that known host resources are reachable outside the boundary and denied from inside it.**

Run PDD-owned probes before first live execution for the backend and policy on this host, and again after an OS, PDD, backend or isolation-policy change. Check that each run has the verified effective policy and expected private resources before launch. A changed, unknown or stale attestation cannot admit a run. Only the controller can record a pass. Use dedicated inert canaries, never existing user secrets or service state. Confirm that the outside control can observe the home file, relevant platform credential/keychain item, prohibited host socket, closed host endpoint and macOS open action. Inside isolation the same probes must show denial, including macOS `open` and its ability to invoke desktop services. Linux tests host credential isolation without pretending to have a macOS keychain or desktop API. Probe timeout, missing canary, unexpected output, inaccessible outside control or any successful forbidden access means refusal. Clean up test canaries and partial resources even on refusal.

| What goes wrong | What the person or caller sees | What the adapter does next |
|---|---|---|
| Neither the native sandbox nor an equivalent locked fallback starts | `Blocked by sandbox. Run pdd doctor.` and `Not proved` | Discard partial resources. Start no project code. |
| Any required probe escapes or cannot be verified | `Blocked by sandbox. Run pdd doctor.` and `Not proved` | Invalidate readiness and tear down. Start no project code. |
| The sandbox denies an attempted capability | An undeclared or hard-denial line where the target is known | Preserve the denial as incomplete evidence. Keep privileges unchanged. |
| A selected check fails an assertion in an admitted run | `Failed` | Report the actual failing check and release this run. |
| Release fails or the parent is killed | Unconfirmed affected proof | Revoke access and reclaim only orphaned PDD-owned resources before admitting another run. |

## Leaving a clean machine

**Every disposable resource belongs to one run, including after an abrupt stop.**

Hold one of two machine-wide run slots before preparing a workspace. Waiting invocations cannot start their own copies, containers or proxies. Tag workspaces, process ownership, service containers and endpoints with a unique run ID and verified owner. Use short private socket paths such as `/tmp/pdd-a1` that fit macOS's 103-byte Unix socket path limit. Normal completion, cancellation and failed starts close the proxy, stop all run-owned processes and services, remove scratch and release the slot. After `kill -9`, a controller recovery step detects dead owners and reclaims only positively identified abandoned resources before new work. A concurrently active run keeps its own files, credentials, private endpoints and slot.

## What to verify on real machines

1. On macOS CI (Seatbelt) and Linux (`bwrap`), run a harmless disposable fixture and verify the copy, empty home, Git identity, read-only tools, run-only localhost, blocked host file and credential canaries, blocked host IPC and blocked macOS open canary. Verify the host source and unrelated resources remain unchanged, and only untrusted report files return.
2. On both platforms, make the isolation start unavailable and then inject one failed or indeterminate self-test. Each case must show `Blocked by sandbox`, no launch of the project fixture and no live receipt. Check a locked fallback separately wherever it is offered.
3. Run one public multi-part fixture from app to fresh `postgres` and a private worker to a disposable `git` commit and back to the app. Observe matching commit IDs on five runs and two concurrent runs. Plant a real Git assertion failure for exit `1`. Remove the database prerequisite for `Not proved` and exit `3`. Terminate an active controller with `kill -9` and confirm that the next run reclaims the orphan without affecting its live peer.
4. Run three unlike projects with no command manifest. Use a separate skill evaluation with three baseline and three updated-skill authoring runs against a fixed multi-part spec. Blind-score the same 43 clauses and a planted wrong-rule mutation across the app, relay and worker, plus one unlike project.
