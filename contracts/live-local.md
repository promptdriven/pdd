# Local proof

## Project declarations

`pdd.json` may declare the following top-level objects. An absent declaration is empty. Existing `verify` settings, including each `verify.checks[].needs` list of runner capabilities, retain their meaning.

| Field | Shape | Meaning |
|---|---|---|
| `needs` | Object keyed by need ID | Local resources selected by the proof. IDs are lowercase letters, digits, underscores, or hyphens and start with a letter. |
| `runtime_parts` | List of unique nonempty part IDs | Parts whose proof the project reports. Names identify runtime responsibilities, such as `app` and `worker`. |
| `proof_clauses` | Object keyed by clause ID | The required evidence for each named acceptance clause. |

A need has exactly one of these shapes.

| Kind | Fields |
|---|---|
| `spawn` | `kind: "spawn"` and either `image`, a symbolic image name from the built-in digest-pinned catalog, or `program`, a relative executable path inside the disposable copy, with optional `args`, an array of literal strings defaulting to empty. Images use their built-in private endpoint metadata. A process can declare a `ports` map from endpoint name to its private TCP listening port (`1`–`65535`). The default is empty. |
| `tool` | `kind: "tool"` and `binary`, an installed executable basename with no separators. |

Each clause has `parts` (a nonempty list of unique declared part IDs where evidence is required), `level` (`Simulated` or `Live-local`), and optional `needs` (unique declared need IDs, default empty). Keys identify named requirements in the selected Story or PRD. A need applies only to its mapped clauses. PDD lists every declared part on every clause row. It shows `—` for parts outside the clause's declared scope and excludes those cells from aggregation. A selected live requirement with no mapping remains `Not proved`. A project that requests live proof must not pass it with an empty inventory.

For example, a project can declare:

```json
{
  "needs": {
    "postgres": {"kind": "spawn", "image": "postgres"},
    "git": {"kind": "tool", "binary": "git"}
  },
  "runtime_parts": ["app", "worker"],
  "proof_clauses": {
    "sync": {"parts": ["app", "worker"], "level": "Live-local", "needs": ["postgres", "git"]}
  }
}
```

Malformed declarations fail before execution. This includes duplicate keys, unknown kinds and fields, missing or ambiguous selectors, paths escaping the copy, undeclared image aliases, and dangling references. `test-api` and `real` are reserved for later work. Package installation, access requests and login are outside the need contract. A repository cannot supply approvals, a safety policy, mounts, container privileges, engine flags, proxy destinations, credentials, or a custom host executable check.

## Observations

The native CLI supplies these observations to the checkable command. They are available as injected data in Prompt Space. They are neither CLI flags nor fields a repository can set.

| Observation | Shape |
|---|---|
| Project | `needs`, `parts` and `clauses` are the declarations above. `parts` and `clauses` correspond to `runtime_parts` and `proof_clauses`. |
| Host | `approved` records one-time repo approval or an owner allow-list match. `auto_approve` records that the owner's skip-mode preference applies. Either true value is sufficient for safe P0 needs. `interactive` is true when the owner can answer from a controlling terminal. `skip` suppresses questions even on a terminal. `repo` is the controller's canonical local approval identity. `tools` and `spawns` map need IDs to `ready` or `missing`. `sandbox` is `ready`, `unverified`, `unavailable` or `self-test-failed` for the read-only checklist. `unverified` means a supported backend was detected and has no current attestation. The default is `unverified`. `manifest` is `valid` or `invalid` when supplied. |
| Manifest selection | For a validated manifest, `host.manifestNeeds` is the list of declared need IDs it allows. `host.manifestCommands` holds selected legacy bindings as `{id, binary, mode, clause, part}` records. `mode` is `read` or `write`. Each command ID is a run-scoped tool ID for readiness. The command's clause and part come from the selected Story's existing checks, with `app` as the legacy single-part ID. These are controller observations, not a new on-disk manifest schema. |
| Approval save | The controller accepts `{repo}` from the owner approval flow. `{ok: true}` confirms an owner-only approval saved for that identity outside the checkout. A later host observation for that identity reports `approved: true` until revoked. |
| Simulation | `evidence` is a list of observations for the current simulated stage. Each has `clause`, `part` and `status` (`passed` or `failed`). |
| Prior live proof | `priorLive` is `current` when all required prior live evidence still matches the selected inputs, `stale` when evidence exists but no longer matches, or `missing` when it is incomplete or absent. A changed source, selection, declarations, tool identity, sandbox policy, manifest or project check invalidates affected receipts. |
| Sandbox preparation | `state` is `ready`, `unavailable` or `self-test-failed`. |
| Sandbox run | `evidence` has the same clause/part/status shape. `attempts` is a list of observed blocks with `kind` (`host`, `tool` or `service`), `target`, `disposition` (`undeclared` or `denied`) and affected `clauses`. |
| Sandbox release | `ok` is true after successful run teardown. |

Missing input maps and arrays are empty. Missing approval flags are false. An absent need in `tools` or `spawns` is `missing`. Only `sandbox` defaults to `unverified`. Missing prior live proof is `missing`. Native proof receipts are bound to the run, exact tested source and selection, and the clause and part that actually produced the evidence. The controller derives status from check execution under the selected mode. Command output, repository config, hosted simulation and copied reports cannot supply live evidence or their own readiness.

## Local proof report

With `--json`, the CLI extends the existing `test` or `prove` JSON envelope with a `live_local` object and writes one object and a newline to stdout. Existing fields, including hosted `coverage` and branch receipts, retain their shapes. Doctor adds `checklist` directly to its existing report. Plain output names the same outcome and prints one row per clause, such as `sync | app: Live-local | worker: Live-local | Live-local`. CLI results use `exit_code`, `stdout` and `stderr`.

| Field | Meaning |
|---|---|
| `outcome` | `Simulated`, `Proved`, `Failed` or `Not proved`. |
| `coverage` | Clause ID to `{status, parts}`, with `parts` mapping every declared part ID to its displayed proof level. Clause and part order is by ID. |
| `hint` | `null` or `Run pdd test --live-local.` on successful stage-one tests with missing or stale required live evidence. |
| `checklist` | On `doctor`, groups `automatic`, `once` and `optional` each contain unique, lexicographically ordered plain-text lines. This augments existing install health output and JSON. |

A required cell can show `Simulated`, `Live-local` or `Not proved`. The weakest required part determines the clause status in that order of increasing strength: `Not proved`, `Simulated`, `Live-local`. A real assertion failure is also counted separately in the command outcome. A sandbox denial is an incomplete proof reason. Missing, mismatched or contradictory evidence does not count as passing proof.
