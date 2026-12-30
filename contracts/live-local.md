# Local proof

## Project declarations

`pdd.json` may declare the following top-level objects. An absent declaration is empty. Existing `verify` settings, including each `verify.checks[].needs` list of runner capabilities, retain their meaning.

| Field | Shape | Meaning |
|---|---|---|
| `needs` | Object keyed by need ID | Local or external resources selected by the proof. IDs are lowercase letters, digits, underscores, or hyphens and start with a letter. |
| `runtime_parts` | List of unique nonempty part IDs | Parts whose proof the project reports. Names identify runtime responsibilities, such as `app` and `worker`. |
| `proof_clauses` | Object keyed by clause ID | The required evidence for each named acceptance clause. |

A known need has one of these shapes.

| Kind | Fields |
|---|---|
| `spawn` | `kind: "spawn"` and either `image`, a symbolic image name from the built-in digest-pinned catalog, or `program`, a relative executable path inside the disposable copy, with optional `args`, an array of literal strings defaulting to empty. Images use their built-in private endpoint metadata. A process can declare a `ports` map from endpoint name to its private TCP listening port (`1`–`65535`). The default is empty. |
| `tool` | `kind: "tool"` and `binary`, an installed executable basename with no separators. |
| `test-api` | `kind: "test-api"`, `hosts` (nonempty list of unique normalized lowercase hostnames with optional explicit port, no scheme, path, credentials, whitespace, or wildcards), `limits` (`{ max_calls_per_run, max_calls_per_24h }`, positive integers), and `human` (nonempty plain-text setup instructions displayed by `pdd connect <need>`). |
| `real` | `kind: "real"`, `target` (nonempty identifier for the live account, paid API, remote VM, or physical device such as `android-xr:adb-01`), `limits` (`{ max_calls_per_run, max_calls_per_24h? }`, positive integers), and optional `human` setup note. |

Each clause has `parts` (a nonempty list of unique declared part IDs where evidence is required), `level` (`Simulated` or `Live-local`), and optional `needs` (unique declared need IDs, default empty). Keys identify named requirements in the selected Story or PRD. A need applies only to its mapped clauses. PDD lists every declared part on every clause row. It shows `—` for parts outside the clause's declared scope and excludes those cells from aggregation. A selected live requirement with no mapping remains `Not proved`. A project that requests live proof must not pass it with an empty inventory.

For example, a project can declare:

```json
{
  "needs": {
    "postgres": {"kind": "spawn", "image": "postgres"},
    "git": {"kind": "tool", "binary": "git"},
    "stripe": {
      "kind": "test-api",
      "hosts": ["api.stripe.com"],
      "limits": {"max_calls_per_run": 10, "max_calls_per_24h": 50},
      "human": "Create a Stripe test-mode restricted key (rk_test_...) in Dashboard."
    },
    "android-xr": {
      "kind": "real",
      "target": "android-xr:adb-01",
      "limits": {"max_calls_per_run": 2, "max_calls_per_24h": 10}
    }
  },
  "runtime_parts": ["app", "worker"],
  "proof_clauses": {
    "sync": {"parts": ["app", "worker"], "level": "Live-local", "needs": ["postgres", "git"]}
  }
}
```

Malformed declarations fail before execution. This includes duplicate keys, forbidden or unknown fields on known kinds (such as `mounts`, `privileged`, `must_match`, `key`, `token`, `secret`, `headers`, `approved`, or `binary` on `real`), missing or ambiguous selectors, non-positive limits, invalid host syntax, paths escaping the copy, undeclared image aliases, and dangling references. Package installation, access requests, and host logins are outside the need contract. A repository cannot supply approvals, a safety policy, `must_match` regexes, mounts, container privileges, engine flags, proxy headers, credentials, or a custom host executable check.

Any need declaring an unrecognized `kind` (neither `spawn`, `tool`, `test-api`, nor `real`, and carrying no forbidden fields) fails closed like an unapproved `real` dependency: it is never auto-run and never approved by typing `y`, requiring explicit `--real <need>` and fresh per-run human verification.

## Observations

The native CLI supplies these observations to checkable commands. They are available as injected data in Prompt Space. They are neither CLI flags nor fields a repository can set.

| Observation | Shape |
|---|---|
| Project | `needs`, `parts` and `clauses` are the declarations above. `parts` and `clauses` correspond to `runtime_parts` and `proof_clauses`. |
| Host | `approved` records one-time repo approval. `auto_approve` records that the owner's skip-mode preference is active. `owner` is the path-independent canonical repository owner. `owner_approved` (bool, default `false`) records whether `owner` matches the signed auto-approve allow-list; skip mode requires `owner_approved: true`. `auto_approve_signed` (bool, default `false`) is true only when a PDD-server-signed passkey approval token is valid on this machine; skip mode requires `auto_approve_signed: true` for all need kinds. `interactive` is true when the owner can answer from a controlling terminal. `skip` suppresses questions even on a terminal. `repo` is the controller's canonical local approval identity. `tools` maps need IDs to `ready`, `missing`, or `unavailable-in-fallback` (installed on host but unusable inside Linux `locked-docker` fallback); `spawns` maps need IDs to `ready` or `missing`. `bwrap_apparmor_blocked` (bool, default `false`) records when Ubuntu/Linux AppArmor blocks `bwrap` and falls back to `locked-docker`. `unpinned_spawns` lists spawn need IDs whose image is unpinned or outside the signed approved set. `test_apis` maps `test-api` need IDs to `{ connected: bool, repo_linked: bool, server_signed: bool, approved_hosts: text[], approved_limits: { max_calls_per_run, max_calls_per_24h }, profile_limits?: { max_calls_per_run, max_calls_per_24h }, pdd_limits: { max_calls_per_run, max_calls_per_24h }, used_24h?: int, auth_mode? }`. `real_needs` maps `real` (or unrecognized) need IDs to `{ ready?: bool, used_24h?: int, approved_grant?: { target, max_calls_per_run, max_calls_per_24h?, expired } }`. `trust` is `trusted` (default) or `untrusted`. `platform` is `macos`, `linux`, or `windows`. `sandbox`, `vm_sandbox`, and `windows_sandbox` are `ready`, `unverified`, `unavailable`, or `self-test-failed` (`sandbox` defaults to `unverified`). `manifest` is `valid` or `invalid` when supplied. `proof_hashes` carries `{ recorded?, current? }` for offline proof freshness. |
| Manifest selection | For a validated manifest, `host.manifestNeeds` is the list of declared need IDs it allows. `host.manifestCommands` holds selected legacy bindings as `{id, binary, mode, clause, part}` records. `mode` is `read` or `write`. Each command ID is a run-scoped tool ID for readiness. The command's clause and part come from the selected Story's existing checks, with `app` as the legacy single-part ID. These are controller observations, not a new on-disk manifest schema. |
| Approval save | The controller accepts `{repo}` from the owner approval flow. `{ok: true}` confirms an owner-only approval saved for that identity outside the checkout. A later host observation for that identity reports `approved: true` until revoked. |
| Approvals queue | `approvals.queue` records an unapproved item `{ kind, need?, repo?, owner?, target?, host?, limits?, reason }` in the machine approval queue and returns `{ ok: true, queued: true }`. |
| Human auth verify | `human_auth.verify` prompts Touch ID, Windows Hello, or a browser passkey for `{ need, target, limits }` and returns `{ verified: bool, method?, reason? }`. Stdin text never satisfies this check. |
| Simulation | `evidence` is a list of observations for the current simulated stage. Each has `clause`, `part` and `status` (`passed` or `failed`). |
| Prior live proof | `priorLive` is `current` when all required prior live evidence still matches the selected inputs, `stale` when evidence exists but no longer matches, or `missing` when it is incomplete or absent. A changed source, selection, declarations, fixtures, engine, OS, tool identity, sandbox policy, manifest, or project check invalidates affected receipts. |
| Sandbox preparation | `state` is `ready`, `unavailable`, or `self-test-failed`, with `mode` (`os` or `vm`; required to equal `"vm"` when VM isolation is requested) and optional `agent_sandbox` (bool). |
| Sandbox run | `evidence` has the same clause/part/status shape. `attempts` is a list of observed blocks with `kind` (`host`, `tool`, `service`, `test-api`, or `real`), `target`, `disposition` (`undeclared`, `denied`, `cap_exceeded`, `host_unapproved`, or `real_unapproved`), and affected `clauses`. |
| Sandbox release | `ok` is true after successful run teardown. |

Missing input maps and arrays are empty. Every missing approval or trust boolean (`approved`, `auto_approve`, `owner_approved`, `auto_approve_signed`, `connected`, `repo_linked`, `server_signed`) defaults strictly to `false` (fail closed). Built-in `pdd_limits` on `test-api` are non-optional positive ceilings (`max_calls_per_run >= 1`, `max_calls_per_24h >= 1`). An absent need in `tools` or `spawns` is `missing`. Only `sandbox` defaults to `unverified`, and `trust` defaults to `trusted`. Missing prior live proof is `missing`. Native proof receipts are bound to the run, exact tested source and selection, and the clause and part that actually produced the evidence. The controller derives status from check execution under the selected mode. Command output, repository config, environment variables, `.env` files, hosted simulation, and copied reports cannot supply live evidence, approvals, or their own readiness.

## Local proof report

With `--json`, the CLI extends the existing `test` or `prove` JSON envelope with a `live_local` object and writes one object and a newline to stdout. Existing fields, including hosted `coverage` and branch receipts, retain their shapes. Doctor adds `checklist` directly to its existing report. Plain output names the same outcome and prints one row per clause, such as `sync | app: Live-local | worker: Live-local | Live-local`. CLI results use `exit_code`, `stdout` and `stderr`.

| Field | Meaning |
|---|---|
| `outcome` | `Simulated`, `Proved`, `Failed` or `Not proved`. |
| `coverage` | Clause ID to `{status, parts}`, with `parts` mapping every declared part ID to its displayed proof level. Clause and part order is by ID. |
| `hint` | `null` or `Run pdd test for local proof.` on successful `--mock` simulated tests with missing or stale required live evidence. |
| `reasons` | Optional map of clause ID to exact plain-English reason when that clause is `Not proved` (missing `real` approval, unconnected `test-api`, cap limit, queued approval, or stale proof hash). |
| `queued_approvals` | Optional list of queued approval descriptors added to `pdd approvals` during skip mode. |
| `sandbox_mode` | Optional isolation mode selected for the run: `os` or `vm`. |
| `agent_sandbox` | Optional boolean, `true` when `--agent-sandbox` wraps the coding agent inside the sandbox boundary. |
| `stale_hashes` | Optional sorted list of mismatched proof hash keys (`engine`, `fixtures`, `os`, `prompt`, `story`, `selection`, `sandbox_policy`). |
| `checklist` | On `doctor`, groups `automatic`, `once` and `optional` each contain unique, lexicographically ordered plain-text lines. This augments existing install health output and JSON. |

A required cell can show `Simulated`, `Live-local` or `Not proved`. The weakest required part determines the clause status in that order of increasing strength: `Not proved`, `Simulated`, `Live-local`. A real assertion failure is also counted separately in the command outcome. A sandbox denial, cap block, or missing human approval is an incomplete proof reason (`Not proved`, exit `3`), never a failed project assertion. Missing, mismatched, stale, or contradictory evidence does not count as passing proof.

## Connections and approvals

External test API credentials and skip-mode approvals stay outside repositories and outside the sandbox boundary.

| Record | Shape | Rules |
|---|---|---|
| `BuiltInPattern` | Map of host to regex string | Trusted `must_match` patterns built into PDD (`api.stripe.com`: `^(sk|rk)_test_`, `api.github.com`: `^(ghp_|github_pat_)`, `api.openai.com`: `^sk-test-`, `api.twilio.com`: `^SK_test_`). Never read from `pdd.json`. |
| `KeychainBinding` | `{ need, repo, hosts, approved_limits, auth_mode, pattern_source, server_signed, token_id, helper }` | Links one `test-api` secret and its Touch ID / server-signed host and cap approval (`server_signed: true`) to exactly one canonical `repo`. Stored via `helper: "signed-pdd-keychain"` (small signed OS keychain binary, never shared Python). `auth_mode` is `key`, `scoped_token` (narrow single-test-repo token for Go/static-TLS tools like `gh`), or `separate_login` (never copying host auth folders). `pattern_source` is `builtin` or `owner`. |
| `AutoApprovePolicy` | `{ enabled, owner?, server_signed?, path_independent? }` | Enabled once per machine via server-signed passkey / Touch ID (`server_signed: true`, `path_independent: true`, zero local signing key). Disabled without touch (`enabled: false`). Ignores `pdd.json`, `.env`, env vars, and prompts; forbids `--unsafe-no-sandbox`. |
| `ApprovalQueueItem` | `{ id, kind, repo?, owner?, need?, detail }` | Pending item queued by skip mode (`kind` is `owner`, `host`, `key`, `unpinned_image`, `higher_cap`, or `real`). Listed by `pdd approvals` and approved together with one server-signed passkey touch via `pdd approvals --approve`. |
| `ProxyDecision` | `{ allowed, reason, stripped_headers, injected_need, effective_caps, masked_log }` | Outside-sandbox proxy decision. `effective_caps` is `{ per_run, per_24h, remaining_24h }` using `min(repo, approved, profile, pdd)` for both `per_run` and `per_24h` (with non-optional positive `pdd_limits`). `stripped_headers` lists sorted lowercase auth headers removed from sandbox requests. `masked_log` replaces every occurrence of the secret with `[REDACTED]`. |

## Proof integrity and mutation

Offline proof hashes and weak-Story mutation checks guard against stale receipts and tautological Stories.

| Record | Shape | Rules |
|---|---|---|
| `ProofHashManifest` | `{ prompt, story, fixtures, engine, os, selection?, sandbox_policy? }` | Lowercase digests or canonical version/platform hashes bound to a proof receipt. Verified completely offline; any difference across the five required keys (`engine`, `fixtures`, `os`, `prompt`, `story`) or present optional keys marks the receipt `stale` and affected clauses `Not proved`. |
| `MutationRuleOutcome` | `{ id, rule, mutant_story_result }` | Outcome of removing one rule from a prompt and re-running its owning Story: `failed` (mutant killed), `passed` (mutant survived — weak Story), or `not_proved` (unevaluated). |
| `MutationCheckResult` | `{ status, outcome, exit_code, killed_rules, surviving_rules, unevaluated_rules, diagnostic }` | `status` is `strong` (`Proved`, exit `0`) when every rule is killed, `weak` (`Failed`, exit `1`) when any rule survives, or `not_proved` (`Not proved`, exit `3`) when zero rules survive and at least one rule is unevaluated. |
