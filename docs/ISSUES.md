# Filing & Triaging Issues for PDD

A clear, reproducible issue is one of the fastest ways to improve PDD. Both humans and coding agents use this guide so every report lands with the facts maintainers need on the first pass.

---

## Quick start: where to file & which template to pick

### Where to file

| What you have | Where to go |
|---|---|
| Bug or enhancement in the `pdd` CLI, `/pdd` or `/autopilot` skills, npm/PyPI launchers, or docs | **This repo** (`promptdriven/pdd`) |
| Prompt Interpreter or PDD Cloud command failure (unsure if client or hosted service?) | **This repo** with `pdd -VV` and exact output — maintainers will triage and route it |
| Hosted PDD Cloud / Prompt Interpreter billing, access, or account questions | [promptdriven.ai/login](https://promptdriven.ai/login), [Access](../README.md#access), or [Discord](https://discord.gg/Yp4RTh8bG7) |
| **Suspected security vulnerability, credential leak, or approval-gate bypass** | **Private only — never a public issue:** [GitHub Security Advisory](https://github.com/promptdriven/pdd/security/advisories/new) or **security@promptdriven.ai** ([`SECURITY.md`](https://github.com/promptdriven/pdd/blob/main/SECURITY.md)) |
| Bug inside your own app built with PDD | Run `/pdd` (`$pdd` in Codex) in your repository |
| General questions, workflows, or open-ended ideas | [GitHub Discussions](https://github.com/promptdriven/pdd/discussions) or [Discord](https://discord.gg/Yp4RTh8bG7) |

### Which template to pick

| Template | Use when |
|---|---|
| [**Bug report**](https://github.com/promptdriven/pdd/issues/new?template=bug.yml) | A `pdd` command, skill, Prompt Interpreter client call, or doc fails or gives a wrong result |
| [**Feature / Prompt Space proposal**](https://github.com/promptdriven/pdd/issues/new?template=feature.yml) | You want a new capability, CLI improvement, Prompt Space contract change, or doc upgrade |
| [**Question / Discussion**](https://github.com/promptdriven/pdd/discussions) | You want usage help, feedback on an idea, or troubleshooting before filing an issue |

---

## Before you file (30-second check)

1. **Check your `pdd` version:**
   ```sh
   pdd --version
   ```
   | Output | Next step |
   |---|---|
   | `0.2.x` (or `0.1.x`) | Continue below. If behind the latest release, run `pdd update` and re-test first. |
   | `pdd, version 0.0.x` | That is the retired Python `pdd` shadowing the Rust binary on your `PATH`. See [Two pdd commands on one machine](TROUBLESHOOTING.md#two-pdd-commands-on-one-machine) or [Install](../README.md#install) instead of filing here. |
   | `command not found` | Install `pdd` from [Install](../README.md#install). |

2. **Check docs and open issues:**
   - Skim [Troubleshooting](TROUBLESHOOTING.md) and [Known limits](USAGE.md#12-known-limits).
   - Search open issues before opening a duplicate:
     ```sh
     gh issue list -R promptdriven/pdd --state open --search "serve 404"
     ```
   - If an open issue already matches, add any missing facts as a comment there. If unsure, open a new issue and note `Maybe related to #123`.

---

## What makes an issue get fixed fast

Ground every fact in a real run — never guess version numbers or paraphrase error messages.

### 1. Environment snapshot

Run these and paste the verbatim output (scrubbing your username from paths to `~/`):

```sh
pdd --version
pdd -VV
pdd doctor      # essential for setup, PATH, auth, MCP, or TLS issues
node -v         # needed for npm launcher, hosted interpreter, and Client JIT (>= 22.16.0)
uname -sr       # on macOS, also run: sw_vers -productVersion
```

Also include your **coding agent** (and version if relevant): **Codex**, **Claude Code**, **Antigravity**, or **terminal only (`none`)**.

### 2. Minimal repro & exact output

- **Goal & exact command:** one sentence on what you wanted to do, plus the exact command you ran.
- **Verbatim output & exit code:** full output copied as text, plus `echo $?` right after.
- **Minimal prompt / Story:** the smallest file shape that reproduces the problem (for example, one `prompts/*.prompt.md`, one `user_stories/*.md`, and one `tests/*.json`). Run `pdd test --files` to see the exact files a check uploads.
- **Expected behavior & how to verify:** what should happen instead, and the concrete command, Story, or test that proves the fix works.
- **Runtime ID (when relevant):** a request ID printed by `pdd`, or a `pdd test` report link (`.../r/...`) *only if you intend to share it publicly*. For Autopilot or metrics issues, include the issue number, `pdd autopilot --json` (paths scrubbed), `pdd metrics --window 24h --json`, and `git --version`.
- **Keep facts separate from guesses:** put observed output under **What happened** and any hypothesis or code pointer under **Suspected cause or proposed direction (optional)**.

### 3. Scrub secrets and personal data before posting

Issues and comments are public. Check every line and remove:

- Tokens, passwords, API keys, and any `gh auth token` output
- **Prompt Interpreter session links (`.../s/...`)** — anyone with a session link can use the session and spend its calls
- Private repository names, internal hostnames, private links, and private source code
- Personal data (PII): emails, names, and usernames in local paths (write `~/my-app`, not `/Users/alex/my-app`)

---

## How PDD issues move from report to verified PR

Understanding the lifecycle helps you know what happens after you hit **Submit**:

```mermaid
flowchart LR
    File["1. Issue Filed"] --> Triage["2. Triage & Scope"]
    Triage --> Prompt["3. Prompt Space"]
    Prompt --> Code["4. Code Space"]
    Code --> Review["5. Blind Review & PR"]
```

1. **Triage & alignment:** Maintainers check for duplicates, verify fit with [`PRD.md`](https://github.com/promptdriven/pdd/blob/main/PRD.md) and [`product/plan.md`](https://github.com/promptdriven/pdd/blob/main/product/plan.md#product-decisions), and route hosted or cross-repo work cleanly.
   - *Planning to implement the issue yourself?* Comment with your target date (`YYYY-MM-DD`) and a short plan per [Claiming an issue](../CONTRIBUTING.md#claiming-an-issue-target-date-required) so a maintainer can assign it to you.
2. **Prompt Space first:** For behavior changes and new features, contributors update the owning `prompts/*.prompt.md`, `user_stories/*.md`, and scenario JSON first, run `pdd draw --check`, `pdd lint`, `pdd test`, and live preview (`pdd .`), and confirm the spec and passing results themselves before moving straight into Code Space. *(If Prompt Interpreter checks fail or access is unavailable, stop and report the blocker instead of skipping ahead without proof. A staged Prompt Space PR is optional for early alignment on a major breaking/public-contract change, never required; pure docs fixes and pure code bugs where the prompt is already right move straight to verification and code.)*
3. **Code Space verification:** Code is implemented against the verified prompts and Stories, tested with `cargo test` and `npm test`, verified on the real built `pdd` binary, and checked with `pdd prove` (plus `pdd prove contrast` for bugs so the defect is proved failing before the fix).
4. **One complete, verified PR & blind review:** Contributors open a single complete PR containing prompts, cards, Stories, tests, and code. Maintainers and a read-only audit review the final PR against [`REVIEW.md`](https://github.com/promptdriven/pdd/blob/main/REVIEW.md), CI runs the full offline suite, and a maintainer merges it (`Closes #N`).

---

## Filing with `gh` (for terminal users & coding agents)

Coding agents follow the exact same rules as people: ground every fact in real command output, ask the person whenever a fact is unknown, scrub secrets, and show the final title and body for confirmation before posting.

1. Use one cohesive problem or enhancement per issue.
   - **Bug title:** `[Bug] <what you ran and what failed in plain words>` (no guessed cause in the title).
   - **Enhancement title:** `[Enhancement] <concrete user-visible outcome>`.
2. Write the scrubbed body to a temporary file outside the repo and submit with `gh` (omit `--label` so anyone can file without triage permissions):
   ```sh
   gh issue create -R promptdriven/pdd --title "<title>" --body-file /tmp/pdd-issue.md
   ```
3. To add details to an existing issue instead:
   ```sh
   gh issue comment 123 -R promptdriven/pdd --body-file /tmp/pdd-comment.md
   ```

<details>
<summary><b>Markdown headings matching the GitHub issue forms</b></summary>

#### Bug report body (matches [`bug.yml`](https://github.com/promptdriven/pdd/blob/main/.github/ISSUE_TEMPLATE/bug.yml))

~~~markdown
### pdd version and doctor output
Output of `pdd --version` (or `pdd -VV`) and relevant lines from `pdd doctor`.

### What you did
One sentence on your goal, followed by the exact command:
```sh
<exact command>
```

### What happened
```
<verbatim output>
```
Exit code: <N>

### Expected behavior & how to verify
What should happen instead, plus the exact command, Story, or test that proves the fix works.

### Runtime link or run ID
Request ID or `pdd test` report link (`.../r/...`, only with consent). Write "none" if none.

### Smallest reproducible example
Minimal repo or prompt/Story/test shape that reproduces the bug.

### Suspected cause or proposed direction (optional)
Optional hypothesis with file/line evidence, separate from observed facts.

### OS
macOS 15.3 / Ubuntu 24.04

### Node version
Output of `node -v` (or "not installed" for an offline Rust CLI issue).

### Agent
Codex, Claude Code, Antigravity (with version), or "none" (terminal only).

### Target date (optional — only if claiming)
Leave blank unless claiming (`YYYY-MM-DD` + brief plan, plus a claim comment after submitting).

### Before you submit
- [ ] I searched open issues and checked Troubleshooting / product scope to avoid duplicates.
- [ ] All versions, commands, and outputs above come from real runs (no invented facts).
- [ ] No tokens, Prompt Interpreter session links (`.../s/...`), private repo links, or personal data are included.
~~~

#### Feature / Prompt Space proposal body (matches [`feature.yml`](https://github.com/promptdriven/pdd/blob/main/.github/ISSUE_TEMPLATE/feature.yml))

~~~markdown
### Problem or goal
The concrete user or agent workflow that is blocked or painful today, grounded with real command output if applicable.

### PRD & scope alignment
How this fits `PRD.md` and `product/plan.md` (`## Product Decisions`), and whether it extends an existing command/flag or proposes a new public contract or default.

### Expected behavior & how to verify
Concrete acceptance criteria (what "done" looks like) and exact commands, Stories, or tests that prove the change works.

### Proposed direction / scope (optional)
Suggested UX/CLI shape, affected prompts or crates (if known), alternatives considered, and non-goals.

### pdd version
Output of `pdd --version` if relevant (for example `0.2.12`).

### Target date (optional — only if claiming)
Leave blank unless claiming (`YYYY-MM-DD` + brief plan, plus a claim comment after submitting).

### Before you submit
- [ ] I searched open issues and checked `PRD.md` and `product/plan.md` alignment.
- [ ] I included clear acceptance criteria and how to verify the change.
- [ ] No tokens, Prompt Interpreter session links (`.../s/...`), private repo links, or personal data are included.
~~~

</details>

---

## Examples

### A great bug report

*(Illustrative shape — replace placeholders with verbatim output from your run.)*

**Title:** `[Bug] pdd --serve returns 404 for a GET route declared in my prompt`

~~~markdown
### pdd version and doctor output
```
PDD CLI: 0.2.12
pdd doctor (0.2.12)
Healthy: no actionable issues found.
```

### What you did
Served a single-route HTTP API prompt locally and requested its declared route with `curl`.

```sh
# Terminal 1
pdd my-story --serve 8091

# Terminal 2
curl -i http://127.0.0.1:8091/api/items
```

### What happened
```
HTTP/1.1 404 Not Found
<verbatim headers and body>
```
`curl` exit code: `0`. The prompt declares `GET /api/items` under `## Interface`, and `pdd test my-story` passes.

### Expected behavior & how to verify
- `GET http://127.0.0.1:8091/api/items` returns `HTTP/1.1 200 OK` with the JSON list declared in the prompt.
- Verify by serving the single-route fixture with `pdd my-story --serve 8091`, confirming `200 OK` + expected JSON, and adding an automated test for single-route prompts.

### Runtime link or run ID
none

### Smallest reproducible example
One `prompts/items.prompt.md` declaring `GET /api/items`, one `user_stories/my-story.md` with 1 criterion, and `tests/my-story.json`.

### Suspected cause or proposed direction (optional)
Single-route prompts may be missed by the HTTP route matcher in `crates/pdd-runtime` or `@promptdriven/runtime-client`. Keep `--serve` flags and `127.0.0.1` binding unchanged.

### OS
macOS 15.3

### Node version
v22.16.0

### Agent
none (terminal only)
~~~

### A great feature / Prompt Space proposal

**Title:** `[Enhancement] Support a --quiet summary mode in pdd doctor`

~~~markdown
### Problem or goal
In CI logs and shell hooks, `pdd doctor` prints its full diagnostic table on every run, and `pdd doctor --help` only exposes `--json`. Goal: let scripts print just the final status line (or actionable lines when unhealthy) while keeping existing exit codes.

### PRD & scope alignment
Fits `PRD.md` and `product/plan.md`: extends read-only `pdd doctor` with zero new top-level verbs, changed defaults, or extra network calls. Proposes one new flag (`--quiet`), flagged here for maintainer review.

### Expected behavior & how to verify
- `pdd doctor --quiet` prints only the final status line on exit `0`, or only actionable issue lines + the final status line on exit `1`. Default `pdd doctor` and `pdd doctor --json` stay unchanged.
- Verify with `cargo test --locked -p pdd-setup` (healthy, incomplete, unhealthy cases), real `./target/debug/pdd doctor --quiet` exit-code parity, and `cargo test --locked -p pdd-cli --test docs`.

### Proposed direction / scope (optional)
Update `product/plan.md`, `prompts/cli/doctor.prompt.md`, and its Story/tests in Prompt Space before wiring `--quiet` in `crates/pdd-cli` and `crates/pdd-setup`. Non-goal: changing `--json` output.

### pdd version
0.2.12
~~~

### What to avoid

**Title:** `pdd test broken, retry bug in runtime bridge`

```text
pdd does not work. The retry code is wrong. Also previews are slow,
and the README has a typo. My token is ghp_... if you need it.
```

Why this stalls triage:

- The title guesses a cause instead of stating what happened.
- Missing `pdd --version`, exact command, verbatim output, exit code, and verification criteria.
- Mixes three unrelated topics into one issue.
- Leaks a token — if a secret is ever posted, revoke it immediately.
