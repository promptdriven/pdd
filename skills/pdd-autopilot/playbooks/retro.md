# Retro — learn from each run, change playbooks only through review

Autopilot records what slowed it down, keeps a list of traps for each repository, and turns repeated friction into a small PR that a person reviews. It never changes a playbook, a rule file, or an installed skill on its own.

Both files live in `$STATE` (`SKILL.md` step 5), outside every repository, and last across runs.

## 1. Record friction

Append one line to `$STATE/retro-log.jsonl` when the run hits friction: a tool bug, a false positive in triage or review, an account or seat that keeps failing, a PR that bounces between review rounds, a flaky check, or a manual workaround. Do it when it happens, and check at the end of the run that nothing is missing.

```sh
jq -nc --arg run "$(basename "$RUN")" --arg key "<short-slug>" --arg area "<triage|pick|build|review|ci|tooling|accounts>" \
  --arg symptom "<what went wrong>" --arg workaround "<what got past it>" --arg fix "<the change that prevents it>" \
  '{date: (now | todate), run: $run, key: $key, area: $area, symptom: $symptom, workaround: $workaround, proposed_fix: $fix}' \
  >> "$STATE/retro-log.jsonl"
```

`key` names the friction in a few words (for example `shared-build-folder`). Use the same key when the same friction comes back. Redact tokens, private hosts, and personal addresses: an entry can end up in a public PR.

## 2. Keep repository traps

`$STATE/known-pitfalls.md` lists the concrete traps of this repository, one line each:

```markdown
- Each worktree keeps its own build output. One shared `CARGO_TARGET_DIR` mixes base and head builds. (seen 2026-01-05)
```

Add a line when a trap costs a unit a round or a rerun. The Lead pastes the file verbatim into every owner spawn (`SKILL.md` step 6). Remove a line once a playbook, a repository rule, or a check covers the trap.

## 3. Propose the fix

Find friction that came back in two or more runs and has no proposal yet:

```sh
jq -sr 'group_by(.key)[]
  | select((map(.run) | unique | length) >= 2 and all(.[]; .pr == null))
  | "\(.[0].key)\t\(length) times\t\(.[-1].proposed_fix)"' "$STATE/retro-log.jsonl"
```

For each key (or when the person asks), draft one small PR with the fix:

- a trap of this repository → `.pdd/autopilot/triage.md`, `REVIEW.md`, `WORKFLOW.md`, a test, or a check in this repository;
- a gap in this skill → its playbook, in the repository that publishes the skill. Ask the person before you open a PR or an issue outside this repository.

The PR runs in `observe` mode: open it as a draft, say which runs hit the friction, and leave it for a person. Never merge it. Then append the same `key` with `"pr": "<PR URL>"`, so the next run does not propose it again.
