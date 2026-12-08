# Triage eval — improve the classifier until it is right

Goal: run [triage](triage.md) over many issues, find wrong buckets, fix the **rules**, and repeat until there are zero wrong buckets. The eval is read-only on GitHub. It edits only the rules file on a topic branch.

## 1. Sample

- Up to 40 open issues: `gh issue list --state open --limit 40 --json number,title,labels`.
- With more than 40, take the 15 newest, the 15 oldest, and 10 at random, so old and new styles both appear.
- Add any issue a person flagged as wrongly classified before.

## 2. Classify in parallel, read-only

Run `triage.md` once per issue in fresh read-only helpers (at most 6 at a time). Each helper gets only the issue number, the trusted rules from `origin/<base>`, and the repository path. Print one table:

```text
#    class         mode          rationale (one line)
412  ready         bug           parser drops trailing CRLF; repro in body
415  cross-repo    -             hosted dashboard code, not in this repository
```

## 3. Flag

The person, or a reviewer from a different model family, marks each wrong row as `#N expected=<class> why=<one line>`. A reviewer may flag rows but must not change the rules. Store the flags in the run's `decisions.tsv` with `kind=triage-eval`.

## 4. Fix the rules, not the row

For each flag, find the general rule that would have produced the right class, and write it once:

- Repository-specific rule → `.pdd/autopilot/triage.md` (start from [the template](../templates/triage.md)).
- General rule that holds in every repository → propose a change to this playbook upstream.

Never add a rule that names one issue number. Never loosen the trust rules. Prefer one short rule that fixes several flags.

## 5. Re-run until zero

Re-run step 2 on the flagged issues **and** a fresh random 10. For this eval only, the helpers load the **candidate** rules from the topic branch commit (`git show <topic_sha>:.pdd/autopilot/triage.md`) and label the table `candidate rules at <topic_sha>`. Real triage keeps loading rules from `origin/<base>` until a person merges the change. Stop when the flagged rows are right and no new wrong row appears. Open one PR with the rules change. Its body lists each flag, the rule that fixed it, and `Not proved:` for anything the sample did not cover. The rules file is a protected path, so a person merges it.

Report `misclassified=<n>/<sample>` per round. [metrics](metrics.md) tracks this number over time.
