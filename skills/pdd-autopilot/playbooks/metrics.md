# Metrics — daily and weekly numbers for one or many repositories

Metrics are read-only. They report facts with no targets or pass/fail labels.

## How Autopilot PRs are found

A PR counts as an Autopilot PR when at least one of these holds:

1. Its branch matches `pdd/issue-<N>-<slug>` (pattern `^pdd/(?:[^/]+/)?issue-\d+(?:[-/].*)?$`, any case).
2. Its body has a line starting with `- **Break-It:**` **and** a line starting with `- **Blind Review:**`.
3. It has the Autopilot label (default `pdd:autopilot`).
4. Its number is in the local Autopilot ledger that `pdd autopilot` writes (and `pdd autopilot record`, where that command exists).

[autopilot-full](autopilot-full.md#pr-body-contract) keeps signals 1 and 2 on every PR, so the numbers work with or without the ledger.

## With `pdd` installed (preferred)

```sh
pdd metrics                                   # current repository, defaults from WORKFLOW.md
pdd metrics --repo OWNER/A --repo OWNER/B     # several repositories
pdd metrics --tz America/Los_Angeles --day-start 09:00 --days 4
pdd metrics --weeks 4 --markdown              # weekly, ready to paste
pdd metrics --json                            # schema pdd.metrics.v1
```

Defaults come from the `metrics:` block of the trusted `WORKFLOW.md` on `origin/<base>` (`timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope`), then from `~/.config/pdd/machine.json`. Command-line flags win. Add `--scope all` to count every PR, not only Autopilot PRs.

## Without `pdd` (portable `gh` + `jq` fallback)

Save this filter as `autopilot-metrics.jq`:

```jq
def ap: (.headRefName | test("^pdd/(?:[^/]+/)?issue-[0-9]+(?:[-/].*)?$"; "i"))
     or ((.body // "") | test("(^|\n)- \\*\\*Break-It:\\*\\*") and test("(^|\n)- \\*\\*Blind Review:\\*\\*"))
     or (any(.labels[]?; (.name | ascii_downcase) == ($label | ascii_downcase)));
def day: (fromdateiso8601 - $shift) | localtime | strftime("%Y-%m-%d %a");
map(select(ap))
| group_by(.createdAt | day)
| (["Day", "Opened", "Merged", "In review", "Closed unmerged"] | @tsv),
  (.[] | [(.[0].createdAt | day), length,
          (map(select(.mergedAt != null)) | length),
          (map(select(.state == "OPEN")) | length),
          (map(select(.state == "CLOSED" and .mergedAt == null)) | length)] | @tsv)
```

Run it per repository:

```sh
DAYS=4; TZ_NAME=America/Los_Angeles; DAY_START_HOURS=9; LABEL=pdd:autopilot
SINCE=$(date -u -v-"${DAYS}"d +%Y-%m-%d 2>/dev/null || date -u -d "${DAYS} days ago" +%Y-%m-%d)
gh pr list --repo OWNER/REPO --state all --limit 1000 --search "created:>=$SINCE" \
  --json number,headRefName,body,labels,state,createdAt,mergedAt \
| TZ="$TZ_NAME" jq -r --arg label "$LABEL" --argjson shift $((DAY_START_HOURS * 3600)) -f autopilot-metrics.jq
```

Regressions: count base-branch commits whose first line starts with `Revert` and names `(#<PR>)` of a matched PR:

```sh
git fetch origin <base> && git log origin/<base> --since="$SINCE" --format=%s | grep -E '^Revert .*\(#[0-9]+\)'
```

The fallback has no issue pool and no ledger outcomes. Say so under `Not proved:` when you report it.

## Classifier quality

Track `misclassified=<n>/<sample>` from each [triage-eval](triage-eval.md) round in `decisions.tsv` (`kind=triage-eval`). Report the latest value and its trend next to the PR table.

## Report shape

One short block per day or week: the table, the open `gates.md` questions, and one line on what changed in playbooks or rules. Link PRs by full URL.
