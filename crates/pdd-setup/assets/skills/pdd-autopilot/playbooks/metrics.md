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

Run this from any folder. It writes only temporary files, never into the repository:

```sh
REPO=OWNER/REPO; BASE=main; DAYS=4; TZ_NAME=America/Los_Angeles; DAY_START_HOURS=9
LABEL=pdd:autopilot; SCOPE=autopilot            # SCOPE=all counts every PR
FETCH_SINCE=$(date -u -v-"$((DAYS + 2))"d +%Y-%m-%d 2>/dev/null || date -u -d "$((DAYS + 2)) days ago" +%Y-%m-%d)
JQ=$(mktemp); PRS=$(mktemp)
cat > "$JQ" <<'JQEOF'
def ap: (.headRefName | test("^pdd/(?:[^/]+/)?issue-[0-9]+(?:[-/].*)?$"; "i"))
     or ((.body // "") | test("(^|\n)- \\*\\*Break-It:\\*\\*") and test("(^|\n)- \\*\\*Blind Review:\\*\\*"))
     or (any(.labels[]?; (.name | ascii_downcase) == ($label | ascii_downcase)));
def bucket: (fromdateiso8601 - $shift) | localtime | strftime("%Y-%m-%d");
(($now - $shift) | localtime | strftime("%Y-%m-%d") + "T00:00:00Z" | fromdateiso8601) as $today
| [range($days - 1; -1; -1) | ($today - . * 86400) | strftime("%Y-%m-%d")] as $window
| (if $scope == "all" then . else map(select(ap)) end)
| map(. + {bucket: (.createdAt | bucket)}) as $prs
| (["Day", "Opened", "Merged", "In review", "Closed unmerged"] | @tsv),
  ($window[] as $d
   | ($prs | map(select(.bucket == $d))) as $in
   | [($d + "T00:00:00Z" | fromdateiso8601 | strftime("%Y-%m-%d %a")), ($in | length),
      ($in | map(select(.mergedAt != null)) | length),
      ($in | map(select(.state == "OPEN")) | length),
      ($in | map(select(.state == "CLOSED" and .mergedAt == null)) | length)] | @tsv)
JQEOF
gh pr list --repo "$REPO" --state all --limit 1000 --search "created:>=$FETCH_SINCE" \
  --json number,headRefName,body,labels,state,createdAt,mergedAt > "$PRS"
TZ="$TZ_NAME" jq -r --arg label "$LABEL" --arg scope "$SCOPE" --argjson days "$DAYS" \
  --argjson shift "$((DAY_START_HOURS * 3600))" --argjson now "$(date +%s)" -f "$JQ" "$PRS"
```

The query fetches two extra days, and the filter keeps exactly `DAYS` metrics days, the current one last, including days with zero PRs.

Regressions: revert commits on the base branch that name a matched, merged PR. `grep` finding nothing is a normal result, so the pipeline ends with `|| true`:

```sh
jq -r --arg label "$LABEL" --arg scope "$SCOPE" '
  def ap: (.headRefName | test("^pdd/(?:[^/]+/)?issue-[0-9]+(?:[-/].*)?$"; "i"))
       or ((.body // "") | test("(^|\n)- \\*\\*Break-It:\\*\\*") and test("(^|\n)- \\*\\*Blind Review:\\*\\*"))
       or (any(.labels[]?; (.name | ascii_downcase) == ($label | ascii_downcase)));
  .[] | select(.mergedAt != null) | select($scope == "all" or ap) | .number' "$PRS" | sort -u > "$PRS.merged"
git -C <checkout> fetch origin "$BASE" && \
git -C <checkout> log "origin/$BASE" --since="$FETCH_SINCE" --format=%s \
  | grep -E '^Revert' | grep -oE '#[0-9]+' | tr -d '#' | sort -u | comm -12 - "$PRS.merged" || true
rm -f "$JQ" "$PRS" "$PRS.merged"
```

The fallback has no issue pool and no ledger outcomes, and its day boundary can be one hour off on a daylight-saving change day. Say so under `Not proved:` when you report it.

## Classifier quality

Track `misclassified=<n>/<sample>` from each [triage-eval](triage-eval.md) round in `decisions.tsv` (`kind=triage-eval`). Report the latest value and its trend next to the PR table.

## Report shape

One short block per day or week: the table, the open `gates.md` questions, and one line on what changed in playbooks or rules. Link PRs by full URL.
