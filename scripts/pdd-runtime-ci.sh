#!/usr/bin/env bash
set -euo pipefail

# The runtime client's offline inventory knows which executable steps reach
# native-only prompts. Use the same discovery and preflight as paid checks.
inventory() {
  local output=$1
  shift
  local status=0
  pdd test --files --json "$@" > "$output" 2> "$output.log" || status=$?
  if [[ $status != 0 && $status != 4 ]]; then
    cat "$output.log" >&2
    return "$status"
  fi
  jq -e '(.rows | type == "array") and (.exit_code == 0 or .exit_code == 4)' "$output" >/dev/null
}

select_checkable() {
  local output=$1
  shift
  inventory "$output.inventory" "$@"
  jq -ne --slurpfile inventory "$output.inventory" --args '
    $inventory[0] |
    if (($ARGS.positional - [.rows[].test]) | length) > 0 then
      error("Affected tests are missing from the runtime inventory")
    else
      [.rows[] | select((.native_only // []) | length == 0) | .test] | unique
    end
  ' -- "$@" > "$output"
}

report_links() {
  printf '\n### Hosted Runtime reports\n\n'
  jq -sr '
    [.[] | (.report_url, .rows[]?.report_url) | strings |
      select(test("^https://runtime[.]promptdriven[.]ai/r/[A-Za-z0-9_-]+/?$"))]
    | unique[] | "- " + .
  ' "$@"
}

case "$1" in
  select)
    shift
    select_checkable "$@"
    ;;
  hygiene)
    dir=$(mktemp -d "$RUNNER_TEMP/pdd-hygiene.XXXXXX")
    trap 'git worktree remove --force "$dir/base" >/dev/null 2>&1 || true; rm -rf "$dir"' EXIT
    git worktree add --detach "$dir/base" "$2"
    inventory "$dir/head.json"
    (cd "$dir/base" && inventory "$dir/base.json")
    pdd lint --json > "$dir/head-lint.json"
    (cd "$dir/base" && pdd lint --json > "$dir/base-lint.json")
    jq -ne --slurpfile base "$dir/base.json" --slurpfile head "$dir/head.json" \
      --slurpfile base_lint "$dir/base-lint.json" --slurpfile head_lint "$dir/head-lint.json" '
      def native_entries:
        [.rows[] | .test as $test | .native_only[]? | [$test, .path]];
      def closure_warnings:
        [.findings[] | select(.message | startswith("large Story closure:")) | .message];
      (($head[0] | native_entries) - ($base[0] | native_entries)) as $native |
      (($head_lint[0] | closure_warnings) - ($base_lint[0] | closure_warnings)) as $closures |
      if ($native + $closures | length) == 0 then true
      else error({new_native_only_story_entries: $native, new_large_story_closure_warnings: $closures})
      end'
    ;;
  check)
    mode=$2
    selected=$3
    report=$4
    jq -j '.[] | . + "\u0000"' "$selected" > "$selected.args"
    mapfile -d '' -t tests < "$selected.args"
    if (( ${#tests[@]} == 0 )); then
      echo "::error::The hosted check needs at least one checkable scenario."
      exit 1
    fi

    status=0
    if [[ $mode == pr ]]; then
      pdd test "${tests[@]}" --json --timeout 15 --batch-timeout 25 \
        --max-total-calls 200 --fail-fast --maintenance-timeout 60 > "$report" || status=$?
    else
      pdd test "${tests[@]}" --fresh --json --max-total-calls 600 \
        --batch-timeout 45 --maintenance-timeout 60 > "$report" || status=$?
    fi
    if [[ ! -s $report ]]; then
      jq -n --argjson exit_code "$status" '{exit_code: $exit_code, rows: [], message: "No Hosted Runtime report was returned."}' > "$report"
    fi
    reports=("$report")
    if [[ $mode == pr && ( $status == 3 || $status == 5 ) ]]; then
      echo "::notice::Hosted check returned $status. Retrying the selected Stories once with --lf."
      retry="$report.retry.json"
      reports+=("$retry")
      status=0
      pdd test "${tests[@]}" --lf --json --timeout 15 --batch-timeout 25 \
        --max-total-calls 100 --fail-fast --maintenance-timeout 60 > "$retry" || status=$?
    fi
    report_links "${reports[@]}" >> "$GITHUB_STEP_SUMMARY"
    if (( status != 0 )); then
      echo "::error::Hosted check exited $status. See the workflow summary for available reports."
      exit "$status"
    fi
    # A retry can report only the failures it retried. Keep the last verdict
    # for each test and require complete passing coverage of the original set.
    jq -es --slurpfile selected "$selected" '
      reduce (.[].rows[]?) as $row ({}; .[$row.test] = $row) |
      . as $latest |
      all($selected[0][]; $latest[.] |
        .state == "passed" and ((.refusals // []) | length == 0)
        and ((.not_checked // []) | length == 0))
    ' "${reports[@]}"
    ;;
  *)
    echo "Use pdd-runtime-ci.sh select, hygiene or check." >&2
    exit 2
    ;;
esac
