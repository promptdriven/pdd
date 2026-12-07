#!/usr/bin/env bash
# Prompt: prompts/cli/test-suite-queue.prompt.md
# Run on pdd-vm: scripts/vm-suite.sh <full commit SHA>. Logs stay outside the repo.
# The full suite of one pdd commit: cargo fmt, clippy -D warnings, cargo test, the JS tooling
# tests (`npm run test:tooling`: npm launcher, PyPI and release scripts) and the public evidence
# suite on the packed npm package with its native platform package (released pdd@latest is the
# base). It waits for its turn in vm-suite-lock.sh next to this script, runs with an empty HOME,
# and posts the `vm-suite` commit status with the summed counts.
set -euo pipefail

# `--steps RUN_DIR` is the suite body. vm-suite-lock.sh runs it in RUN_DIR/checkout.
if [[ ${1:-} == --steps ]]; then
  run_dir=$2
  results="$run_dir/results"
  : > "$results"
  step() { # step NAME COMMAND...: log the output to RUN_DIR/NAME.log, keep going on failure.
    local name=$1 status=0
    shift
    echo "== $name: $*"
    "$@" > "$run_dir/$name.log" 2>&1 || status=$?
    tail -n 40 "$run_dir/$name.log"
    echo "$name $status" >> "$results"
    echo "== $name exit $status"
    return "$status"
  }
  step fmt cargo fmt --all --check || true
  step clippy cargo clippy --locked --workspace --all-targets -- -D warnings || true
  step cargo-test cargo test --locked --workspace --no-fail-fast || true
  if step npm-ci npm ci --ignore-scripts --no-audit --no-fund; then
    step js-tooling npm run --silent test:tooling || true
  fi
  native="$run_dir/native/linux-$(uname -m | sed 's/aarch64/arm64/;s/x86_64/x64/')"
  platform=${native##*/}
  release="${CARGO_TARGET_DIR:-target}/release"
  stage() {
    cargo build --locked --release --bin pdd --bin pdd-codex --bin pdd-claude --bin pdd-agy \
      && mkdir -p "$native" "$run_dir/pkg" "$run_dir/base" \
      && cp "$release"/{pdd,pdd-codex,pdd-claude,pdd-agy} "$native/" \
      && node scripts/stage-native-packages.mjs --native-dir "$run_dir/native" --out-dir "$run_dir/stage" --platforms "$platform" \
      && npm pack --ignore-scripts --pack-destination "$run_dir/pkg" \
      && node scripts/evidence/with-local-native.mjs "$run_dir"/pkg/*.tgz "$run_dir/cand/pdd.tgz" "$run_dir"/stage/npm-platform/*.tgz \
      && npm pack @promptdriven/pdd@latest --pack-destination "$run_dir/base"
  }
  if step native-package stage; then
    step evidence node scripts/evidence-run.mjs --suite scripts/evidence/public.suite.mjs \
      --base "$(ls "$run_dir"/base/*.tgz)" --cand "$run_dir/cand/pdd.tgz" --out "$run_dir/evidence-rows.json" || true
  fi
  exit 0
fi

if [[ $# != 1 || ! $1 =~ ^[0-9a-fA-F]{40}$ ]]; then
  echo 'Usage: scripts/vm-suite.sh <full commit SHA>' >&2
  exit 2
fi
requested=${1,,}
script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
lock_runner="$script_dir/vm-suite-lock.sh"
if [[ ! -x $lock_runner ]]; then
  echo "vm-suite: lock runner not found or not executable: $lock_runner" >&2
  exit 1
fi
"$lock_runner" --check
run_dir=$(mktemp -d "${TMPDIR:-/tmp}/pdd-vm-suite.XXXXXX")
echo "VM suite logs: $run_dir"
trap 'rm -rf "$run_dir/checkout" "$run_dir/home" "$run_dir/state" "$run_dir/tmp"' EXIT
git init --quiet "$run_dir/checkout"
cd "$run_dir/checkout"
git remote add origin https://github.com/promptdriven/pdd.git
git fetch --quiet --no-tags --depth=1 origin "$requested"
git checkout --quiet --detach FETCH_HEAD
tested=$(git rev-parse --verify HEAD)
test "$tested" = "$requested"
test -z "$(git status --porcelain)"
mkdir "$run_dir/home" "$run_dir/state" "$run_dir/tmp"

# The suite gets an empty HOME and state and no caller credentials. Cargo, rustup and the npm
# cache stay the caller's, so the toolchain and downloads are reused; builds share one target folder.
cargo_home=${CARGO_HOME:-$HOME/.cargo}
# The tested commit's own steps run when its script has them; older commits use this script's steps.
steps_script="$script_dir/vm-suite.sh"
if grep -q -- '--steps RUN_DIR' scripts/vm-suite.sh 2>/dev/null; then steps_script="$PWD/scripts/vm-suite.sh"; fi
printf -v suite 'env -i PATH=%q HOME=%q PDD_STATE_DIR=%q TMPDIR=%q LANG=C.UTF-8 TERM=dumb CI=1 CARGO_HOME=%q RUSTUP_HOME=%q CARGO_TARGET_DIR=%q npm_config_cache=%q PDD_NO_UPDATE_CHECK=1 bash %q --steps %q' \
  "$cargo_home/bin:$PATH" "$run_dir/home" "$run_dir/state" "$run_dir/tmp" "$cargo_home" \
  "${RUSTUP_HOME:-$HOME/.rustup}" "${PDD_VM_SUITE_TARGET_DIR:-$HOME/.cache/pdd-vm-suite/target}" \
  "$HOME/.npm" "$steps_script" "$run_dir"
suite_result=0
SUITE="$suite" "$lock_runner" > "$run_dir/suite.log" 2>&1 || suite_result=$?

# Sum the counts of every step: cargo `test result:` lines, the TAP footer of the JS tests and the
# evidence verdict. A step without counts (fmt, clippy, npm ci, packaging) counts as one check.
if [[ ! -s $run_dir/results ]]; then
  echo "vm-suite: the suite did not run (exit $suite_result); no vm-suite status posted. See $run_dir/suite.log" >&2
  exit 1
fi
passed=0 failed=0 skipped=0
while read -r name status; do
  log="$run_dir/$name.log"
  case $name in
    cargo-test) read -r p f s < <(awk '/^test result:/ { for (i = 1; i <= NF; i++) { if ($(i+1) ~ /^passed/) p += $i; if ($(i+1) ~ /^failed/) f += $i; if ($(i+1) ~ /^ignored/) s += $i } } END { print p+0, f+0, s+0 }' "$log") ;;
    js-tooling) read -r p f s < <(awk '/^# pass / { p = $3 } /^# fail / { f = $3 } /^# cancelled / { f += $3 } /^# skipped / { s = $3 } /^# todo / { s += $3 } END { print p+0, f+0, s+0 }' "$log") ;;
    evidence) read -r p f s < <(sed -n 's/^Verdict: .*(pass=\([0-9]*\), fail=\([0-9]*\), not-proved=\([0-9]*\)).*/\1 \2 \3/p' "$log" | tail -n 1) ;;
    *) p=0 f=0 s=0 ;;
  esac
  p=${p:-0} f=${f:-0} s=${s:-0}
  # A failed step with no failed count (a build error, or a not-proved evidence verdict) still fails.
  if [[ $status != 0 && $f == 0 ]]; then f=1; fi
  if [[ $status == 0 && $p == 0 && $f == 0 && $s == 0 ]]; then p=1; fi
  passed=$((passed + p)) failed=$((failed + f)) skipped=$((skipped + s))
  echo "vm-suite: $name exit $status: $p passed, $f failed, $s skipped"
done < "$run_dir/results"
# A timeout or a lock failure fails the run even when every finished step passed.
note=""
if [[ $suite_result != 0 ]]; then
  if [[ $failed == 0 ]]; then failed=1; fi
  note=" (suite exit $suite_result)"
fi
total=$((passed + failed + skipped))
state=failure
if [[ $suite_result == 0 && $failed == 0 ]]; then
  state=success
fi
# HOME and authentication remain the caller's, not the isolated suite's.
gh api --method POST "repos/promptdriven/pdd/statuses/$tested" \
  -f context=vm-suite -f state="$state" \
  -f description="$passed/$total, $failed failed$note" > "$run_dir/status.json"
echo "vm-suite: $state, $passed/$total, $failed failed$note ($tested)"
test "$state" = success
