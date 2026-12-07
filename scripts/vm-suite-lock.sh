#!/usr/bin/env bash
# Prompt: prompts/cli/test-suite-queue.prompt.md
# Shared full-suite lock: one suite at a time on this machine, waiting callers queue on the lock.
# Usage: cd <clone> && SUITE='<command>' <pdd checkout>/scripts/vm-suite-lock.sh > <log> 2>&1
# PDD_VM_SUITE_LOCK is the lock file that the jobs on the VM share. It must be an absolute path
# in a folder that exists. Default: ~/.local/state/pdd/vm-suite/fullsuite.lock (made if missing).
# The queued/started/finished lines also go to LOCK.history. SUITE runs with `bash -c` and
# stops after PDD_VM_SUITE_TIMEOUT_MIN minutes (default 60).
# --check: check the lock folder only, then exit.
set -uo pipefail
if [ -n "${PDD_VM_SUITE_LOCK:-}" ]; then
  L=$PDD_VM_SUITE_LOCK
else
  L=$HOME/.local/state/pdd/vm-suite/fullsuite.lock
  mkdir -p "$(dirname "$L")" || exit 1
fi
case $L in /*) ;; *) echo "vm-suite-lock: PDD_VM_SUITE_LOCK is not an absolute path: $L" >&2; exit 1 ;; esac
if [ ! -d "$(dirname "$L")" ] || [ ! -w "$(dirname "$L")" ]; then
  echo "vm-suite-lock: lock folder not found or not writable: $(dirname "$L")" >&2
  exit 1
fi
[ "${1:-}" = --check ] && exit 0
if [ -z "${SUITE//[[:space:]]/}" ]; then
  echo 'vm-suite-lock: SUITE is empty. Set SUITE to the command to run.' >&2
  exit 2
fi
minutes=${PDD_VM_SUITE_TIMEOUT_MIN:-60}
stamp() { TZ=America/Los_Angeles date +%H:%M:%S; }
log() { printf '%s\n' "$1"; printf '%s\n' "$1" >> "$L.history"; }
exec 9>>"$L" || exit 1
printf 'queued %s in %s\n' "$(stamp)" "$PWD"
flock 9 || exit 1
log "started $(stamp) in $PWD"
status=0
timeout --kill-after=30s "${minutes}m" bash -c "$SUITE" 9>&- || status=$?
log "finished $(stamp) exit $status in $PWD"
exit "$status"
