#!/usr/bin/env bash
# Run one project command with concise success output. Failures retain the full
# log and print its tail; set FIR_VERBOSE=1 for an unfiltered interactive run.
# Set FIR_NICE=19 (the default) to run commands at lowest CPU scheduling
# priority, or FIR_NICE=0 to disable niceness adjustment.
# Heavy commands wait for each other across all local FIR worktrees. Set
# FIR_BUILD_LOCK=0 to run at once, for example for a landing.
set -euo pipefail

if [[ $# -lt 3 || $2 != -- ]]; then
  echo "usage: quiet-run.sh LABEL -- COMMAND [ARG...]" >&2
  exit 2
fi

label=$1
shift 2

cmd=("$@")
nice_level=${FIR_NICE:-19}
if [[ $nice_level =~ ^[1-9][0-9]*$ ]] && command -v nice >/dev/null 2>&1; then
  cmd=(nice -n "$nice_level" "$@")
fi

# One heavy Lake build at a time. `flock -o` keeps the lock from leaking into
# processes that outlive the command. A nested call (or an outer holder using
# with-build-lock.sh) must not wait for its parent. Non-Lake validation steps
# and single-process audits stay outside this lock so they do not stall other
# worktrees' Lake builds.
case $label in
  build|examples|validation-build|scalar-surface-build|\
  proof-trust|talos-check|blueprint-deps|blueprint|blueprint-test-deps|land-gate)
    if [[ ${FIR_BUILD_LOCK:-1} != 0 && ${FIR_BUILD_LOCK_HELD:-0} != 1 && -z ${CI:-} ]] \
        && command -v flock >/dev/null 2>&1; then
      lock=${FIR_BUILD_LOCK_FILE:-}
      if [[ -z $lock ]] && git_dir=$(git rev-parse --path-format=absolute --git-common-dir 2>/dev/null); then
        lock=$git_dir/fir-build.lock
      fi
      if [[ -n $lock ]]; then
        if ! flock -n "$lock" true; then
          printf 'WAIT %s (another FIR worktree is building; FIR_BUILD_LOCK=0 skips the wait)\n' "$label" >&2
        fi
        export FIR_BUILD_LOCK_HELD=1
        cmd=(flock -o "$lock" "${cmd[@]}")
      fi
    fi ;;
esac

if [[ ${FIR_VERBOSE:-0} == 1 ]]; then
  exec "${cmd[@]}"
fi

log_dir=${FIR_TOOL_LOG_DIR:-"$PWD/.deps/tool-logs"}
mkdir -p "$log_dir"
safe_label=$(tr -cs '[:alnum:]._' '_' <<<"$label")
log=$(mktemp "$log_dir/${safe_label}.XXXXXX.log")

if "${cmd[@]}" >"$log" 2>&1; then
  rm -f "$log"
  printf 'PASS %s\n' "$label"
  exit 0
else
  status=$?
fi

printf 'FAIL %s (full log: %s)\n' "$label" "$log" >&2
tail -n 120 "$log" >&2 || true
exit "$status"
