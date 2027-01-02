#!/usr/bin/env bash
# Hold FIR's cross-worktree build lock once across a multi-step command without
# capturing its stdout/stderr, so nested quiet-run.sh steps keep concise output
# and do not release/re-acquire the lock between sub-steps.
set -euo pipefail

if [[ $# -lt 3 || $2 != -- ]]; then
  echo "usage: with-build-lock.sh LABEL -- COMMAND [ARG...]" >&2
  exit 2
fi

label=$1
shift 2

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
    exec flock -o "$lock" "$@"
  fi
fi

exec "$@"
