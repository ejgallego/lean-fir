#!/usr/bin/env bash
# Run one project command with concise success output. Failures retain the full
# log and print its tail; set FIR_VERBOSE=1 for an unfiltered interactive run.
# Set FIR_NICE=19 (the default) to run commands at lowest CPU scheduling
# priority, or FIR_NICE=0 to disable niceness adjustment.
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
