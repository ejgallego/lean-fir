#!/usr/bin/env bash

fir_default_check_jobs() {
  local max_default="${1:-8}"
  local cpus=""
  if command -v nproc >/dev/null 2>&1; then
    cpus="$(nproc 2>/dev/null || true)"
  elif command -v getconf >/dev/null 2>&1; then
    cpus="$(getconf _NPROCESSORS_ONLN 2>/dev/null || true)"
  fi
  if [[ ! "$cpus" =~ ^[1-9][0-9]*$ ]]; then
    cpus=1
  fi
  if (( cpus > max_default )); then
    printf '%s\n' "$max_default"
  else
    printf '%s\n' "$cpus"
  fi
}

fir_run_producer_pair() {
  local jobs="$1"
  local producer="$2"
  local first="$3"
  local second="$4"
  local first_status=0
  local second_status=0

  if (( jobs == 1 )); then
    "$producer" "$first" || first_status=$?
    "$producer" "$second" || second_status=$?
  else
    "$producer" "$first" &
    local first_pid=$!
    "$producer" "$second" &
    local second_pid=$!
    wait "$first_pid" || first_status=$?
    wait "$second_pid" || second_status=$?
  fi
  if (( first_status != 0 || second_status != 0 )); then
    return 1
  fi
}

# Run `runner item` for every item with at most `jobs` concurrent workers.
# Parallel execution runs inside a subshell so `wait -n` only reaps workers
# belonging to this pool and never interferes with unrelated background jobs.
fir_run_pool() {
  local jobs="$1"
  local runner="$2"
  shift 2

  if (( jobs <= 1 || $# <= 1 )); then
    local status=0
    local item
    for item in "$@"; do
      "$runner" "$item" || status=1
    done
    return "$status"
  fi

  (
    local status=0
    local active=0
    local item
    for item in "$@"; do
      while (( active >= jobs )); do
        wait -n || status=1
        active=$(( active - 1 ))
      done
      "$runner" "$item" &
      active=$(( active + 1 ))
    done
    while (( active > 0 )); do
      wait -n || status=1
      active=$(( active - 1 ))
    done
    exit "$status"
  )
}
