#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
source "$here/check-jobs.sh"

scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT

default_jobs="$(fir_default_check_jobs 8)"
if [[ ! "$default_jobs" =~ ^[1-9][0-9]*$ ]] || (( default_jobs > 8 )); then
  echo "unexpected default check jobs: $default_jobs" >&2
  exit 1
fi
test "$(fir_default_check_jobs 1)" = 1

record_success() {
  printf '%s\n' "$1" > "$1"
}

fir_run_producer_pair 2 record_success "$scratch/parallel-a" \
  "$scratch/parallel-b"
test -f "$scratch/parallel-a"
test -f "$scratch/parallel-b"

record_order() {
  printf '%s\n' "$1" >> "$scratch/order"
}

fir_run_producer_pair 1 record_order first second
test "$(sed -n '1p' "$scratch/order")" = first
test "$(sed -n '2p' "$scratch/order")" = second

fail_one() {
  if [[ "$1" == fail ]]; then
    return 17
  fi
  printf '%s\n' "$1" > "$scratch/completed-peer"
}

if fir_run_producer_pair 2 fail_one fail completed; then
  echo "failing producer pair unexpectedly succeeded" >&2
  exit 1
fi
test "$(cat "$scratch/completed-peer")" = completed

if fir_run_producer_pair 1 fail_one fail completed; then
  echo "failing serial producer pair unexpectedly succeeded" >&2
  exit 1
fi
test "$(cat "$scratch/completed-peer")" = completed

# Bounded worker-pool tests: serial order, parallel completion, concurrency cap,
# failure propagation, and isolation from unrelated background jobs.
fir_run_pool 1 record_order pool-1 pool-2 pool-3
test "$(sed -n '3p' "$scratch/order")" = pool-1
test "$(sed -n '4p' "$scratch/order")" = pool-2
test "$(sed -n '5p' "$scratch/order")" = pool-3

pool_cap_dir="$scratch/pool-cap"
mkdir -p "$pool_cap_dir"
bounded_worker() {
  local item="$1"
  local active_file="$pool_cap_dir/active-$item"
  : > "$active_file"
  local active_count
  active_count="$(find "$pool_cap_dir" -maxdepth 1 -name 'active-*' | wc -l)"
  if (( active_count > 2 )); then
    printf 'exceeded cap: %s\n' "$active_count" > "$pool_cap_dir/violation"
  fi
  sleep 0.05
  rm -f "$active_file"
  printf '%s\n' "$item" > "$pool_cap_dir/done-$item"
}

fir_run_pool 2 bounded_worker a b c d e
test ! -e "$pool_cap_dir/violation"
for item in a b c d e; do
  test "$(cat "$pool_cap_dir/done-$item")" = "$item"
done

rm -f "$scratch/completed-peer"
if fir_run_pool 2 fail_one fail completed; then
  echo "failing parallel pool unexpectedly succeeded" >&2
  exit 1
fi
test "$(cat "$scratch/completed-peer")" = completed

rm -f "$scratch/completed-peer"
if fir_run_pool 1 fail_one fail completed; then
  echo "failing serial pool unexpectedly succeeded" >&2
  exit 1
fi
test "$(cat "$scratch/completed-peer")" = completed

# Ensure an unrelated background job in the caller shell is never reaped by
# fir_run_pool's internal wait -n loop.
(sleep 0.15; printf 'bg-ok\n' > "$scratch/bg-done") &
unrelated_bg_pid=$!
fir_run_pool 2 record_success "$scratch/iso-a" "$scratch/iso-b" "$scratch/iso-c"
wait "$unrelated_bg_pid"
test "$(cat "$scratch/bg-done")" = bg-ok
test -f "$scratch/iso-a"
test -f "$scratch/iso-b"
test -f "$scratch/iso-c"

echo "artifact producer-pair and worker-pool checks passed"
