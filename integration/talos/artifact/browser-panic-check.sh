#!/usr/bin/env bash
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../../.." && pwd)"
browser="${1:-${FIR_BROWSER:-google-chrome}}"
port="${FIR_BROWSER_PANIC_PORT:-$((18000 + $$ % 18000))}"
debug_port=$((port + 1))
url="http://127.0.0.1:$port/integration/talos/artifact/browser-panic.html"

test -s "$here/_build/panic-source-native.json"

# Chrome aborts when the path of its singleton socket in TMPDIR is too long.
mkdir -p "$root/.deps/tmp"
export TMPDIR="$root/.deps/tmp"
chrome_data="$(mktemp -d)"

python3 -m http.server "$port" --bind 127.0.0.1 --directory "$root" \
  >/dev/null 2>&1 &
server_pid=$!

chrome_pid=""
cleanup() {
  if [[ -n "$chrome_pid" ]]; then
    kill "$chrome_pid" 2>/dev/null || true
    wait "$chrome_pid" 2>/dev/null || true
  fi
  kill "$server_pid" 2>/dev/null || true
  wait "$server_pid" 2>/dev/null || true
  for _ in {1..10}; do
    rm -rf "$chrome_data" 2>/dev/null && return
    sleep 0.1
  done
  rm -rf "$chrome_data"
}
trap cleanup EXIT

for _ in {1..50}; do
  if curl --fail --silent --output /dev/null "$url"; then
    break
  fi
  sleep 0.1
done
curl --fail --silent --output /dev/null "$url"

$browser --headless=new --disable-gpu --no-sandbox \
  --remote-debugging-port="$debug_port" --user-data-dir="$chrome_data" \
  "$url" >/dev/null 2>&1 &
chrome_pid=$!

node "$here/wait-browser-result.mjs" \
  "http://127.0.0.1:$debug_port" "$url" 120
echo "PASS browser panic reports ($browser)"
