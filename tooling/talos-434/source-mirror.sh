#!/usr/bin/env bash
set -euo pipefail

mode="${1:-}"
source_dir="${2:-}"
target_dir="${3:-}"
if [[ "$mode" != copy && "$mode" != verify ]] ||
    [[ -z "$source_dir" || -z "$target_dir" || ! -d "$source_dir" ]]; then
  echo "usage: source-mirror.sh {copy|verify} SOURCE_DIR TARGET_DIR" >&2
  exit 2
fi

tree_digest() (
  cd "$1"
  if [[ -n "$(find . -type l -print -quit)" ]]; then
    echo "source mirror contains a symlink: $1" >&2
    exit 1
  fi
  find . -type f -print0 | sort -z | xargs -0 -r sha256sum | sha256sum | cut -d' ' -f1
)

scratch_base="${TMPDIR:-$(dirname "$target_dir")}"
mkdir -p "$scratch_base"
tmp_dir="$(mktemp -d "$scratch_base/fir-source-mirror.XXXXXXXX")"
trap 'rm -rf -- "$tmp_dir"' EXIT

if [[ "$mode" == copy ]]; then
  before="$(tree_digest "$source_dir")"
  mkdir -p "$target_dir"
  rsync -a --delete -- "$source_dir/" "$target_dir/"
fi
if [[ ! -d "$target_dir" ]]; then
  echo "source mirror missing target: $target_dir" >&2
  exit 1
fi

tree_digest "$source_dir" > "$tmp_dir/after" &
pid_after=$!
tree_digest "$target_dir" > "$tmp_dir/copied" &
pid_copied=$!
wait "$pid_after"
wait "$pid_copied"
after="$(cat "$tmp_dir/after")"
copied="$(cat "$tmp_dir/copied")"

if [[ "$mode" == copy && "$before" != "$after" ]]; then
  echo "source changed during mirror copy: $source_dir" >&2
  exit 1
fi
if [[ "$after" != "$copied" ]]; then
  echo "source mirror inventory/hash mismatch: $source_dir -> $target_dir" >&2
  exit 1
fi
printf '%s\n' "$copied"
