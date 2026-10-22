#!/usr/bin/env bash
set -euo pipefail
lane_dir="$(cd "$(dirname "$0")" && pwd)"
source "$lane_dir/final435-runtime-patch.sh"
source_dir="$1"
header="$2"
patch="$lane_dir/patches/lean-4.35.0-no-libuv-group.patch"
root="$(git -C "$lane_dir" rev-parse --show-toplevel)"
mkdir -p "$root/.deps/tmp"
scratch="$(mktemp -d "$root/.deps/tmp/final-runtime-test.XXXXXX")"
system="$source_dir/stage0/src/runtime/uv/system.cpp"
loop="$source_dir/stage0/src/runtime/uv/event_loop.cpp"
cp "$system" "$scratch/system"
cp "$loop" "$scratch/loop"
cleanup() {
  cp "$scratch/system" "$system"
  cp "$scratch/loop" "$loop"
  rm -f "$source_dir/unreviewed-final-source"
  rm -rf "$scratch"
}
trap cleanup EXIT
reject() { if "$@" > "$scratch/rejected.log" 2>&1; then echo 'negative accepted' >&2; exit 1; fi; }
# Idempotent replay and pristine application must produce exactly the same diff.
fir_lcnf_c_apply_final435_uv_patch "$source_dir" "$header" "$patch"
fir_lcnf_c_apply_final435_uv_patch "$source_dir" "$header" "$patch"
git -C "$source_dir" show HEAD:stage0/src/runtime/uv/system.cpp > "$system"
fir_lcnf_c_apply_final435_uv_patch "$source_dir" "$header" "$patch"
printf '\n// unwanted edit\n' >> "$loop"
reject fir_lcnf_c_apply_final435_uv_patch "$source_dir" "$header" "$patch"
cp "$scratch/loop" "$loop"
printf 'unknown\n' > "$source_dir/unreviewed-final-source"
reject fir_lcnf_c_apply_final435_uv_patch "$source_dir" "$header" "$patch"
rm "$source_dir/unreviewed-final-source"
printf 'bad header\n' > "$scratch/header"
reject fir_lcnf_c_apply_final435_uv_patch "$source_dir" "$scratch/header" "$patch"
cp "$patch" "$scratch/patch"
printf '\n' >> "$scratch/patch"
reject fir_lcnf_c_apply_final435_uv_patch "$source_dir" "$header" "$scratch/patch"
sed 's/lean_uv_os_get_group(uint64_t gid)/unknown_group(uint64_t gid)/' "$scratch/system" > "$system"
reject fir_lcnf_c_apply_final435_uv_patch "$source_dir" "$header" "$patch"
cp "$scratch/system" "$system"
mkdir "$scratch/wrong-revision"
git -C "$scratch/wrong-revision" init -q
printf 'x\n' > "$scratch/wrong-revision/probe"
git -C "$scratch/wrong-revision" add probe
git -C "$scratch/wrong-revision" -c user.name=FIR -c user.email=fir@example.invalid commit -qm fixture
reject fir_lcnf_c_apply_final435_uv_patch "$scratch/wrong-revision" "$header" "$patch"
printf 'PASS final runtime exact patch, replay and corruption controls\n'
