#!/usr/bin/env bash
set -euo pipefail

lane_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(git -C "$lane_dir" rev-parse --show-toplevel)"
profile="${FIR_LCNF_C_WASM_PROFILE:-unthreaded}"
out_dir="${FIR_LCNF_C_WASM_EXPAND_RESET_REUSE_OUT:-$repo_root/_build/lcnf-c-wasm/expand-reset-reuse-$profile}"

for tool in cc node; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "required ExpandResetReuse oracle check tool not found: $tool" >&2
    exit 1
  fi
done

mkdir -p "$out_dir"

generated_c="$out_dir/ExpandResetReuseSmoke.c"
native_generated_o="$out_dir/ExpandResetReuseSmoke.native.o"
native_host_o="$out_dir/expand-reset-reuse-native.o"
native_executable="$out_dir/ExpandResetReuseSmoke.native"
native_results="$out_dir/ExpandResetReuseSmoke.native.txt"
manifest="$out_dir/ExpandResetReuseSmoke.manifest.json"

"$lane_dir/build-emscripten.sh" \
  --runtime-profile "$profile" \
  --root "$lane_dir" \
  --out-dir "$out_dir" \
  --name ExpandResetReuseSmoke \
  --export fir_lcnf_c_expand_reset_reuse_usize_bits \
  --export fir_lcnf_c_expand_reset_reuse_obj_exclusive \
  --export fir_lcnf_c_expand_reset_reuse_obj_shared \
  --export fir_lcnf_c_expand_reset_reuse_mixed_exclusive \
  --export fir_lcnf_c_expand_reset_reuse_mixed_shared \
  "$lane_dir/ExpandResetReuseSmoke.lean"

lean_prefix="$(lake -d "$repo_root" env lean --print-prefix)"
lake -d "$repo_root" env leanc \
  -O3 \
  -DNDEBUG \
  -flto \
  -fomit-frame-pointer \
  -ffp-contract=off \
  -c "$generated_c" \
  -o "$native_generated_o"
cc \
  -O3 \
  -DNDEBUG \
  -fomit-frame-pointer \
  -ffp-contract=off \
  -I "$lean_prefix/include" \
  -c "$lane_dir/runtime/expand-reset-reuse-native.c" \
  -o "$native_host_o"
lake -d "$repo_root" env leanc \
  -O3 \
  -flto \
  "$native_generated_o" \
  "$native_host_o" \
  -o "$native_executable"
"$native_executable" > "$native_results"

node \
  "$lane_dir/check-expand-reset-reuse.mjs" \
  "$manifest" \
  "$native_results" \
  "$generated_c"
