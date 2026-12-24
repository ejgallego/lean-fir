#!/usr/bin/env bash
set -euo pipefail

lane_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(git -C "$lane_dir" rev-parse --show-toplevel)"
profile="${FIR_LCNF_C_WASM_PROFILE:-unthreaded}"
out_dir="${FIR_LCNF_C_WASM_VERTICAL_SLICE_OUT:-$repo_root/_build/lcnf-c-wasm/vertical-slice-bits32-$profile}"

for tool in cc node; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "required vertical-slice bits32 oracle tool not found: $tool" >&2
    exit 1
  fi
done

mkdir -p "$out_dir"

generated_c="$out_dir/VerticalSliceBits32Smoke.c"
native_generated_o="$out_dir/VerticalSliceBits32Smoke.native.o"
native_host_io_o="$out_dir/vertical-slice-host.native.o"
native_driver_o="$out_dir/vertical-slice-native.o"
native_executable="$out_dir/VerticalSliceBits32Smoke.native"
native_results="$out_dir/VerticalSliceBits32Smoke.native.txt"
manifest="$out_dir/VerticalSliceBits32Smoke.manifest.json"

"$lane_dir/build-emscripten.sh" \
  --runtime-profile "$profile" \
  --root "$lane_dir" \
  --out-dir "$out_dir" \
  --name VerticalSliceBits32Smoke \
  --extra-c-source "$lane_dir/runtime/vertical-slice-host.c" \
  --export fir_slice_host_reset \
  --export fir_slice_host_count \
  --export fir_slice_host_log \
  --export fir_slice_host_refused \
  --export fir_slice_host_refused_arg \
  --export fir_lcnf_c_vertical_slice_usize_bits \
  --export fir_lcnf_c_vertical_slice_normal_direct \
  --export fir_lcnf_c_vertical_slice_normal_nat \
  --export fir_lcnf_c_vertical_slice_unwrap_empty \
  --export fir_lcnf_c_vertical_slice_spin_non_silent \
  --export fir_lcnf_c_vertical_slice_reactive \
  --export fir_lcnf_c_reuse_box_exclusive \
  --export fir_lcnf_c_reuse_box_shared \
  "$lane_dir/VerticalSliceBits32Smoke.lean"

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
  -DLEAN_EXPORTING \
  -fomit-frame-pointer \
  -ffp-contract=off \
  -I "$lean_prefix/include" \
  -c "$lane_dir/runtime/vertical-slice-host.c" \
  -o "$native_host_io_o"
cc \
  -O3 \
  -DNDEBUG \
  -fomit-frame-pointer \
  -ffp-contract=off \
  -I "$lean_prefix/include" \
  -c "$lane_dir/runtime/vertical-slice-native.c" \
  -o "$native_driver_o"
lake -d "$repo_root" env leanc \
  -O3 \
  -flto \
  "$native_generated_o" \
  "$native_host_io_o" \
  "$native_driver_o" \
  -o "$native_executable"
"$native_executable" > "$native_results"

node \
  "$lane_dir/check-vertical-slice-bits32.mjs" \
  "$manifest" \
  "$native_results" \
  "$generated_c"
