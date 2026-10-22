#!/usr/bin/env bash
set -euo pipefail

lane_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

bash "$lane_dir/test-toolchain-identity.sh"
source "$lane_dir/toolchain-pins.sh"
repo_root="$(git -C "$lane_dir" rev-parse --show-toplevel)"
fir_lcnf_c_select_lean "$repo_root"
if [[ "$FIR_LCNF_C_LEAN_COMMIT" == eb6cafb7290e8bd5f2937522d8d804f58f02bafc ]]; then
  fir_lcnf_c_runtime_paths "${FIR_LCNF_C_WASM_DEPS:-$repo_root/.deps/lcnf-c-wasm}" threaded
  lean_prefix="$(lake -d "$repo_root" env lean --print-prefix)"
  bash "$lane_dir/test-final435-runtime-patch.sh" "$FIR_LCNF_C_LEAN_SOURCE" "$lean_prefix/include/lean/lean.h"
fi

node --test "$lane_dir/test-current-prettyM-comparator.mjs"
bash "$lane_dir/check-primary.sh"
bash "$lane_dir/check-wasi.sh"
