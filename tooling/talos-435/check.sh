#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "$0")/../.." && pwd)"
if [[ "${FIR_SKIP_TALOS_SETUP_TEST:-0}" != 1 ]]; then
  bash "$root/tooling/talos-434/test-setup.sh"
fi
if [[ "${FIR_SKIP_TALOS_SETUP:-0}" != 1 ]]; then
  bash "$root/tooling/talos-435/setup.sh"
fi
mkdir -p "$root/.deps/tmp"
export TMPDIR="$root/.deps/tmp"
export LAKE_CACHE_DIR="$(bash "$root/scripts/fir-lake-cache-path.sh")"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
python3 "$root/scripts/test_validate_trusted_assumptions_profiles.py"
python3 "$root/scripts/validate_trusted_assumptions.py" \
  --profile lean-4.37.1 \
  --lean-project "$root/.deps/talos-434/project"
lake -d "$root/.deps/talos-434/project" build FirTalos
python3 "$root/integration/talos/check-proof-trust.py" --already-prepared
source "$root/tooling/talos-434/identity-checks.sh"
check_patched_revision 8c960320a884695df55f43ab49fb9c2126d4a190 \
  "$root/.deps/talos-434/talos" Talos "$root/tooling/talos-435/talos-modules.patch"
check_revision 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf \
  "$root/.deps/talos-434/talos/.lake/packages/mathlib" Mathlib
