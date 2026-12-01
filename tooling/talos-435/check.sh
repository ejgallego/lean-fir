#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "$0")/../.." && pwd)"
bash "$root/tooling/talos-434/test-setup.sh"
bash "$root/tooling/talos-435/setup.sh"
mkdir -p "$root/.deps/tmp"
export TMPDIR="$root/.deps/tmp"
export LAKE_CACHE_DIR="$(bash "$root/scripts/fir-lake-cache-path.sh")"
export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
python3 "$root/scripts/test_validate_trusted_assumptions_profiles.py"
python3 "$root/scripts/validate_trusted_assumptions.py" \
  --profile lean-4.37.0-rc1 \
  --lean-project "$root/.deps/talos-434/project"
lake -d "$root/.deps/talos-434/project" build FirTalos.ConcreteResidentFloat
lake -d "$root/.deps/talos-434/project" build FirTalos
python3 "$root/integration/talos/check-proof-trust.py"
source "$root/tooling/talos-434/identity-checks.sh"
check_pristine_revision 80644390de3ad4db3055445259a034413ae41577 \
  "$root/.deps/talos-434/talos" Talos
check_revision 56a005855ea17e0b0958f73ec801ae140b0a1679 \
  "$root/.deps/talos-434/talos/.lake/packages/mathlib" Mathlib
