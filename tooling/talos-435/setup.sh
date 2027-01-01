#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "$0")/../.." && pwd)"
overlay="$root/tooling/talos-435"
legacy="$root/tooling/talos-434"
scratch="$root/.deps/talos-434"
talos="$scratch/talos"
project="$scratch/project"
talos_rev=8c960320a884695df55f43ab49fb9c2126d4a190
previous_talos_rev=80644390de3ad4db3055445259a034413ae41577
mathlib_rev=58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
source "$legacy/identity-checks.sh"

check_hash b45cdb52a2573023f0b3ce8e8e2bf15c799993ee91fb511dc65cf884ef647f6f "$legacy/float-normalization.patch"
check_hash b4c8e3b182a67537cbf6a490a22da3f5f5b4008b5538358105bbdb001f81e2f3 "$legacy/interpreter-lake-manifest.json"
check_hash c6736023120bdac3799ab5e8ac32982b21e28894c1881c317da2f91cfd133765 "$overlay/lake-manifest.json"
float_source="$root/integration/talos/FirTalos/ConcreteResidentFloat.lean"
float_hash="$(sha256sum "$float_source" | cut -d' ' -f1)"
case "$float_hash" in
  a9413e752e6d64339fcc713a312a0e7d25ff5f26ce361a0f7a7e0af2a76b9a74)
    expected_float_hash=f140b3a3e32620c8bc6d581bd649aac11bafb6f210d48b070b43bfe9c93de6cd ;;
  f140b3a3e32620c8bc6d581bd649aac11bafb6f210d48b070b43bfe9c93de6cd|\
  d014c97fc0c10fdac444ff74f6862daa913571af3a40d7fafb7d03e20e5a9ab8|\
  57faed7329ceb571a84096e1684d495f7b71dfb29bc0c7bc69290bdf52ec1cf6|\
  a11a3aa25c7ec8122d059f238fef844f116538c9dea43a978b27d9eee28a3c4f|\
  d26ed19fb9163e40b804024473317b8dfd39a5716fc79a148eecc12beb3c4218)
    expected_float_hash="$float_hash" ;;
  *) echo "unreviewed ConcreteResidentFloat source: $float_hash" >&2; exit 1 ;;
esac
umbrella_hash=dae7c200a4311cdb12edd465f59a7173aca26f04a31a66bcf5e6e7d4bdfb85a1
check_hash "$umbrella_hash" "$root/integration/talos/FirTalos.lean"

if [[ ! -e "$talos/.git" ]]; then
  mkdir -p "$scratch"
  git clone --filter=blob:none --no-checkout https://github.com/cajal-technologies/talos.git "$talos"
  git -C "$talos" fetch origin "$talos_rev"
  git -C "$talos" checkout --detach "$talos_rev"
fi
move_pinned_checkout "$previous_talos_rev" "$talos_rev" "$talos" Talos
apply_carried_patch "$talos_rev" "$talos" Talos "$overlay/talos-modules.patch"

tc="$talos/interpreter/lean-toolchain"
lakefile="$talos/interpreter/lakefile.toml"
check_hash 582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a "$tc"
check_hash 239e8f65c3b0be89c8378a3cae7eabe447a6519e2cbb55e974545354c943bd82 "$lakefile"
check_hash b4c8e3b182a67537cbf6a490a22da3f5f5b4008b5538358105bbdb001f81e2f3 \
  "$talos/interpreter/lake-manifest.json"

# An outer Blueprint Lake workspace has its own override file. Only the
# reviewed realizations lock and source config are understood by this overlay.
blueprint="$root/blueprint"
blueprint_override=
if [[ -f "$blueprint/lean-toolchain" &&
      "$(tr -d '\r\n' < "$blueprint/lean-toolchain")" == leanprover/lean4:v4.37.1 ]]; then
  check_hash 6f50656e8c043abe394fc1d89cb54c358344f3b7d6293b0b9faae4d29b5794ab "$blueprint/lake-manifest.json"
  check_hash ff954a526a58dcfe8df2dd865e4538e053a7cbc2298e7a526d44209fa6309b02 "$blueprint/lakefile.lean"
  locked_dir="$blueprint/../.deps/talos-434/project/../talos/interpreter"
  if [[ -L "$blueprint/.lake" || -L "$project/.lake" || -L "$talos/interpreter/.lake" ||
        "$(realpath -m -- "$locked_dir")" != "$talos/interpreter" ||
        "$(realpath -e -- "$lakefile")" != "$lakefile" ||
        "$(realpath -e -- "$talos/interpreter/lake-manifest.json")" != "$talos/interpreter/lake-manifest.json" ||
        "$(realpath -m -- "$talos/interpreter/.lake")" != "$talos/interpreter/.lake" ||
        "$(realpath -m -- "$project/.lake")" != "$project/.lake" ||
        "$(realpath -m -- "$blueprint/.lake")" != "$blueprint/.lake" ]]; then
    echo "Blueprint's override must use worktree-local build paths and the pinned Interpreter source" >&2
    exit 1
  fi
  blueprint_override="$blueprint/.lake/package-overrides.json"
fi

mkdir -p "$project/.lake" "$talos/interpreter/.lake"

# Derive the local config from the verified upstream lakefile and isolate
# the build outputs.
derived="$(mktemp "$project/.lake/fir-437-lakefile.XXXXXX")"
trap 'rm -f -- "$derived"' EXIT
sed '/^packagesDir = /a\buildDir = ".lake/build-fir-437-nonmodule"' \
  "$lakefile" > "$derived"
check_hash b41715af83b5049e318fc34db9f2671a421467fc5d0c7e0ed61c615e43d4abb6 "$derived"

inputs=("$derived" "$overlay/interpreter-package-overrides.json")
outputs=("$talos/interpreter/.lake/fir-437-lakefile.toml"
         "$project/.lake/package-overrides.json")
if [[ -n "$blueprint_override" ]]; then
  inputs+=("$overlay/blueprint-interpreter-package-overrides.json")
  outputs+=("$blueprint_override")
fi
# The local config that setup derived for the previous Talos revision.
previous_config=697c204f8c95ccce875b3ec758915f10b6f0b07ab1af0ada99d8103221dd6f93
if [[ -f "${outputs[0]}" && ! -L "${outputs[0]}" ]] &&
    check_hash "$previous_config" "${outputs[0]}" 2> /dev/null; then
  rm -f -- "${outputs[0]}"
fi
for i in "${!outputs[@]}"; do
  if [[ -L "${outputs[i]}" ]] || { [[ -e "${outputs[i]}" ]] &&
      ! cmp -s "${inputs[i]}" "${outputs[i]}"; }; then
    echo "unrecognized local Talos override: ${outputs[i]}" >&2
    exit 1
  fi
done
for i in "${!outputs[@]}"; do
  if [[ ! -e "${outputs[i]}" ]]; then
    mkdir -p -- "$(dirname -- "${outputs[i]}")"
    install -m 644 "${inputs[i]}" "${outputs[i]}"
  fi
done

copy_if_changed() {
  local src="$1"
  local dst="$2"
  if [[ -L "$dst" || ! -f "$dst" ]] || ! cmp -s "$src" "$dst"; then
    rm -f -- "$dst"
    cp "$src" "$dst"
  fi
}

bash "$legacy/source-mirror.sh" copy \
  "$root/integration/talos/FirTalos" "$project/FirTalos"
copy_if_changed "$root/integration/talos/FirTalos.lean" "$project/FirTalos.lean"
check_hash "$umbrella_hash" "$project/FirTalos.lean"
for overlay_file in lakefile.toml lean-toolchain lake-manifest.json; do
  copy_if_changed "$overlay/$overlay_file" "$project/$overlay_file"
done
if [[ "$float_hash" != "$expected_float_hash" ]]; then
  patch --batch -d "$project" -p1 -i "$legacy/float-normalization.patch"
fi
check_hash "$expected_float_hash" "$project/FirTalos/ConcreteResidentFloat.lean"

if [[ -d "$talos/.lake/packages/mathlib/.git" ]]; then
  check_revision "$mathlib_rev" "$talos/.lake/packages/mathlib" Mathlib
fi
check_toolchain leanprover/lean4:v4.37.1 "$project/lean-toolchain"
echo "Talos project ready with $(cat "$project/lean-toolchain"), Talos $talos_rev, mathlib $mathlib_rev"
