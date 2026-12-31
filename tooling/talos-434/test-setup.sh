#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "$0")/../.." && pwd)"
overlay="$root/tooling/talos-434"
source "$overlay/identity-checks.sh"
mkdir -p "$root/.deps"
test_dir="$(mktemp -d "$root/.deps/talos-434-setup-test.XXXXXXXX")"
trap 'rm -rf -- "$test_dir"' EXIT

expect_failure() {
  if "$@" > "$test_dir/negative.log" 2>&1; then
    echo "expected setup identity failure: $*" >&2
    exit 1
  fi
}

source_dir="$test_dir/source"
target_dir="$test_dir/target"
mkdir -p "$source_dir" "$target_dir"
printf 'theorem oldProof : True := by trivial\n' > "$source_dir/Proof.lean"
printf 'theorem removedProof : True := by trivial\n' > "$source_dir/Old.lean"
printf 'stale\n' > "$target_dir/Stale.lean"
bash "$overlay/source-mirror.sh" copy "$source_dir" "$target_dir" > /dev/null
test ! -e "$target_dir/Stale.lean"

printf 'theorem newProof : True := by exact True.intro\n' > "$source_dir/Proof.lean"
mv "$source_dir/Old.lean" "$source_dir/New.lean"
bash "$overlay/source-mirror.sh" copy "$source_dir" "$target_dir" > /dev/null
test ! -e "$target_dir/Old.lean"
cmp "$source_dir/Proof.lean" "$target_dir/Proof.lean"
cmp "$source_dir/New.lean" "$target_dir/New.lean"

real_source="$test_dir/real-source"
real_target="$test_dir/real-target"
cp -a "$root/integration/talos/FirTalos" "$real_source"
proof_file=ConcreteReuseCapacityCacheCorrectness.lean
printf '\n-- candidate W6 proof-only edit\n' >> "$real_source/$proof_file"
bash "$overlay/source-mirror.sh" copy "$real_source" "$real_target" > /dev/null
cmp "$real_source/$proof_file" "$real_target/$proof_file"

printf 'corrupt\n' > "$target_dir/Proof.lean"
expect_failure bash "$overlay/source-mirror.sh" verify "$source_dir" "$target_dir"
rg -q 'source mirror inventory/hash mismatch' "$test_dir/negative.log"

mkdir -p "$test_dir/bin"
printf '%s\n' '#!/usr/bin/env bash' \
  '/usr/bin/rsync "$@"' \
  'printf "%s\n" "source changed" >> "$FIR_TEST_SOURCE/Proof.lean"' \
  > "$test_dir/bin/rsync"
chmod +x "$test_dir/bin/rsync"
expect_failure env FIR_TEST_SOURCE="$source_dir" PATH="$test_dir/bin:$PATH" \
  bash "$overlay/source-mirror.sh" copy "$source_dir" "$target_dir"
rg -q 'source changed during mirror copy' "$test_dir/negative.log"

printf 'leanprover/lean4:v4.34.1\n' > "$test_dir/lean-toolchain"
check_toolchain leanprover/lean4:v4.34.1 "$test_dir/lean-toolchain"
printf 'leanprover/lean4:v4.34.0\n' > "$test_dir/lean-toolchain"
expect_failure check_toolchain leanprover/lean4:v4.34.1 "$test_dir/lean-toolchain"
rg -q 'toolchain mismatch' "$test_dir/negative.log"

for dependency in talos mathlib; do
  git -C "$test_dir" init -q "$dependency"
  git -C "$test_dir/$dependency" -c commit.gpgsign=false \
    -c user.name=FIR -c user.email=fir@example.invalid \
    commit -q --allow-empty -m pinned
  revision="$(git -C "$test_dir/$dependency" rev-parse HEAD)"
  check_pristine_revision "$revision" "$test_dir/$dependency" "$dependency"
  expect_failure check_revision 0000000000000000000000000000000000000000 \
    "$test_dir/$dependency" "$dependency"
  rg -q "$dependency revision mismatch" "$test_dir/negative.log"
  printf 'pinned source\n' > "$test_dir/$dependency/Source.lean"
  git -C "$test_dir/$dependency" add Source.lean
  git -C "$test_dir/$dependency" -c commit.gpgsign=false \
    -c user.name=FIR -c user.email=fir@example.invalid \
    commit -q -m source
  revision="$(git -C "$test_dir/$dependency" rev-parse HEAD)"
  check_pristine_revision "$revision" "$test_dir/$dependency" "$dependency"
  printf 'changed source\n' >> "$test_dir/$dependency/Source.lean"
  expect_failure check_pristine_revision "$revision" "$test_dir/$dependency" "$dependency"
  rg -q "$dependency source differs from pinned revision" "$test_dir/negative.log"
  git -C "$test_dir/$dependency" add Source.lean
  expect_failure check_pristine_revision "$revision" "$test_dir/$dependency" "$dependency"
  rg -q "$dependency source differs from pinned revision" "$test_dir/negative.log"
done

carried="$test_dir/carried"
git -C "$test_dir" init -q carried
printf 'one\n' > "$carried/A.lean"
printf 'other\n' > "$carried/B.lean"
git -C "$carried" add .
git -C "$carried" -c commit.gpgsign=false \
  -c user.name=FIR -c user.email=fir@example.invalid commit -q -m pinned
revision="$(git -C "$carried" rev-parse HEAD)"
for version in first second; do
  printf '%s\n' "$version" > "$carried/A.lean"
  git -C "$carried" diff > "$test_dir/$version.patch"
  git -C "$carried" checkout -q -- A.lean
done
expect_failure check_patched_revision "$revision" "$carried" carried "$test_dir/first.patch"
# Apply, repeat, and move to a new version of the patch.
for version in first first second; do
  apply_carried_patch "$revision" "$carried" carried "$test_dir/$version.patch"
  check_patched_revision "$revision" "$carried" carried "$test_dir/$version.patch"
  test "$(cat "$carried/A.lean")" = "$version"
done
expect_failure check_patched_revision "$revision" "$carried" carried "$test_dir/first.patch"
expect_failure apply_carried_patch 0000000000000000000000000000000000000000 \
  "$carried" carried "$test_dir/second.patch"
# A local edit is refused and kept.
printf 'local edit\n' >> "$carried/B.lean"
expect_failure check_patched_revision "$revision" "$carried" carried "$test_dir/second.patch"
expect_failure apply_carried_patch "$revision" "$carried" carried "$test_dir/first.patch"
rg -q 'changes that are not the carried patch' "$test_dir/negative.log"
test "$(tail -n 1 "$carried/B.lean")" = 'local edit'
test "$(cat "$carried/A.lean")" = second

# Move to a new pin. The local edit is refused and kept; the carried patch is not in the way.
git -C "$carried" checkout -q -b next
git -C "$carried" -c user.name=FIR -c user.email=fir@example.invalid \
  stash -q
printf 'three\n' > "$carried/A.lean"
git -C "$carried" -c commit.gpgsign=false \
  -c user.name=FIR -c user.email=fir@example.invalid commit -q -a -m next
next="$(git -C "$carried" rev-parse HEAD)"
git -C "$carried" checkout -q --detach "$revision"
git -C "$carried" -c user.name=FIR -c user.email=fir@example.invalid \
  stash pop -q
expect_failure move_pinned_checkout "$revision" "$next" "$carried" carried
rg -q 'changes that are not the carried patch' "$test_dir/negative.log"
check_revision "$revision" "$carried" carried
test "$(tail -n 1 "$carried/B.lean")" = 'local edit'
git -C "$carried" checkout -q -- B.lean
check_patched_revision "$revision" "$carried" carried "$test_dir/second.patch"
move_pinned_checkout "$revision" "$next" "$carried" carried
test "$(cat "$carried/A.lean")" = three
move_pinned_checkout "$revision" "$next" "$carried" carried
expect_failure move_pinned_checkout 0000000000000000000000000000000000000000 \
  "$revision" "$carried" carried

echo "PASS Talos source mirror and pinned identity controls"
