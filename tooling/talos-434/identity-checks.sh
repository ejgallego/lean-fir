#!/usr/bin/env bash

check_hash() {
  local actual
  actual="$(sha256sum "$2")" || return 1
  actual="${actual%% *}"
  if [[ "$actual" != "$1" ]]; then
    echo "overlay identity mismatch: $2 ($actual, expected $1)" >&2
    return 1
  fi
}

check_revision() {
  local actual
  actual="$(git -C "$2" rev-parse HEAD)" || return 1
  if [[ "$actual" != "$1" ]]; then
    echo "$3 revision mismatch: $actual, expected $1" >&2
    return 1
  fi
}

check_pristine_revision() {
  check_revision "$@" || return 1
  if ! git -C "$2" diff --quiet || ! git -C "$2" diff --cached --quiet; then
    echo "$3 source differs from pinned revision" >&2
    return 1
  fi
}

# Print the tree of the pinned revision with a patch applied, using a private index.
patched_tree() {
  local index result=0
  index="$(mktemp -u "$(git -C "$1" rev-parse --absolute-git-dir)/fir-index.XXXXXX")"
  GIT_INDEX_FILE="$index" git -C "$1" read-tree HEAD &&
    GIT_INDEX_FILE="$index" git -C "$1" apply --cached "$2" &&
    GIT_INDEX_FILE="$index" git -C "$1" write-tree || result=1
  rm -f -- "$index" "$index.lock"
  return "$result"
}

# Print the tree of the tracked files as they are in the working directory.
worktree_tree() {
  local index result=0
  index="$(mktemp -u "$(git -C "$1" rev-parse --absolute-git-dir)/fir-index.XXXXXX")"
  GIT_INDEX_FILE="$index" git -C "$1" read-tree HEAD &&
    GIT_INDEX_FILE="$index" git -C "$1" add -u -- . &&
    GIT_INDEX_FILE="$index" git -C "$1" write-tree || result=1
  rm -f -- "$index" "$index.lock"
  return "$result"
}

# check_patched_revision REVISION CHECKOUT NAME PATCH
# The checkout must be the pinned revision plus exactly this patch.
check_patched_revision() {
  local expected actual
  check_revision "$1" "$2" "$3" || return 1
  expected="$(patched_tree "$2" "$4")" || return 1
  actual="$(worktree_tree "$2")" || return 1
  if [[ "$actual" != "$expected" ]] || ! git -C "$2" diff --cached --quiet; then
    echo "$3 source differs from pinned revision plus $4" >&2
    return 1
  fi
}

# apply_carried_patch REVISION CHECKOUT NAME PATCH
# Accept the pinned source, or the source left by an earlier version of the
# patch. Refuse any other change, so that local edits are never lost.
apply_carried_patch() {
  local record
  check_revision "$1" "$2" "$3" || return 1
  record="$(git -C "$2" rev-parse --absolute-git-dir)/fir-carried.patch" || return 1
  if check_patched_revision "$1" "$2" "$3" "$4" 2> /dev/null; then
    cp -- "$4" "$record"
    return
  fi
  if ! check_pristine_revision "$1" "$2" "$3" 2> /dev/null; then
    if [[ ! -f "$record" ]] ||
        ! check_patched_revision "$1" "$2" "$3" "$record" 2> /dev/null; then
      echo "$3 source has changes that are not the carried patch" >&2
      return 1
    fi
    git -C "$2" apply -R "$record" || return 1
  fi
  cp -- "$4" "$record" && git -C "$2" apply "$4" || return 1
  check_patched_revision "$@"
}

# move_pinned_checkout PREVIOUS REVISION CHECKOUT NAME
# Move a checkout of the previous pin to the current one. Refuse any local
# change other than the recorded carried patch, so that edits are never lost.
move_pinned_checkout() {
  local record
  if check_revision "$2" "$3" "$4" 2> /dev/null; then return; fi
  check_revision "$1" "$3" "$4" || return 1
  record="$(git -C "$3" rev-parse --absolute-git-dir)/fir-carried.patch" || return 1
  if ! check_pristine_revision "$1" "$3" "$4" 2> /dev/null; then
    if [[ ! -f "$record" ]] ||
        ! check_patched_revision "$1" "$3" "$4" "$record" 2> /dev/null; then
      echo "$4 source has changes that are not the carried patch" >&2
      return 1
    fi
  fi
  if ! git -C "$3" cat-file -e "$2^{commit}" 2> /dev/null; then
    git -C "$3" fetch origin "$2" || return 1
  fi
  if ! check_pristine_revision "$1" "$3" "$4" 2> /dev/null; then
    git -C "$3" apply -R "$record" || return 1
  fi
  git -C "$3" checkout -q --detach "$2" || return 1
  rm -f -- "$record"
  check_pristine_revision "$2" "$3" "$4"
}

check_toolchain() {
  local actual
  actual="$(tr -d '\r\n' < "$2")" || return 1
  if [[ "$actual" != "$1" ]]; then
    echo "toolchain mismatch: $2 ($actual, expected $1)" >&2
    return 1
  fi
}
