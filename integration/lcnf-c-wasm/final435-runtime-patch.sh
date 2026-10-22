#!/usr/bin/env bash
# Final-specific source admission; callers own serial access to the checkout.
fir_lcnf_c_apply_final435_uv_patch() {
  local source="$1" installed_header="$2" patch="$3" diff
  [[ "$(git -C "$source" rev-parse HEAD)" == eb6cafb7290e8bd5f2937522d8d804f58f02bafc ]] || {
    echo 'unreviewed final runtime revision' >&2; return 1;
  }
  [[ "$(sha256sum "$patch" | cut -d' ' -f1)" == cbbeacc388d8cf36b4e74302f588e1f837649c66babbe8b86fb641514756c1b7 ]] || {
    echo 'unreviewed final runtime patch' >&2; return 1;
  }
  local header
  for header in "$installed_header" "$source/src/include/lean/lean.h"; do
    [[ "$(sha256sum "$header" | cut -d' ' -f1)" == eb951e1171d39b828e7ad60aed0b90759598b678bfe58cf85c65a1559c021bf9 ]] || {
      echo 'final runtime header mismatch' >&2; return 1;
    }
  done
  [[ -z "$(git -C "$source" ls-files --others --exclude-standard)" ]] || {
    echo 'unreviewed untracked final runtime source' >&2; return 1;
  }
  diff="$(git -C "$source" diff --binary --full-index HEAD)"
  if [[ -z "$diff" ]]; then
    git -C "$source" apply --check "$patch" || return 1
    git -C "$source" apply "$patch" || return 1
  fi
  [[ "$(git -C "$source" diff --binary --full-index HEAD | sha256sum | cut -d' ' -f1)" == e899a8702d9356c19194d637569c47c1ba1f6e5c85f0a6660a846301dd9b0fc6 ]] || {
    echo 'unreviewed final runtime source diff' >&2; return 1;
  }
}
