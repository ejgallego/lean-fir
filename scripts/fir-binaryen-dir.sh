#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
repo_root="$(cd "$script_dir/.." && pwd -P)"
shared_cache_root=""
shared_cache_root_set=0
print_revision=0
declare -a tools=()

# Single source of truth for the pinned Binaryen revision (Emscripten 5.0.3).
PINNED_BINARYEN_REVISION="version 128 (version_127-18-g2eb472cd6)"

usage() {
  cat <<'EOF'
usage: fir-binaryen-dir.sh [--print-revision] [--repo-root DIR] [--shared-cache-root DIR] [--tool TOOL]...

Resolve and verify the pinned Binaryen bin directory (Emscripten 5.0.3).
Resolution order (read-only, fail-closed):
  1. FIR_BINARYEN_DIR (explicit bin override; never falls back if set)
  2. FIR_LCNF_C_WASM_DEPS/emsdk/upstream/bin (explicit deps root override; never falls back if set)
  3. <git-common-repo>/.emsdk_cache/<pinned-emsdk-commit>/upstream/bin (if present)
  4. <repo-root>/.deps/lcnf-c-wasm/emsdk/upstream/bin (worktree-local fallback)
EOF
}

die() {
  printf 'fir-binaryen-dir: %s\n' "$*" >&2
  exit 1
}

while (($# > 0)); do
  case "$1" in
    --print-revision)
      print_revision=1
      shift
      ;;
    --repo-root)
      (($# >= 2)) || die "--repo-root requires a value"
      repo_root="$2"
      shift 2
      ;;
    --shared-cache-root)
      (($# >= 2)) || die "--shared-cache-root requires a value"
      shared_cache_root="$2"
      shared_cache_root_set=1
      shift 2
      ;;
    --tool)
      (($# >= 2)) || die "--tool requires a value"
      case "$2" in
        wasm-opt|wasm-as|wasm-dis|wasm-merge|wasm-metadce)
          tools+=("$2")
          ;;
        *)
          die "unsupported Binaryen tool: $2"
          ;;
      esac
      shift 2
      ;;
    --help|-h)
      usage
      exit 0
      ;;
    *)
      die "unknown argument: $1"
      ;;
  esac
done

if (( print_revision == 1 )); then
  printf '%s\n' "$PINNED_BINARYEN_REVISION"
  exit 0
fi

if ((${#tools[@]} == 0)); then
  tools=(wasm-opt)
fi

[[ -d "$repo_root" ]] || die "repository root does not exist: $repo_root"
repo_root="$(cd "$repo_root" && pwd -P)"

pins_file="$repo_root/integration/lcnf-c-wasm/toolchain-pins.sh"
[[ -f "$pins_file" ]] || die "missing toolchain pins file: $pins_file"
# shellcheck source=../integration/lcnf-c-wasm/toolchain-pins.sh
# shellcheck disable=SC1090
source "$pins_file"
[[ -n "${FIR_LCNF_C_EMSDK_VERSION:-}" && -n "${FIR_LCNF_C_EMSDK_COMMIT:-}" ]] ||
  die "toolchain pins missing Emscripten version or commit: $pins_file"

verify_binaryen_dir() {
  local dir="$1"
  local source_label="$2"
  local tool path actual expected

  if [[ ! -d "$dir" ]]; then
    die "missing pinned Binaryen directory ($source_label): $dir"
  fi
  for tool in "${tools[@]}"; do
    path="$dir/$tool"
    if [[ ! -f "$path" || ! -x "$path" ]]; then
      die "missing executable pinned Binaryen tool ($source_label): $path"
    fi
    if ! actual="$("$path" --version 2>&1)"; then
      die "failed to query Binaryen revision ($source_label) for $path: $actual"
    fi
    expected="$tool $PINNED_BINARYEN_REVISION"
    if [[ "$actual" != "$expected" ]]; then
      die "Binaryen revision mismatch ($source_label) for $path: expected '$expected', got '$actual'"
    fi
  done
  (cd "$dir" && pwd -P)
}

# 1. Explicit Binaryen bin override: fail closed and never fall back.
if [[ "${FIR_BINARYEN_DIR+x}" == "x" ]]; then
  [[ -n "$FIR_BINARYEN_DIR" ]] ||
    die "FIR_BINARYEN_DIR is set but empty; unset it or point it to Emscripten ${FIR_LCNF_C_EMSDK_VERSION}'s upstream/bin directory"
  verify_binaryen_dir "$FIR_BINARYEN_DIR" "FIR_BINARYEN_DIR"
  exit 0
fi

# 2. Explicit nonempty lcnf-c-wasm dependency root override: fail closed and never fall back.
if [[ -n "${FIR_LCNF_C_WASM_DEPS:-}" ]]; then
  [[ -d "$FIR_LCNF_C_WASM_DEPS" ]] ||
    die "missing lcnf-c-wasm dependency root (FIR_LCNF_C_WASM_DEPS): $FIR_LCNF_C_WASM_DEPS"
  verify_binaryen_dir "$FIR_LCNF_C_WASM_DEPS/emsdk/upstream/bin" "FIR_LCNF_C_WASM_DEPS"
  exit 0
fi

# 3. Optional pre-populated read-only shared emsdk cache (never mutated here).
shared_dir=""
if (( shared_cache_root_set == 1 )); then
  if [[ -n "$shared_cache_root" ]]; then
    shared_dir="$shared_cache_root/$FIR_LCNF_C_EMSDK_COMMIT/upstream/bin"
  fi
elif [[ -e "$repo_root/.git" ]]; then
  if git_common_dir="$(git -C "$repo_root" rev-parse --path-format=absolute --git-common-dir 2>/dev/null)"; then
    common_repo_root="$(cd "$git_common_dir/.." && pwd -P)"
    shared_dir="$common_repo_root/.emsdk_cache/$FIR_LCNF_C_EMSDK_COMMIT/upstream/bin"
  fi
fi

if [[ -n "$shared_dir" && -e "$shared_dir" ]]; then
  verify_binaryen_dir "$shared_dir" "shared emsdk cache"
  exit 0
fi

# 4. Worktree-local repository fallback.
repo_fallback="$repo_root/.deps/lcnf-c-wasm/emsdk/upstream/bin"
if [[ ! -d "$repo_fallback" ]]; then
  die "missing pinned Binaryen directory (repo fallback): $repo_fallback (set FIR_BINARYEN_DIR or FIR_LCNF_C_WASM_DEPS, or run bash integration/lcnf-c-wasm/setup-emscripten.sh --tools-only)"
fi
verify_binaryen_dir "$repo_fallback" "repo fallback"
