#!/usr/bin/env python3
"""Audit Lean axiom dependencies across FirBlueprint target modules.

Verifies that every declaration in the requested Blueprint modules depends only
on the standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).
Temporary Lean driver scripts live strictly inside worktree-local `.deps/tmp`.
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
import tempfile
from pathlib import Path


DEFAULT_UMBRELLA_MODULES = [
    "FirBlueprint.Targets.Common",
    "FirBlueprint.Targets.CoreFragmentUniversal",
    "FirBlueprint.Targets.JoinFragmentPreservation",
    "FirBlueprint.Targets.ScalarFragmentUniversalPreservation",
    "FirBlueprint.Targets.CapturedRealAlgorithms",
    "FirBlueprint.Targets.ArithFragmentPreservation",
    "FirBlueprint.Targets.ArrayFragmentPreservation",
    "FirBlueprint.Targets.ReuseFragmentTrackedPreservation",
    "FirBlueprint.Targets.UnifiedFragmentEndToEnd",
    "FirBlueprint.Targets.UnifiedFragmentShowcasePreservation",
    "FirBlueprint.Targets.UnifiedFragmentInitialFailure",
    "FirBlueprint.Targets.ResidentLinkerRefinement",
    "FirBlueprint.Targets.BinaryRoundTripUnconditional",
    "FirBlueprint.Targets.NatFragmentWasmBytes",
    "FirBlueprint.Targets.ResidentArithZeroImport",
]


def discover_all_target_modules(blueprint_dir: Path) -> list[str]:
    targets_dir = blueprint_dir / "FirBlueprint" / "Targets"
    modules = []
    for path in sorted(targets_dir.glob("*.lean")):
        modules.append(f"FirBlueprint.Targets.{path.stem}")
    return modules


def build_driver_source(modules: list[str]) -> str:
    imports = "\n".join(f"import {mod}" for mod in modules)
    mod_array = ",\n    ".join(f"`{mod}" for mod in modules)
    return f"""{imports}

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let mods : Array Name := #[
    {mod_array}
  ]
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut union : Std.HashSet Name := {{}}
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError "module not found in environment: {{modName}}"
    let names := env.header.moduleData[idx.toNat]!.constNames
    for n in names do
      let axs ← Lean.collectAxioms n
      count := count + 1
      for a in axs do
        if !allowed.contains a then
          throwError "DISALLOWED AXIOM {{a}} in {{n}} (module {{modName}})"
        union := union.insert a
  IO.println s!"PASS: {{count}} audited constants across {{mods.size}} modules; axioms {{union.toList}}"
"""


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        type=Path,
        default=Path.cwd(),
        help="FIR repository/worktree root (default: cwd).",
    )
    parser.add_argument(
        "--all-targets",
        action="store_true",
        help="Audit every module under blueprint/FirBlueprint/Targets/.",
    )
    parser.add_argument(
        "--build",
        action="store_true",
        help="Run `lake -d blueprint build` on the selected modules before auditing.",
    )
    parser.add_argument(
        "--threads",
        type=int,
        default=None,
        help="Optional Lake thread cap (`-Kthreads`) when --build is passed.",
    )
    parser.add_argument(
        "modules",
        nargs="*",
        help="Explicit Lean module names to audit (defaults to the Wave 1-4 umbrella).",
    )
    args = parser.parse_args(argv)

    root = args.root.resolve()
    blueprint_dir = root / "blueprint"
    tmp_dir = root / ".deps" / "tmp"
    tmp_dir.mkdir(parents=True, exist_ok=True)

    if args.modules:
        modules = args.modules
    elif args.all_targets:
        modules = discover_all_target_modules(blueprint_dir)
    else:
        modules = list(DEFAULT_UMBRELLA_MODULES)

    if not modules:
        print("No modules selected for axiom audit.", file=sys.stderr)
        return 2

    env = os.environ.copy()
    env.setdefault("TMPDIR", str(tmp_dir))
    if "LAKE_CACHE_DIR" not in env:
        cache_script = root / "scripts" / "fir-lake-cache-path.sh"
        cache_dir = subprocess.check_output(
            ["bash", str(cache_script)], cwd=root, text=True
        ).strip()
        env["LAKE_CACHE_DIR"] = cache_dir
    env.setdefault("LAKE_ARTIFACT_CACHE", "true")
    env.setdefault("LAKE_RESTORE_ARTIFACTS", "true")

    if args.build:
        build_cmd = ["lake", "-d", str(blueprint_dir)]
        if args.threads is not None:
            build_cmd.append(f"-Kthreads={args.threads}")
        build_cmd.extend(["build", *modules])
        subprocess.run(build_cmd, cwd=root, env=env, check=True)

    fd, driver_path_str = tempfile.mkstemp(
        prefix="audit_blueprint_axioms_", suffix=".lean", dir=str(tmp_dir)
    )
    driver_path = Path(driver_path_str)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as handle:
            handle.write(build_driver_source(modules))
        audit_cmd = [
            "lake",
            "-d",
            str(blueprint_dir),
            "env",
            "lean",
            str(driver_path),
        ]
        result = subprocess.run(audit_cmd, cwd=root, env=env)
        return result.returncode
    finally:
        driver_path.unlink(missing_ok=True)


if __name__ == "__main__":
    raise SystemExit(main())
