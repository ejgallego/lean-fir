#!/usr/bin/env python3
"""Audit Lean axiom dependencies across FirBlueprint target modules.

Verifies that every declaration in the requested Blueprint modules depends only
on the standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).
The check itself is `scripts/axiom_walk.lean`.
"""

from __future__ import annotations

import argparse
import os
import subprocess
import sys
from pathlib import Path


DRAFT_TARGET = "FirBlueprint.Targets.Admission"


def discover_all_target_modules(blueprint_dir: Path) -> list[str]:
    targets_dir = blueprint_dir / "FirBlueprint" / "Targets"
    modules = []
    for path in sorted(targets_dir.rglob("*.lean")):
        relative = path.relative_to(targets_dir).with_suffix("")
        modules.append(".".join(("FirBlueprint", "Targets", *relative.parts)))
    return modules


def discover_checked_target_modules(blueprint_dir: Path) -> list[str]:
    return [
        module
        for module in discover_all_target_modules(blueprint_dir)
        if module != DRAFT_TARGET
    ]


def audit_command(root: Path, blueprint_dir: Path, modules: list[str]) -> list[str]:
    """Follow all types and bodies; Lean's stored axiom lists can be too short."""
    return [
        "lake",
        "-d",
        str(blueprint_dir),
        "env",
        "lean",
        "--run",
        str(root / "scripts" / "axiom_walk.lean"),
        *modules,
    ]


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
        help="Also audit the open Admission draft.",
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
        help="Explicit Lean modules (default: all targets except the Admission draft).",
    )
    args = parser.parse_args(argv)

    root = args.root.resolve()
    blueprint_dir = root / "blueprint"
    tmp_dir = root / ".deps" / "tmp"
    tmp_dir.mkdir(parents=True, exist_ok=True)

    if args.all_targets and args.modules:
        parser.error("--all-targets cannot be combined with explicit modules")
    if args.modules:
        modules = args.modules
    elif args.all_targets:
        modules = discover_all_target_modules(blueprint_dir)
    else:
        modules = discover_checked_target_modules(blueprint_dir)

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

    result = subprocess.run(
        audit_command(root, blueprint_dir, modules), cwd=root, env=env
    )
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
