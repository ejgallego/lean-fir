#!/usr/bin/env python3
"""Audit maintained FIR proof sources and force the compiled W6 endpoint gate."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
# Reuse the comment/string-aware lexer and the existing project-axiom registry.
SOURCE_AUDIT = runpy.run_path(str(ROOT / "scripts/validate_trusted_assumptions.py"))
LEAN_CODE = SOURCE_AUDIT["lean_code"]
EXPECTED_AXIOMS = SOURCE_AUDIT["EXPECTED_AXIOMS"]
AXIOM = re.compile(
    r"^\s*(?:(?:private|protected|public|noncomputable)\s+)*"
    r"axiom\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE
)
PLACEHOLDER = re.compile(r"\b(?:sorry|admit)\b")
PROOF_ROOTS = (
    "Fir", "Inspect", "integration/talos/FirTalos",
)

# Declarations that may use a further axiom. No theorem of the project depends on them.
NATIVE_PROBE = "_private.FirTalos.TrustAuditTests.0.FirTalos.TrustAudit.nativeProbe"
WALK_EXCEPTIONS = (
    # The audit's own test of a native axiom.
    (NATIVE_PROBE, f"{NATIVE_PROBE}._native.native_decide.ax_1_1"),
    (f"{NATIVE_PROBE}._native.native_decide.ax_1_1",
     f"{NATIVE_PROBE}._native.native_decide.ax_1_1"),
    # Implementations that only run in the validation corpus.
    ("Fir.Validation.Corpus.NativeEffects.recordImpl", "lcProof"),
    ("Fir.Validation.Corpus.NativeEffects.recordByteArrayImpl", "lcProof"),
)


def walk_command(root: Path) -> list[str]:
    """Follow all types and bodies of FIR and FirTalos; Lean's stored lists can be too short."""
    command = ["lake", "env", "lean", "--run", str(root / "scripts/axiom_walk.lean"),
               "--prefix", "Fir", "--prefix", "FirTalos"]
    for declaration, axiom in WALK_EXCEPTIONS:
        command += ["--except", f"{declaration}={axiom}"]
    return command + ["FirTalos"]


def source_files(root: Path) -> list[Path]:
    files = set(root.glob("*.lean"))
    files.update((root / "integration/talos").glob("*.lean"))
    for relative in PROOF_ROOTS:
        files.update((root / relative).rglob("*.lean"))
    return sorted(files)


def audit_sources(root: Path) -> tuple[list[str], int]:
    errors: list[str] = []
    actual: set[tuple[Path, str]] = set()
    files = source_files(root)
    for path in files:
        relative = path.relative_to(root)
        code = LEAN_CODE(path.read_text(encoding="utf-8"))
        actual.update((relative, name) for name in AXIOM.findall(code))
        for match in PLACEHOLDER.finditer(code):
            line = code.count("\n", 0, match.start()) + 1
            errors.append(f"proof placeholder in {relative}:{line}")
    for path, name in sorted(actual - EXPECTED_AXIOMS):
        errors.append(f"unexpected textual axiom {name} in {path}")
    for path, name in sorted(EXPECTED_AXIOMS - actual):
        errors.append(f"missing registered axiom {name} in {path}")
    return errors, len(files)


def audit_compiled(root: Path, already_prepared: bool = False) -> int:
    """Prepare and audit the same authenticated project as the Talos gate."""
    env = os.environ.copy()
    env.pop("ELAN_TOOLCHAIN", None)
    env["LAKE_CACHE_DIR"] = subprocess.check_output(
        ["bash", str(root / "scripts/fir-lake-cache-path.sh")], cwd=root, text=True
    ).strip()
    env["LAKE_ARTIFACT_CACHE"] = "true"
    env["LAKE_RESTORE_ARTIFACTS"] = "true"
    scratch = root / ".deps/proof-trust/tmp"
    scratch.mkdir(parents=True, exist_ok=True)
    env["TMPDIR"] = str(scratch)
    project = root / ".deps/talos-434/project"
    if not already_prepared:
        subprocess.run(
            ["bash", str(root / "tooling/talos-435/setup.sh")],
            cwd=root, env=env, check=True,
        )
    toolchain = (project / "lean-toolchain").read_text(encoding="utf-8").strip()
    profile = {"leanprover/lean4:v4.34.1": "lean-4.34.1",
               "leanprover/lean4:v4.35.0": "lean-4.35.0",
               "leanprover/lean4:v4.37.0-rc1": "lean-4.37.0-rc1",
               "leanprover/lean4:v4.37.0-rc2": "lean-4.37.0-rc2",
               "leanprover/lean4:v4.37.0": "lean-4.37.0",
               "leanprover/lean4:v4.37.1": "lean-4.37.1"}.get(toolchain)
    if profile is None:
        raise RuntimeError(f"unreviewed Talos toolchain: {toolchain!r}")
    if not already_prepared:
        subprocess.run(
            [sys.executable, str(root / "scripts/validate_trusted_assumptions.py"),
             "--profile", profile, "--lean-project", str(project)],
            cwd=root, env=env, check=True,
        )
        # Refresh the dependency cone before forcing the audit itself. This prevents
        # a stale audit olean from turning the gate green without checking endpoints.
        subprocess.run(
            ["lake", "build", "FirTalos"], cwd=project, env=env, check=True
        )
    with ThreadPoolExecutor(max_workers=2) as pool:
        inventory_future = pool.submit(
            subprocess.run,
            ["lake", "env", "lean", "FirTalos/TrustAudit.lean"],
            cwd=project,
            env=env,
        )
        walk_future = pool.submit(
            subprocess.run,
            walk_command(root),
            cwd=project,
            env=env,
        )
        inventory = inventory_future.result().returncode
        walk = walk_future.result().returncode
    return inventory if inventory != 0 else walk


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument(
        "--already-prepared",
        action="store_true",
        help="Skip setup, toolchain audit, and lake build when the caller just prepared FirTalos.",
    )
    options = parser.parse_args()
    errors, count = audit_sources(ROOT)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"Source trust audit: {count} Lean files, including Talos integration; pass.", flush=True)
    if options.sources_only:
        return 0
    return audit_compiled(ROOT, already_prepared=options.already_prepared)


if __name__ == "__main__":
    raise SystemExit(main())
