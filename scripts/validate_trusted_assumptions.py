#!/usr/bin/env python3
"""Audit FIR's explicit Lean trust boundary and pinned upstream source."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import os
import re
import subprocess
import sys
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_PROFILE = "lean-4.35.0"


@dataclass(frozen=True)
class AuditProfile:
    pin: str
    version: str
    githash: str


AUDIT_PROFILES = {
    "lean-4.34.1": AuditProfile(
        pin="leanprover/lean4:v4.34.1",
        version="4.34.1",
        githash="5045d0056413266e57c625dcd7c365b10e377c52",
    ),
    "lean-4.35.0": AuditProfile(
        pin="leanprover/lean4:v4.35.0", version="4.35.0",
        githash="eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
    ),
    "lean-4.37.0-rc1": AuditProfile(
        pin="leanprover/lean4:v4.37.0-rc1", version="4.37.0-rc1",
        githash="0b77e12952ad39077d80d8bd6b66d601f225c321",
    ),
    "lean-4.37.0-rc2": AuditProfile(
        pin="leanprover/lean4:v4.37.0-rc2", version="4.37.0-rc2",
        githash="97c12b4b3a30da846df0acb6ea9bedffa21428ea",
    ),
    "lean-4.37.0": AuditProfile(
        pin="leanprover/lean4:v4.37.0", version="4.37.0",
        githash="8ace68f13a4e75a6379035dc8cb6366221ca8c1d",
    ),
    "lean-4.37.1": AuditProfile(
        pin="leanprover/lean4:v4.37.1", version="4.37.1",
        githash="6be762c4573d467cf3159beda61a8e74cc269a36",
    ),
}
EXPECTED_SOURCE_SHA256 = {
    Path("Lean/Compiler/LCNF/AlphaEqv.lean"):
        "f62bf73971d21483f1e285ecc74980bdc12baa0bf5c494fed4dc5d021aeded43",
    Path("Lean/Compiler/LCNF/Basic.lean"):
        "9f86cfac11a407fd0300259723aff0e8f831c7e08eccede4e471c4332f2e6f0b",
    Path("Lean/Compiler/LCNF/SimpCase.lean"):
        "270df8851deb0a5f4c6a656377e83e2cf237e76f70a36301239781839122620b",
    Path("Lean/Compiler/LCNF/ElimDead.lean"):
        "c5a22e15eab79ebd6ef1e8f302095c69aeaccb12275f7468b505b03cde97a582",
}
EXPECTED_LOCAL_SOURCE_SHA256: dict[Path, str] = {}
EXPECTED_AXIOMS: set[tuple[Path, str]] = set()
AXIOM_RE = re.compile(r"^\s*axiom\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.MULTILINE)
PARTIAL_DEF_RE = re.compile(r"^\s*partial\s+def\s+", re.MULTILINE)


_LEAN_OUTSIDE_RE = re.compile(r'--[^\n]*|/-|"(?:\\.|[^"\\])*"|"')
_LEAN_INSIDE_COMMENT_RE = re.compile(r'/-|-/')
_NON_NEWLINE_RE = re.compile(r'[^\n]')


def _blank_preserve_newlines(fragment: str) -> str:
    return _NON_NEWLINE_RE.sub(" ", fragment)


def lean_code(text: str) -> str:
    """Replace Lean comments and string contents while preserving newlines."""
    output: list[str] = []
    pos = 0
    length = len(text)
    while pos < length:
        match = _LEAN_OUTSIDE_RE.search(text, pos)
        if match is None:
            output.append(text[pos:])
            break
        start, end = match.span()
        if start > pos:
            output.append(text[pos:start])
        token = match.group(0)
        if token == "/-":
            output.append("  ")
            pos = end
            depth = 1
            while depth > 0:
                comment_match = _LEAN_INSIDE_COMMENT_RE.search(text, pos)
                if comment_match is None:
                    output.append(_blank_preserve_newlines(text[pos:]))
                    pos = length
                    break
                _, comment_end = comment_match.span()
                output.append(_blank_preserve_newlines(text[pos:comment_end]))
                depth += 1 if comment_match.group(0) == "/-" else -1
                pos = comment_end
        elif token.startswith("--"):
            output.append(" " * (end - start))
            pos = end
        elif token == '"':
            output.append(" ")
            index = end
            while index < length:
                if text[index] == "\\" and index + 1 < length:
                    output.append("  ")
                    index += 2
                elif text[index] == '"':
                    output.append(" ")
                    index += 1
                    break
                else:
                    output.append("\n" if text[index] == "\n" else " ")
                    index += 1
            pos = index
        else:
            output.append(_blank_preserve_newlines(token))
            pos = end
    return "".join(output)


LEAN_VERSION_RE = re.compile(
    r"^Lean \(version ([^,]+), [^,]+, commit ([0-9a-f]{40}), Release\)$"
)


def select_profile(pin: str, version: str, githash: str) -> str | None:
    matches = [
        name for name, profile in AUDIT_PROFILES.items()
        if (profile.pin, profile.version, profile.githash) == (pin, version, githash)
    ]
    return matches[0] if len(matches) == 1 else None


def resolve_lean(project: Path) -> tuple[Path, str, str]:
    env = os.environ.copy()
    env.pop("ELAN_TOOLCHAIN", None)
    lean = Path(subprocess.check_output(
        ["elan", "which", "lean"], cwd=project, env=env, text=True
    ).strip())
    output = subprocess.check_output([lean, "--version"], text=True).strip()
    match = LEAN_VERSION_RE.fullmatch(output)
    if match is None:
        raise ValueError(f"unrecognized Lean identity: {output!r}")
    return lean, match.group(1), match.group(2)


def audit_hashes(
    base: Path, expected_hashes: dict[Path, str], label: str
) -> list[str]:
    errors: list[str] = []
    for relative, expected_digest in expected_hashes.items():
        source = base / relative
        if not source.is_file():
            errors.append(f"missing {label} source: {source}")
            continue
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        if digest != expected_digest:
            errors.append(
                f"{label} source hash changed for {relative}: "
                f"got {digest}, expected {expected_digest}"
            )
    return errors


def audit_axioms(root: Path) -> list[str]:
    actual_axioms: set[tuple[Path, str]] = set()
    for path in sorted((root / "Fir").rglob("*.lean")):
        relative = path.relative_to(root)
        code = lean_code(path.read_text(encoding="utf-8"))
        actual_axioms.update((relative, name) for name in AXIOM_RE.findall(code))

    errors: list[str] = []
    for path, name in sorted(actual_axioms - EXPECTED_AXIOMS):
        errors.append(f"unexpected axiom {name} in {path}")
    for path, name in sorted(EXPECTED_AXIOMS - actual_axioms):
        errors.append(f"missing registered axiom {name} in {path}")
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--profile", choices=sorted(AUDIT_PROFILES), default=DEFAULT_PROFILE
    )
    parser.add_argument(
        "--lean-project", type=Path,
        help="project whose tracked lean-toolchain selects the audited compiler",
    )
    options = parser.parse_args(argv)
    errors: list[str] = []
    if options.profile != DEFAULT_PROFILE and options.lean_project is None:
        errors.append(f"profile {options.profile!r} requires --lean-project")
    project = (options.lean_project or ROOT).resolve()
    toolchain_file = project / "lean-toolchain"
    if not toolchain_file.is_file():
        errors.append(f"missing audited project toolchain: {toolchain_file}")
        toolchain = ""
    else:
        toolchain = toolchain_file.read_text(encoding="utf-8").strip()
    expected_profile = AUDIT_PROFILES[options.profile]
    if toolchain != expected_profile.pin:
        errors.append(
            f"lean-toolchain is {toolchain!r}, expected {expected_profile.pin!r}"
        )

    lean: Path | None = None
    version = ""
    githash = ""
    if not errors:
        try:
            lean, version, githash = resolve_lean(project)
        except (OSError, subprocess.CalledProcessError, ValueError) as error:
            errors.append(f"cannot authenticate Lean compiler: {error}")
    selected = select_profile(toolchain, version, githash) if lean is not None else None
    if lean is not None and selected != options.profile:
        errors.append(
            "unreviewed Lean identity: "
            f"pin={toolchain!r}, version={version!r}, githash={githash!r}"
        )

    source_hashes = dict(EXPECTED_SOURCE_SHA256)
    if options.profile == "lean-4.35.0":
        # Only Basic adds Runtime import and CtorInfo.checkValid in this release.
        source_hashes[Path("Lean/Compiler/LCNF/Basic.lean")] = (
            "833cb3c38140ece99ee25149529e568839379193064f5a210f5fb5ffba08df59"
        )
    elif options.profile in (
        "lean-4.37.0-rc1",
        "lean-4.37.0-rc2",
        "lean-4.37.0",
        "lean-4.37.1",
    ):
        # Basic adds literal reference classification and adjusts field limits.
        source_hashes[Path("Lean/Compiler/LCNF/Basic.lean")] = (
            "180e5650f7c33d713f34c463fbcabdf58152816c447f4f95979876ccc5cf860b"
        )
    if lean is not None:
        errors.extend(audit_hashes(
            lean.parent.parent / "src/lean", source_hashes, "Lean"
        ))
    errors.extend(audit_hashes(ROOT, EXPECTED_LOCAL_SOURCE_SHA256, "local audited"))
    errors.extend(audit_axioms(ROOT))

    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1

    print(
        f"Validated {options.profile} Lean LCNF source hashes with zero "
        "textual axioms under Fir/. "
        "Generated endpoint dependencies are checked separately by make proof-trust."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
