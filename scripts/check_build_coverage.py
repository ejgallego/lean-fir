#!/usr/bin/env python3
"""Check that a gate builds every tracked Fir and FirTalos file.

A file that nothing imports is skipped by every build, so it can break unnoticed. This
follows imports from the modules that `make check`, `make talos-check`, `make blueprint`,
`make blueprint-targets` and the artifact check build. It reads source files only.

The Blueprint build is slow and runs at landings only, so a file that only the Blueprint
builds counts as an error too.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

# Source folders and the module prefix that each one holds.
TREES = (("", "Fir"), ("integration/talos/", "FirTalos"), ("blueprint/", "FirBlueprint"))
CHECKED = ("Fir", "FirTalos")
ARTIFACT = "integration/talos/artifact/"

# Files that no gate builds on purpose, each with its reason.
EXCEPTIONS = {
    f"FirTalos.Binary.PanicCore{part}": "waiting for the import of PanicCoreWhole in FirTalos/Binary.lean"
    for part in ("Trace", "Prefix", "Simulation", "Entry", "Call", "Whole")
}

IMPORT = re.compile(r"(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([^\s;]+)")


def imports(source: str) -> list[str]:
    """Modules named in the header of a Lean file; comments and later text do not count."""
    found, position = [], 0
    blank = re.compile(r"\s+|--[^\n]*|(?:module|prelude)\b")
    while position < len(source):
        if source.startswith("/-", position):
            depth, position = 1, position + 2
            while depth and position < len(source):
                pair = source[position:position + 2]
                depth += {"/-": 1, "-/": -1}.get(pair, 0)
                position += 2 if pair in ("/-", "-/") else 1
        elif match := blank.match(source, position):
            position = match.end()
        elif match := IMPORT.match(source, position):
            found.append(match.group(1))
            position = match.end()
        else:
            break
    return found


def build_roots(script: str) -> set[str]:
    """Modules given to `lake build` in the Makefile or in a shell script."""
    roots = set()
    for command in re.findall(r"""(?:lake|root_lake\[@\]\}") build((?:[^\n\\;]|\\\n)*)""", script):
        for word in command.replace("\\\n", " ").split():
            name = word.lstrip("+").split(":")[0]
            if re.fullmatch(r"Fir\w*(?:\.\w+)*", name):
                roots.add(name)
    return roots


def without_blueprint(makefile: str) -> str:
    """The Makefile without the recipes of its Blueprint targets."""
    return re.sub(r"^blueprint[\w-]*:.*\n(?:\t.*\n|\n)*", "", makefile, flags=re.MULTILINE)


def unreached(modules: dict[str, list[str]], roots: set[str]) -> set[str]:
    seen, todo = set(), [root for root in roots if root in modules]
    while todo:
        module = todo.pop()
        if module not in seen:
            seen.add(module)
            todo += [name for name in modules[module] if name in modules]
    return set(modules) - seen


def load(root: Path) -> tuple[dict[str, list[str]], set[str], set[str]]:
    """All modules with their imports, the modules that gates build, and those among them
    that a gate other than the Blueprint builds."""
    files = subprocess.run(["git", "ls-files", "-z", "--", "*.lean"], cwd=root, check=True,
                           capture_output=True, text=True).stdout.split("\0")
    executables = {folder + exe["root"] for folder in ("", ARTIFACT) for exe in
                   tomllib.loads((root / folder / "lakefile.toml").read_text())["lean_exe"]}
    modules, roots, blueprint = {}, {"Fir", "FirTalos"}, {"FirBlueprint"}
    for file in files:
        if not file or not (root / file).exists():
            continue
        for folder, prefix in TREES:
            name = file.removeprefix(folder).removesuffix(".lean").replace("/", ".")
            if file.startswith(folder) and (name == prefix or name.startswith(prefix + ".")):
                modules[name] = imports((root / file).read_text())
                if name.startswith("FirBlueprint.Targets"):
                    blueprint.add(name)
        if file.startswith("blueprint/Tests/") or file.removesuffix(".lean") in executables:
            name = file.removesuffix(".lean").replace("/", ".")
            modules[name] = imports((root / file).read_text())
            (blueprint if file.startswith("blueprint/") else roots).add(name)
    makefile = (root / "Makefile").read_text()
    roots |= build_roots(without_blueprint(makefile)) | build_roots((root / ARTIFACT / "check.sh").read_text())
    return modules, roots | blueprint | build_roots(makefile), roots


def main() -> int:
    argparse.ArgumentParser(description=__doc__).parse_args()
    modules, roots, early = load(ROOT)
    checked = {name for name in modules if name.split(".")[0] in CHECKED}
    missing = unreached(modules, roots) & checked
    late = sorted((unreached(modules, early) & checked) - missing)
    unknown = sorted(set(EXCEPTIONS) - checked)
    unbuilt = sorted(missing - set(EXCEPTIONS))
    for name in sorted(set(EXCEPTIONS) & checked - missing):
        print(f"note: {name} is built now; remove its exception")
    for name in unknown:
        print(f"error: the exception {name} names no tracked file")
    for name in unbuilt:
        print(f"error: no gate builds {name}")
    for name in late:
        print(f"error: only the Blueprint builds {name}")
    if unbuilt or unknown or late:
        print("Import the file from a module that a gate builds, add it to a Makefile target, "
              "or add an exception with a reason in scripts/check_build_coverage.py.")
        return 1
    print(f"PASS: gates build {len(checked - missing)} of {len(checked)} Fir and FirTalos files; "
          f"{len(missing)} exceptions")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
