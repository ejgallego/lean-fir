#!/usr/bin/env python3
"""Focused tests for Blueprint target-module discovery."""

from pathlib import Path
import tempfile
import unittest

import audit_blueprint_axioms as audit


ROOT = Path(__file__).resolve().parents[1]
SCRATCH = ROOT / ".deps" / "tmp"
SCRATCH.mkdir(parents=True, exist_ok=True)


class TargetDiscoveryTests(unittest.TestCase):
    def test_discovers_recursive_modules_and_includes_draft(self) -> None:
        with tempfile.TemporaryDirectory(dir=SCRATCH) as scratch:
            targets = Path(scratch) / "FirBlueprint" / "Targets"
            (targets / "nested").mkdir(parents=True)
            (targets / "Admission.lean").touch()
            (targets / "Example.lean").touch()
            (targets / "nested" / "Extra.lean").touch()

            self.assertEqual(
                audit.discover_all_target_modules(Path(scratch)),
                [
                    "FirBlueprint.Targets.Admission",
                    "FirBlueprint.Targets.Example",
                    "FirBlueprint.Targets.nested.Extra",
                ],
            )

    def test_default_discovery_excludes_only_draft_admission(self) -> None:
        with tempfile.TemporaryDirectory(dir=SCRATCH) as scratch:
            targets = Path(scratch) / "FirBlueprint" / "Targets"
            (targets / "Admission").mkdir(parents=True)
            (targets / "Admission" / "Nested.lean").touch()
            (targets / "Admission.lean").touch()
            (targets / "Example.lean").touch()

            self.assertEqual(
                audit.discover_checked_target_modules(Path(scratch)),
                [
                    "FirBlueprint.Targets.Admission.Nested",
                    "FirBlueprint.Targets.Example",
                ],
            )


if __name__ == "__main__":
    unittest.main()
