#!/usr/bin/env python3
from __future__ import annotations

import unittest

from check_build_coverage import build_roots, imports, unreached, without_blueprint


class BuildCoverageTests(unittest.TestCase):
    def test_reads_every_kind_of_import(self) -> None:
        source = ("/- Copyright\n/- nested -/ import No.One\n-/\nmodule\n\npublic import A.B\n"
                  "import all C -- import No.Two\nmeta import D\npublic meta import E\nimport F import G\n")
        self.assertEqual(imports(source), ["A.B", "C", "D", "E", "F", "G"])

    def test_ignores_text_after_the_header(self) -> None:
        self.assertEqual(imports("import A\n\n/-! doc -/\nnamespace X\nimport B\n"), ["A"])

    def test_reads_modules_from_makefile_builds(self) -> None:
        makefile = ("x:\n\t@run -- lake build Fir.A \\\n\t\t+Fir.B +FirTalos.C:olean; \\\n"
                    "\tlake exe Fir.No\nbeam:\n\tlean-beam sync Fir/D.lean\n")
        self.assertEqual(build_roots(makefile), {"Fir.A", "Fir.B", "FirTalos.C"})

    def test_reads_modules_from_shell_script_builds(self) -> None:
        script = ('  "${root_lake[@]}" build \\\n    Fir.A \\\n    Fir.A:c \\\n    fir-exe\n}\n'
                  "( cd x; lake build +FirTalos.B )\n")
        self.assertEqual(build_roots(script), {"Fir.A", "FirTalos.B"})

    def test_leaves_out_what_only_the_blueprint_builds(self) -> None:
        makefile = ("blueprint: x\n\t@cd blueprint; \\\n\tlake build Fir.A\n\nblueprint-targets:\n"
                    "\tlake build +Fir.B\n\ncheck:\n\tlake build Fir.C\n")
        self.assertEqual(build_roots(makefile), {"Fir.A", "Fir.B", "Fir.C"})
        self.assertEqual(build_roots(without_blueprint(makefile)), {"Fir.C"})

    def test_finds_files_and_whole_groups_that_nothing_builds(self) -> None:
        modules = {"Fir": ["Fir.A"], "Fir.A": ["Lean"], "Fir.Lost": ["Fir.A"],
                   "Fir.Top": ["Fir.Low"], "Fir.Low": []}
        self.assertEqual(unreached(modules, {"Fir"}), {"Fir.Lost", "Fir.Top", "Fir.Low"})
        self.assertEqual(unreached(modules, {"Fir", "Fir.Top"}), {"Fir.Lost"})


if __name__ == "__main__":
    unittest.main()
