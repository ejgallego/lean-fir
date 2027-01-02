#!/usr/bin/env python3
"""Run the axiom walk on small compiled files, including the case that Lean misses."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
WALK = ROOT / "scripts" / "axiom_walk.lean"
REPRO = ROOT / "bugs" / "repro" / "LeanCollectAxioms"
SCRATCH = ROOT / ".deps" / "tmp"
SCRATCH.mkdir(parents=True, exist_ok=True)

USES = """import Defs
theorem user (h : Evidence) : Evidence := h
theorem clean (p : Prop) (h : p) : p := h
"""


class AxiomWalkTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.scratch = tempfile.TemporaryDirectory(dir=SCRATCH)
        cls.dir = Path(cls.scratch.name)
        library = subprocess.check_output(
            ["lean", "--print-libdir"], cwd=ROOT, text=True
        ).strip()
        cls.env = {**os.environ, "LEAN_PATH": f"{cls.dir}{os.pathsep}{library}"}
        shutil.copy(REPRO / "Defs.lean", cls.dir / "Defs.lean")
        workers = min(8, os.cpu_count() or 4)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            wave1 = [
                ("Defs", None),
                ("Clean", "theorem fine (p : Prop) (h : p) : p := h\n"),
                ("Choice", "theorem em (p : Prop) : p ∨ ¬p := Classical.em p\n"),
                ("Hole", "theorem hole : 0 = 1 := sorry\n"),
                ("Hidden", "module\npublic axiom hiddenBad : 0 = 1\n"
                           "public theorem sealed : 0 = 1 := hiddenBad\n"),
            ]
            for future in [pool.submit(cls.compile, name, text) for name, text in wave1]:
                future.result()
            wave2 = [
                ("Uses", USES),
                ("Proof", "import Defs\ntheorem inner : 0 = 1 := bad\n"
                          "theorem outer : 0 = 1 := inner\n"),
                ("UsesHidden", "import Hidden\ntheorem user : 0 = 1 := sealed\n"),
            ]
            for future in [pool.submit(cls.compile, name, text) for name, text in wave2]:
                future.result()
            walk_cases = [
                ("Uses",),
                ("Proof",),
                ("UsesHidden",),
                ("Hole",),
                ("Clean",),
                ("Choice",),
                ("--prefix", "Defs", "Clean", "Uses"),
                ("--except", "inner=bad", "Proof"),
                ("--except", "inner=bad", "--except", "outer=bad", "Proof"),
                ("--except", "fine=bad", "Clean"),
                ("--except", "missing=bad", "Clean"),
                (),
                ("--unknown", "Clean"),
                ("--except", "fine", "Clean"),
            ]
            futures = {args: pool.submit(cls._run_walk, *args) for args in walk_cases}
            cls._walk_cache = {args: future.result() for args, future in futures.items()}

    @classmethod
    def tearDownClass(cls) -> None:
        cls.scratch.cleanup()

    @classmethod
    def compile(cls, name: str, text: str | None = None) -> None:
        if text is not None:
            (cls.dir / f"{name}.lean").write_text(text, encoding="utf-8")
        # Run from ROOT, so that elan selects the project's toolchain.
        subprocess.run(
            ["lean", "-R", str(cls.dir), "-o", str(cls.dir / f"{name}.olean"),
             str(cls.dir / f"{name}.lean")],
            cwd=ROOT, env=cls.env, check=True, capture_output=True,
        )

    @classmethod
    def _run_walk(cls, *args: str) -> subprocess.CompletedProcess:
        return subprocess.run(
            ["lean", "--run", str(WALK), *args],
            cwd=ROOT, env=cls.env, capture_output=True, text=True,
        )

    def walk(self, *args: str) -> subprocess.CompletedProcess:
        cached = self._walk_cache.get(args)
        if cached is not None:
            return cached
        return self._run_walk(*args)

    def test_finds_axiom_in_the_type_of_a_structure_field(self) -> None:
        result = self.walk("Uses")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("disallowed axiom: bad", result.stderr)
        self.assertIn("path: user -> Evidence -> ", result.stderr)

    def test_finds_axiom_through_proofs(self) -> None:
        result = self.walk("Proof")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("disallowed axiom: bad", result.stderr)

    def test_finds_axiom_behind_a_module_theorem(self) -> None:
        result = self.walk("UsesHidden")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("path: user -> sealed -> hiddenBad", result.stderr)

    def test_rejects_unfinished_proof(self) -> None:
        result = self.walk("Hole")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("disallowed axiom: sorryAx", result.stderr)

    def test_accepts_clean_and_standard(self) -> None:
        for module in ("Clean", "Choice"):
            with self.subTest(module=module):
                result = self.walk(module)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("PASS", result.stdout)

    def test_prefix_audits_imported_modules(self) -> None:
        result = self.walk("--prefix", "Defs", "Clean", "Uses")
        self.assertEqual(result.returncode, 1, result.stdout)

    def test_exception_covers_only_its_declaration(self) -> None:
        result = self.walk("--except", "inner=bad", "Proof")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("path: outer -> inner -> bad", result.stderr)
        result = self.walk("--except", "inner=bad", "--except", "outer=bad", "Proof")
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_rejects_old_and_unknown_exceptions(self) -> None:
        for exception in ("fine=bad", "missing=bad"):
            with self.subTest(exception=exception):
                self.assertEqual(self.walk("--except", exception, "Clean").returncode, 1)

    def test_rejects_wrong_use(self) -> None:
        for args in ((), ("--unknown", "Clean"), ("--except", "fine", "Clean")):
            with self.subTest(args=args):
                self.assertEqual(self.walk(*args).returncode, 2)


if __name__ == "__main__":
    unittest.main()
