"""Exercise registration without a Rust or Lean build."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


class Registration(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "Audit.lean.in").write_text("#[\n@RESULTS@\n]\n")
        for name in ("Zulu", "Alpha"):
            group = self.root / "Proof" / name
            group.mkdir(parents=True)
            (group / "roots").write_text("days-sh\nrun\n")
            (group / "Spec.lean").write_text(f"namespace {name}\ntheorem ok : True := trivial\nend {name}\n")
            (group / "group.toml").write_text(
                f'crate = "days-sh"\nimports = ["Proof.{name}.Spec"]\n'
                f'results = ["{name}.ok"]\n'
                f'checks = [{{ test = "{name}", expect = ["PASS 2 cases"] }}]\n'
            )

    def groups(self, action, *, fails=False):
        result = subprocess.run(
            [sys.executable, "-I", Path(__file__).with_name("groups.py"), action],
            cwd=self.root, text=True, capture_output=True,
            env={**os.environ, "PATH": f'{self.root}:{os.environ["PATH"]}'},
        )
        self.assertEqual(result.returncode == 0, not fails, result)
        return result.stderr if fails else result.stdout

    def test_sorted_groups_generate_both_files_from_scratch(self):
        self.assertEqual(self.groups("extract"), "Alpha days-sh Types\nZulu days-sh Types\n")
        (self.root / "Proof/Result.lean").write_text("import Stale\n")
        self.groups("generate")
        self.assertEqual((self.root / "Proof/Result.lean").read_text(),
                         "import Proof.Alpha.Spec\nimport Proof.Zulu.Spec\n")
        self.assertEqual((self.root / "Audit.lean").read_text(),
                         "#[\n  ``Alpha.ok,\n  ``Zulu.ok\n]\n")

    def test_missing_manifest_or_roots_fails(self):
        (self.root / "Proof/Alpha/roots").unlink()
        self.assertIn("Alpha", self.groups("extract", fails=True))
        (self.root / "Proof/Alpha/roots").write_text("days-sh\nrun\n")
        (self.root / "Proof/Zulu/group.toml").unlink()
        self.assertIn("Zulu", self.groups("generate", fails=True))

    def test_result_without_a_declaration_fails(self):
        spec = self.root / "Proof/Alpha/Spec.lean"
        for source in ("namespace Alpha\ntheorem okay : True := trivial\n", "/-\ntheorem Alpha.ok\n-/\n-- theorem Alpha.ok\n",
                       "theorem ok : True := trivial\n", "namespace Alpha.Inner\ntheorem ok : True := trivial\n",
                       "namespace Alpha\nend Alpha\ntheorem ok : True := trivial\n"):
            spec.write_text(source)
            self.assertIn("Alpha.ok", self.groups("generate", fails=True))
            self.assertFalse((self.root / "Audit.lean").exists())
        for source in ("@[simp] theorem Alpha.ok : True := trivial\n", "namespace Beta\ntheorem _root_.Alpha.ok : True := trivial\n",
                       "namespace Alpha\nnoncomputable section\nend\nprotected noncomputable def\n    ok := 0\n"):
            spec.write_text(source)
            self.groups("generate")

    def test_invalid_extraction_destination_fails(self):
        with (self.root / "Proof/Alpha/group.toml").open("a") as manifest:
            manifest.write('types = "../Zulu/Types"\n')
        self.assertIn("Alpha", self.groups("extract", fails=True))

    def test_witness_order_and_exact_counts(self):
        cargo = self.root / "cargo"
        cargo.write_text('#!/bin/sh\necho "$@"\necho "PASS 2 cases"\n')
        cargo.chmod(0o755)
        output = self.groups("check")
        self.assertLess(output.index("--test Alpha"), output.index("--test Zulu"))
        cargo.write_text('#!/bin/sh\necho "PASS 20 cases"\n')
        self.assertIn("PASS 2 cases", self.groups("check", fails=True))
        cargo.write_text('#!/bin/sh\necho "PASS 2 cases"\nexit 1\n')
        self.groups("check", fails=True)


if __name__ == "__main__":
    unittest.main()
