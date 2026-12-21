import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).with_name("roots.sh")


class RootsTest(unittest.TestCase):
    def test_fragments_are_sorted_and_deduplicated(self):
        with tempfile.TemporaryDirectory() as tmp:
            group = Path(tmp)
            (group / "roots").write_text("package\nbase\nrepeated\n")
            fragments = group / "roots.d"
            fragments.mkdir()
            (fragments / "Z").write_text("later\nrepeated\n")
            (fragments / "A").write_text("first\nbase\n")
            result = subprocess.check_output(["bash", str(SCRIPT), str(group)], text=True)
            self.assertEqual(result, "base\nrepeated\nfirst\nlater\n")

    def test_no_fragments(self):
        with tempfile.TemporaryDirectory() as tmp:
            group = Path(tmp)
            (group / "roots").write_text("package\nroot\n")
            result = subprocess.check_output(["bash", str(SCRIPT), str(group)], text=True)
            self.assertEqual(result, "root\n")
            (group / "roots.d").mkdir()
            result = subprocess.check_output(["bash", str(SCRIPT), str(group)], text=True)
            self.assertEqual(result, "root\n")


if __name__ == "__main__":
    unittest.main()
