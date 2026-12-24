"""Test mutate-all.py with a script whose planted errors need neither Rust nor Lean."""

import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest

SCRIPT = r"""#!/usr/bin/env bash
if [[ -n ${LOOK:-} ]]; then
  for label in good lives other unread broken; do printf '%s\0' "$label" file old new; done
  exit
fi
echo "$MUTANTS" >> "$CALLS"
echo "snapshot base"
mkdir -p "$EXTRACTED" && touch "$EXTRACTED/key.tar" "$TMPDIR/copy"
case $MUTANTS in
  good) echo "error: Proof/A.lean:1:2: unsolved goals"; echo "PASS good failed in A.a and ..." ;;
  lives) echo "Mutation survived: lives" >&2; exit 1 ;;
  other) echo "Expected 'x' in Proof/A.lean, got error: Proof/B.lean:1:2: Type mismatch"; exit 1 ;;
  unread) echo "Expected 'x' in Proof/A.lean, got error: Proof/A.lean:1:0: failed to open file"; exit 1 ;;
  broken) [[ -z ${WAIT:-} ]] || sleep 60; echo "No space left on device"; exit 1 ;;
esac
"""


class All(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)
        proofs = self.tmp / "checkout/proofs"
        proofs.mkdir(parents=True)
        for name in ("mutate-all.py", "plant.py"):
            shutil.copy(Path(__file__).with_name(name), proofs)
        (proofs / "mutate-x.sh").write_text(SCRIPT)
        (proofs / "mutate-x.sh").chmod(0o755)
        (self.tmp / "copies").mkdir()
        self.env = os.environ | {"CALLS": str(self.tmp / "calls"), "TMPDIR": str(self.tmp / "copies")}
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=test", "-c", "user.email=test", "commit", "-qm", "test")

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.tmp / "checkout", check=True)

    def start(self, *args, **env):
        return subprocess.Popen(
            [sys.executable, self.tmp / "checkout/proofs/mutate-all.py", self.tmp / "results", *args],
            env=self.env | env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    def calls(self):
        calls = (self.tmp / "calls").read_text().split()
        (self.tmp / "calls").write_text("")
        return calls

    def results(self):
        return {file.name.split(".")[1]: file.read_text().split("\n")[0]
                for file in self.tmp.glob("results/*/mutate-x.*.txt")}

    def test_each_result_and_a_second_call(self):
        first = self.start("--slots", "3")
        output = first.communicate()[0]
        self.assertEqual(first.returncode, 1, output)
        self.assertEqual(self.results(), {
            "good": "expected", "lives": "survived", "other": "other message", "unread": "script error",
            "broken": "script error"})
        self.assertIn("1 expected, 1 other message, 2 script error, 1 survived\n", output)
        self.assertIn("other message: mutate-x.other: Expected 'x' in Proof/A.lean, got", output)
        self.assertCountEqual(self.calls(), ["good", "lives", "other", "unread", "broken"])
        self.start().communicate()
        self.assertEqual(self.calls(), ["unread", "broken"])
        self.assertEqual(list((self.tmp / "copies").iterdir()), [])

    def test_success(self):
        run = self.start("--only", "good")
        output = run.communicate()[0]
        self.assertEqual(run.returncode, 0, output)

    def test_a_stop_ends_what_runs_and_writes_no_result(self):
        run = self.start("--slots", "5", WAIT="1")
        while len(self.results()) < 4:
            time.sleep(0.1)
        run.send_signal(signal.SIGTERM)
        begin = time.monotonic()
        self.assertIn("1 not run", run.communicate()[0])
        self.assertLess(time.monotonic() - begin, 20)
        self.assertNotIn("broken", self.results())
        self.assertEqual(list((self.tmp / "copies").iterdir()), [])

    def test_a_changed_checkout(self):
        (self.tmp / "checkout/new").write_text("")
        self.assertIn("differs from its commit", self.start().communicate()[0])
        self.assertFalse((self.tmp / "calls").exists())

    def test_a_command_that_starts_each_one(self):
        through = self.tmp / "through"
        through.write_text('#!/usr/bin/env bash\necho "$1" >> "$CALLS"\nshift\n"$@"\n')
        through.chmod(0o755)
        self.start("--only", "good", "--through", str(through)).communicate()
        self.assertEqual(self.calls(), ["mutant", "mutate-x.good", "good"])


if __name__ == "__main__":
    unittest.main()
