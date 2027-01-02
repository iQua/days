"""Mac release test. From the Days root, python3 -B executor/tests/viz-build/metal.py."""
import os
from pathlib import Path
import shutil
import sys
import tempfile

from check import EXAMPLE, copy_sources, run


def main():
    with tempfile.TemporaryDirectory(prefix="viz-metal-") as d:
        root = Path(d).resolve()
        copy_sources(root)
        verified = root / "verified"
        env = dict(os.environ, CARGO_TARGET_DIR=str(root / "target"))
        run(sys.executable, "-B", "executor/build-viz.py", "--example", EXAMPLE, "--metal",
            "--evidence", verified, cwd=root, env=env)
        binary = root / "target/release/examples" / EXAMPLE
        # The mutation test needs the actual shader. Expanding includes in
        # the template alone misses the feature choices made by build.rs.
        shutil.copyfile(verified / "metal_kernels.metal", root / "executor/src/metal_kernels.metal")
        run(sys.executable, "-B", "executor/tests/test_viz_guard.py", "--metal", verified / "libviz_metal.rlib",
            verified / "Out", binary, verified / "Out.rlib", cwd=root)


if __name__ == "__main__":
    main()
