"""Check the effective compiler arguments, including flags from Cargo config."""
import os
from pathlib import Path
import subprocess
import sys

compiler, *args = sys.argv[1:]
if "--crate-name" in args and "--crate-type" in args:
    name = args[args.index("--crate-name") + 1]
    kind = args[args.index("--crate-type") + 1]
    if name in ("days", "days_executor") and kind == "lib":
        cfg = [args[i + 1] if arg == "--cfg" else arg[6:]
               for i, arg in enumerate(args) if arg == "--cfg" or arg.startswith("--cfg=")]
        expected = ['feature="metal"'] if os.environ["DAYS_VIZ_METAL"] == "1" else []
        if name == "days_executor":
            expected.append('feature="default"')
            if os.environ["DAYS_VIZ_PHASE"] == "observed":
                expected.append('feature="viz"')
        if sorted(cfg) != sorted(expected):
            sys.exit(f"conflicting effective cfg for {name}: {cfg}")
    if (kind == "bin" and name != "build_script_build" and os.environ.get("CARGO_PKG_NAME") == "days-sh"
            and os.environ["DAYS_VIZ_METAL"] == "1"):
        # Freeze the generic entry once using the consumer's ordinary --extern
        # and dependency paths. Both links must use that same read-only rlib.
        bridge = Path(__file__).with_name("libviz_metal.rlib")
        if os.environ["DAYS_VIZ_PHASE"] == "ordinary":
            executor, = [a for a in args if a.startswith("days_executor=")]
            deps = [a for a in args if a.startswith("dependency=")]
            subprocess.run([compiler, "--edition=2021", "-O", "--crate-name", "ordinary_metal",
                            "--crate-type=rlib", "-Ccodegen-units=1", "-Cembed-bitcode=no",
                            "--extern", executor, *["-L" + d for d in deps],
                            os.environ["DAYS_VIZ_BRIDGE_SRC"], "-o", bridge],
                           check=True, close_fds=False)  # preserve Cargo jobserver descriptors
            bridge.chmod(0o444)
        args += ["--extern", f"ordinary_metal={bridge}"]
os.execvp(compiler, [compiler, *args])
