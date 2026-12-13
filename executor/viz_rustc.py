"""Check the effective compiler arguments, including flags from Cargo config."""
import os
import sys

compiler, *args = sys.argv[1:]
if "--crate-name" in args and "--crate-type" in args:
    name = args[args.index("--crate-name") + 1]
    kind = args[args.index("--crate-type") + 1]
    if name in ("days", "days_executor") and kind == "lib":
        cfg = [args[i + 1] if arg == "--cfg" else arg[6:]
               for i, arg in enumerate(args) if arg == "--cfg" or arg.startswith("--cfg=")]
        expected = []
        if name == "days_executor":
            expected.append('feature="default"')
            if os.environ["DAYS_VIZ_PHASE"] == "observed":
                expected.append('feature="viz"')
        if sorted(cfg) != expected:
            sys.exit(f"conflicting effective cfg for {name}: {cfg}")
os.execvp(compiler, [compiler, *args])
