"""Read proof registrations in directory order. Run from proofs/."""

from pathlib import Path
import re
import subprocess
import sys
import tomllib


def registrations():
    for directory in sorted(Path("Proof").iterdir()):
        if not directory.is_dir():
            continue
        path = directory / "group.toml"
        with path.open("rb") as source:
            group = tomllib.load(source)
        if group.keys() - {"crate", "types", "imports", "results", "checks"}:
            sys.exit(f"{path}: unknown registration field")
        if ("crate" in group) != (directory / "roots").is_file():
            sys.exit(f"{path}: extraction needs both crate and roots")
        # These three fields become whitespace-separated arguments to extract.sh.
        if not re.fullmatch(r"[A-Za-z]\w*", directory.name):
            sys.exit(f"{path}: invalid group name")
        if "crate" in group and not re.fullmatch(r"[\w-]+", group["crate"]):
            sys.exit(f"{path}: invalid crate name")
        if "types" in group and ("crate" not in group or group["types"] not in ("Types", "RawTypes")):
            sys.exit(f"{path}: invalid types destination")
        for field in ("imports", "results"):
            names = group.get(field)
            if not isinstance(names, list) or not names or not all(
                re.fullmatch(r"[\w']+(?:\.[\w']+)*", name) for name in names
            ):
                sys.exit(f"{path}: expected a nonempty list of Lean names in {field}")
        if not isinstance(group.get("checks"), list):
            sys.exit(f"{path}: expected a list of checks")
        yield directory.name, group


def generate(groups):
    imports = [f"import {name}\n" for _, group in groups for name in group["imports"]]
    results = [f"  ``{name}" for _, group in groups for name in group["results"]]
    template = Path("Audit.lean.in").read_text()
    if template.count("@RESULTS@") != 1 or not results:
        sys.exit("Expected one @RESULTS@ slot and at least one named result")
    Path("Proof/Result.lean").write_text("".join(imports))
    Path("Audit.lean").write_text(template.replace("@RESULTS@", ",\n".join(results)))


def check(group, step):
    if step.keys() == {"lean"}:
        subprocess.run(["lake", "env", "lean", step["lean"]], check=True)
        return

    command = ["cargo", "test", "--locked", "-p", "days"]
    if step.keys() == {"test", "expect"}:
        command += ["--test", step["test"], "--", "--ignored"]
    elif step.keys() == {"lib", "expect"}:
        command += ["--lib", "--", "--ignored", "--exact", step["lib"]]
    else:
        sys.exit(f"{group}: invalid check {step}")
    if not isinstance(step["expect"], list) or not step["expect"]:
        sys.exit(f"{group}: witness needs expected output")
    result = subprocess.run(command + ["--show-output"], stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for pattern in step["expect"]:
        if not any(re.fullmatch(pattern, line) for line in result.stdout.splitlines()):
            sys.exit(f"{group}: missing witness output: {pattern}")


groups = list(registrations())
if sys.argv[1:] == ["generate"]:
    generate(groups)
elif sys.argv[1:] == ["extract"]:
    for name, group in groups:
        if "crate" in group:
            print(name, group["crate"], group.get("types", "Types"))
elif sys.argv[1:] == ["check"]:
    for name, group in groups:
        for step in group["checks"]:
            check(name, step)
else:
    sys.exit("usage: groups.py generate|extract|check")
