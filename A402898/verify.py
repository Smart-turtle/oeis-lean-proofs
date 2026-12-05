"""Recheck this proof against a built checkout of the pinned Mathlib revision."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

SOURCE = Path(__file__).resolve().parent
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"


def build():
    modules = {file.stem: file for file in SOURCE.glob("*.lean")}
    finished = set()
    with tempfile.TemporaryDirectory(prefix="a402898-lean-") as destination:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join([destination, env.get("LEAN_PATH", "")])

        def check(name):
            if name in finished:
                return
            source = modules[name]
            for dependency in re.findall(r"^import\s+(\w+)\s*$", source.read_text(encoding="utf-8-sig"), re.M):
                if dependency in modules:
                    check(dependency)
            print("Checking", name, flush=True)
            subprocess.run(["lean", "--trust=0", "-o", str(Path(destination) / (name + ".olean")),
                            source.name], cwd=SOURCE, env=env, check=True)
            finished.add(name)

        check("A402898")
        check("A402898Family")
        print("Verified", len(finished), "local modules.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--inside-lake"]:
        build()
    elif len(sys.argv) == 2:
        checkout = Path(sys.argv[1]).resolve()
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
        if revision != MATHLIB_REV:
            sys.exit(f"Expected Mathlib {MATHLIB_REV}, found {revision}")
        subprocess.run(["lake", "env", sys.executable, str(Path(__file__).resolve()), "--inside-lake"],
                       cwd=checkout, check=True)
    else:
        sys.exit("Usage: python verify.py PATH_TO_BUILT_MATHLIB_CHECKOUT")
