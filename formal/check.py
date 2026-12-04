"""Check the PC-842 lemmas using the pinned Lean release and its standard library."""

import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


SOURCE = Path(__file__).resolve().parent
TOOLCHAIN = "+leanprover/lean4:v4.32.2"
MODULES = ("TwoTerminal", "ProductComparison", "Exhaustion", "NetworkComparison")


def check():
    with TemporaryDirectory(prefix="pc842-lean-") as build:
        env = {**os.environ, "LEAN_PATH": build}
        lean = ["lean", TOOLCHAIN, "-DwarningAsError=true"]
        for module in MODULES:
            output = Path(build) / f"{module}.olean"
            subprocess.run(
                [*lean, "-o", str(output), f"{module}.lean"],
                cwd=SOURCE, env=env, check=True,
            )
            print(f"Verified {module}", flush=True)


if __name__ == "__main__":
    check()
