"""Check the PC-842 lemmas using the pinned Lean release and its standard library."""

import argparse
import json
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory


SOURCE = Path(__file__).resolve().parent
TOOLCHAIN = "+leanprover/lean4:v4.32.2"
MODULES = (
    "TwoTerminal", "ProductComparison", "Exhaustion", "NetworkComparison",
    "Geometry", "Honeycomb", "CellBonds", "MeasureExhaustion", "Certificate",
    "PartitionCoverage", "WiringSemantics", "BondLaw", "NumericalBounds", "VerifiedCell",
    "PhysicalCells", "FiniteLayout", "InfiniteComparison", "KagomeWindows",
    "CylinderMass", "PhysicalInfinity", "Threshold",
)
MATHLIB_REVISION = "905b95818eb32af7874a58b427f50c1711a5e96c"
EXTENSIONS = (
    "MathlibProbability", "MathlibProduct", "MaskEnumeration", "MathlibCoupling",
    "MathlibBondIndex", "MathlibThreshold", "PhysicalWitness", "MartiniProduct", "KagomeThreshold",
)


def cross_check(build, env, lean):
    """Compare the proved integer results with two independent Python verifiers."""
    sys.path.insert(0, str(SOURCE.parent / "rigorous"))
    import verify_wired_cuts as cuts
    import wired_compare as joins

    report = Path(build) / "Report.lean"
    report.write_text("""import VerifiedCell
open Certificate VerifiedCell
def main : IO Unit := do
  for q in [TestCase.milestone, .upper, .lower, .upperWitness, .lowerWitness] do
    let pt := testPoint q
    IO.println s!"{pt.p} {pt.s} {pt.t} {pt.upper} {unitDen} {testMinimum q} {phaseNumerator pt}"
""", encoding="utf-8")
    lines = subprocess.check_output(
        [*lean, "--run", str(report)], cwd=SOURCE, env=env, text=True,
    ).splitlines()
    if len(lines) != 5:
        raise ValueError(f"Expected five certificate rows, got {len(lines)}")
    hist = cuts.boundary_histogram()
    masks = sorted(hist)
    rows = [hist[m] for m in masks]
    cut_events = cuts.failure_events(masks)
    k, m = joins.enumerate_tile("kagome"), joins.enumerate_tile("martini")
    support = sorted(k)
    join_events = joins.wired_events(support)
    reference = json.loads((SOURCE.parent / "rigorous/wired_results.json").read_text())["comparisons"]
    expected_parameters = [
        ("upper", Fraction(".526"), Fraction(".808"), Fraction(".5243")),
        ("upper", Fraction(".525534"), Fraction(".808"), Fraction(".524278")),
        ("lower", Fraction(".523680"), Fraction(".80796"), Fraction(".524330")),
        ("upper", Fraction(".525533999"), Fraction(".808"), Fraction(".524278")),
        ("lower", Fraction(".523680100"), Fraction(".80796"), Fraction(".524330")),
    ]
    for i, line in enumerate(lines):
        np, ns, nt, upper, denom, gap, phase = line.split()
        scale = int(denom)
        p, s, t = [Fraction(int(value), scale) for value in (np, ns, nt)]
        side = {"true": "upper", "false": "lower"}[upper]
        if (side, p, s, t) != expected_parameters[i]:
            raise ValueError(f"Unexpected parameters at row {i + 1}")
        result = Fraction(int(gap), scale**18), Fraction(int(phase), scale**6)
        cut_result = cuts.verify(p, s, t, rows, cut_events, upper=side == "upper")
        row = joins.verify(side, p, s, t, k, m, support, join_events)
        fields = ("minimum_wired_connection_excess", "martini_critical_polynomial")
        if result != cut_result or result != tuple(Fraction(row[key]) for key in fields):
            raise ValueError(f"Exact-arithmetic disagreement at {side} p={p}")
        if i < len(reference) and result != tuple(Fraction(reference[i][key]) for key in fields):
            raise ValueError(f"Archived result differs at {side} p={p}")
        print(f"{side} p={float(p):.9f}  minimum={float(result[0]):.12g}  F={float(result[1]):+.12g}", flush=True)


def mathlib_paths(checkout):
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
    if commit != MATHLIB_REVISION:
        raise ValueError(f"Expected mathlib {MATHLIB_REVISION}, got {commit}")
    paths = subprocess.check_output(
        ["lake", TOOLCHAIN, "env", "printenv", "LEAN_PATH"], cwd=checkout, text=True,
    ).strip().split(os.pathsep)
    return [str((checkout / path).resolve()) for path in paths if path]


def check(mathlib=None):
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
        cross_check(build, env, lean)
        if mathlib is not None:
            env["LEAN_PATH"] = os.pathsep.join([build, *mathlib_paths(mathlib.resolve())])
            for module in EXTENSIONS:
                subprocess.run(
                    [*lean, "-o", str(Path(build) / f"{module}.olean"), f"{module}.lean"],
                    cwd=SOURCE / "mathlib", env=env, check=True,
                )
                print(f"Verified {module} with mathlib v4.32.2", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="Checkout of mathlib v4.32.2 with the product and real Lebesgue measure modules built")
    check(parser.parse_args().mathlib)
