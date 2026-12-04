"""Exact obstruction for a leaf of the 2015 kagome–martini substitution tile.

Number flower tips 0..5 in fixed cyclic directions. On the martini side the
even gadgets are triangles and the odd ones are stars. Translations of the
selected honeycomb faces preserve that convention. Opposite directions i and
i+3 are identified at a shared tip (indices modulo six).

Suppose a flower meets the rest of a block at just tip j, and its five other
tips are exterior terminals. A path among those five can always be taken
inside the flower: every excursion leaves and returns at j. An increasing
event on their restricted partition therefore has the same probability in
the entire block as in the flower. Rotation by two tips preserves the gadget
types, leaving just the two seam representatives j=0 and j=3.

Run this file directly for the two exact checks. Add --json to print the
individual strip certificates, in the format accepted by verify_certificate.
"""

import argparse
from fractions import Fraction
from itertools import combinations
import json

from substitution import critical_bracket, critical_value, enumerate_tile, masses
from verify_certificate import verify


TARGET = Fraction(263, 500)
TIP_SETS = {0: [(2,), (3,), (1, 2, 3)], 3: [(0,), (1,), (0, 1, 5)]}


def event_pairs(seam, tips):
    """An event occurs if any of its listed pairs is connected."""
    return [(i, j) for i, j in combinations(range(6), 2)
            if seam not in (i, j) and (i in tips or j in tips)]


def partition_generators(pairs):
    generators = []
    for i, j in pairs:
        labels = list(range(6))
        labels[j] = i
        generators.append(labels)
    return generators


def make_certificate(seam, kagome_hist, martini_hist):
    pairs = [event_pairs(seam, tips) for tips in TIP_SETS[seam]]
    event_atoms = [[part for part in kagome_hist
                    if any(part[i] == part[j] for i, j in event)] for event in pairs]

    def event_masses(hist, t, s):
        counts, den = masses(hist, t, s)
        return [Fraction(sum(counts[x] for x in atoms), den) for atoms in event_atoms]

    if kagome_hist.keys() != martini_hist.keys():
        raise ArithmeticError("flower partition supports disagree")
    kagome = event_masses(kagome_hist, TARGET, TARGET)
    strips = []

    def cover(low, high, depth):
        row = {"s_low": str(low), "s_high": str(high), "event": None}
        if critical_value(high, 1) < 0:
            strips.append(row)
            return
        # Every critical point in the strip is coordinatewise above this
        # rational corner. Positive excess there suffices for the entire strip.
        lower_t, _ = critical_bracket(high, bits=48)
        martini = event_masses(martini_hist, lower_t, low)
        margins = [m - k for m, k in zip(martini, kagome)]
        best = max(range(len(margins)), key=margins.__getitem__)
        if margins[best] > 0:
            row.update(event=best, t_lower=str(lower_t))
            strips.append(row)
            return
        if depth >= 16:
            raise ArithmeticError(f"unresolved strip [{low}, {high}] for seam {seam}")
        mid = (low + high) / 2
        cover(low, mid, depth + 1)
        cover(mid, high, depth + 1)

    cover(Fraction(0), Fraction(1), 0)
    return {"target_p": str(TARGET), "events": [partition_generators(e) for e in pairs],
            "intervals": strips}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="output both verified certificates")
    args = parser.parse_args()
    kagome, martini = [enumerate_tile(model) for model in ("kagome", "martini")]
    certificates = {}
    for seam in TIP_SETS:
        certificate = make_certificate(seam, kagome, martini)
        # Rebuild probabilities from independent three-terminal gadget laws,
        # and check exact positivity, critical signs and gapless coverage.
        result = verify(certificate)
        certificates[seam] = certificate
        if not args.json:
            print(f"Seam {seam}: {result['intervals']} strips, "
                  f"{result['empty_strips']} without critical points; "
                  f"minimum verified excess {result['smallest_margin_approx']:.10g}.")
    if args.json:
        print(json.dumps(certificates, separators=(",", ":")))


if __name__ == "__main__":
    main()
