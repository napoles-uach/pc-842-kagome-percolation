"""Four-terminal necessary test for a block of three flowers in a triangle.

The neighboring flower centers in triangular-lattice coordinates are (0,0),
(1,0), (0,1). Number the six directions around every center starting with
(1,0), (0,1), (-1,1). The first flower's seam tips are 0 and 1. Its four
visible tips are 2 through 5. Within the full block, the only extra route
between its seams passes through both other flowers in series. Each needs
to connect two adjacent tips. By independence and the threefold rotations
the effective extra bond is present independently with probability q^2.

We check *all* increasing events on the four visible tips of that flower.
A successful comparison of this projection is only a necessary condition
for the full twelve-terminal block comparison.
"""

from collections import Counter
from fractions import Fraction

from substitution import (critical_bracket, critical_value, dominance, enumerate_tile,
                          masses, minimal_elements, partition_label, refines)


def visible(part, wired):
    labels = part[2:]
    if wired:
        labels = tuple(part[0] if label == part[1] else label for label in labels)
    return tuple(labels.index(label) for label in labels)


def triangle_marginal(measure):
    weights, denominator = measure
    pair_mass = sum(weight for part, weight in weights.items() if part[0] == part[1])
    route = pair_mass**2
    total = denominator**2
    result = Counter()
    for part, weight in weights.items():
        result[visible(part, False)] += weight * (total - route)
        result[visible(part, True)] += weight * route
    if len(result) != 14 or sum(result.values()) != denominator**3:
        raise ArithmeticError("Unexpected four-tip support or normalization")
    return dict(result), denominator**3


def cover(kagome, martini_hist, depth_limit=14):
    """Cover the critical curve by monotone rational lower corners."""
    pieces = []
    events = []
    k, kd = kagome

    def visit(lo, hi, depth):
        if critical_value(hi, Fraction(1)) < 0:
            pieces.append((lo, hi, "empty", Fraction(0)))
            return
        low_t, _ = critical_bracket(hi)
        if critical_value(hi, low_t) >= 0:
            raise ArithmeticError("Lower corner is not strictly below criticality")
        m, md = triangle_marginal(masses(martini_hist, low_t, lo))

        def gap(event):
            return (Fraction(sum(m[x] for x in event), md)
                    - Fraction(sum(k[x] for x in event), kd))

        for i, event in enumerate(events):
            margin = gap(event)
            if margin > 0:
                pieces.append((lo, hi, i, margin))
                return
        deficit, event = dominance((m, md), kagome)
        if deficit:
            if gap(event) != deficit or any(
                    refines(x, y) and y not in event for x in event for y in k):
                raise ArithmeticError("Invalid increasing event")
            pieces.append((lo, hi, len(events), deficit))
            events.append(event)
        elif depth == depth_limit:
            pieces.append((lo, hi, "undecided", Fraction(0)))
        else:
            mid = (lo + hi) / 2
            visit(lo, mid, depth + 1)
            visit(mid, hi, depth + 1)

    visit(Fraction(0), Fraction(1), 0)
    if (pieces[0][0] != 0 or pieces[-1][1] != 1 or
            any(a[1] != b[0] for a,b in zip(pieces, pieces[1:]))):
        raise ArithmeticError("Incomplete parameter cover")
    return pieces, events


if __name__ == "__main__":
    p = Fraction(263, 500)
    kagome = triangle_marginal(masses(enumerate_tile("kagome"), p, p))
    martini_hist = enumerate_tile("martini")
    pieces, events = cover(kagome, martini_hist)
    for i, event in enumerate(events):
        print("event", i, "minimal partitions on the four visible tips:",
              ", ".join(map(partition_label, minimal_elements(event))))
    for lo, hi, verdict, margin in pieces:
        print(f"[{lo}, {hi}] {verdict} {float(margin):.8g}")
    unresolved = sum(row[2] == "undecided" for row in pieces)
    active = [margin for _, _, verdict, margin in pieces if isinstance(verdict, int)]
    print(f"{len(pieces)} strips, {len(active)} excluded by event, {unresolved} unresolved.")
    if active:
        print(f"Smallest event margin: {float(min(active)):.12g}")
    if unresolved:
        raise SystemExit(1)
