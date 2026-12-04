"""Exact independent check of two-terminal reliability comparisons for PC-842.

Run python3 -B rigorous/verify_wired_cuts.py. Each flower is independently
assembled from five possible local triangle/star states per tip (5^6 total).
Failing connections are enumerated by separating cuts. The other checker's
bond enumeration, exterior joins and critical polynomial are not imported.
"""

from fractions import Fraction
from itertools import combinations
from verify_certificate import PAIRS, boundary_histogram, event_probability


ALL = (1 << 6) - 1


def partitions(mask):
    """All partitions of the set of 1-bits into unordered, nonempty blocks."""
    if not mask:
        yield ()
        return
    fixed = mask & -mask
    subset = mask ^ fixed
    movable = subset
    while True:
        block = fixed | movable
        for tail in partitions(mask ^ block):
            yield (block,) + tail
        if movable == 0:
            break
        movable = (movable - 1) & subset


def respects_cut(blocks, side):
    return all((block & side) in (0, block) for block in blocks)


def failure_events(internal):
    # A failed connection is the existence of a cut respected by both the
    # external wiring and the internal bonds, separating the marked blocks.
    # Orient every nontrivial cut so its first side contains terminal 0.
    cut_fail = {}
    for side in range(1, ALL, 2):
        crossing = sum(1 << pair for pair, (a, b) in enumerate(PAIRS)
                       if bool(side & (1 << a)) != bool(side & (1 << b)))
        cut_fail[side] = sum(1 << i for i, connected_pairs in enumerate(internal)
                             if not connected_pairs & crossing)
    wirings = list(partitions(ALL))
    if len(wirings) != 203 or len(set(wirings)) != 203:
        raise ArithmeticError("Incorrect number of exterior partitions")
    events = []
    for wiring in wirings:
        allowed = [side for side in cut_fail if respects_cut(wiring, side)]
        for a, b in combinations(wiring, 2):
            failure = 0
            for side in allowed:
                if bool(side & a) != bool(side & b):
                    failure |= cut_fail[side]
            events.append(failure)
    if len(events) != 856:
        raise ArithmeticError("Incorrect number of marked wirings")
    return events


def generator_excess(s, t):
    # Six independent bonds. Enumerate the central t-triangle and the s-arms
    # to the three outer terminals. Return P(all three connected)-P(no pair).
    bonds = [(0, 3, s), (1, 4, s), (2, 5, s),
             (3, 4, t), (4, 5, t), (5, 3, t)]
    excess = Fraction(0)
    for mask in range(1 << len(bonds)):
        labels = list(range(6))
        weight = Fraction(1)
        for i, (a, b, prob) in enumerate(bonds):
            if mask & (1 << i):
                old, new = labels[b], labels[a]
                labels = [new if x == old else x for x in labels]
                weight *= prob
            else:
                weight *= 1 - prob
        count = len(set(labels[:3]))
        excess += ((count == 1) - (count == 3)) * weight
    return excess


def verify(p, s, t, rows, events, *, upper=True):
    weights = [event_probability(row, t, s, True) - event_probability(row, p, p, False)
               for row in rows]
    if sum(weights) != 0:
        raise ArithmeticError("Probability difference is not normalized")
    # K(success)-M(success) = M(failure)-K(failure). Reverse for a lower bound.
    if not upper:
        weights = [-w for w in weights]
    minimum = min(sum(w for i, w in enumerate(weights) if mask & (1 << i))
                  for mask in events)
    return minimum, generator_excess(s, t)


if __name__ == "__main__":
    histogram = boundary_histogram()
    masks = sorted(histogram)
    rows = [histogram[mask] for mask in masks]
    events = failure_events(masks)
    for side, p, s, t in [("upper", "0.5260", "0.808", "0.5243"),
                          ("upper", "0.525534", "0.808", "0.524278"),
                          ("lower", "0.52368", "0.80796", "0.524330")]:
        upper = side == "upper"
        gap, excess = verify(Fraction(p), Fraction(s), Fraction(t), rows, events, upper=upper)
        if gap <= 0 or (excess if upper else -excess) <= 0:
            raise ArithmeticError(f"Failed comparison for p={p}")
        print(f"{side}: p={p} s={s} t={t}  wirings={len(events)}")
        print(f"minimum gap = {gap} ({float(gap):.12g}); reference excess = {excess}")
    # Negative control: an all-closed kagome model must fail this comparison.
    if verify(Fraction(0), Fraction(".808"), Fraction(".5243"), rows, events)[0] >= 0:
        raise ArithmeticError("Incorrect comparison direction")
