"""Exact comparison of two-terminal connections through a six-tip tile.

Run python3 rigorous/wired_compare.py from the kagome-percolation directory.
The outputs check one lower bound and two upper bounds with rational parameters.
"""

from fractions import Fraction
from itertools import combinations
import json
from math import lcm

from substitution import critical_value, enumerate_tile, masses


def outside_partitions(labels=()):
    """List set partitions, with each block labeled by its least tip index."""
    if len(labels) == 6:
        yield labels
        return
    for label in (*sorted(set(labels)), len(labels)):
        yield from outside_partitions(labels + (label,))


def joined_partition(outside, inside):
    """Connected components after both the outside and tile links are added."""
    labels = list(outside)
    for tip, representative in enumerate(inside):
        a, b = labels[tip], labels[representative]
        if a != b:
            labels = [a if label == b else label for label in labels]
    return labels


def wired_events(support):
    """Each row lists the attainable tile states connecting two outside blocks."""
    events = []
    wirings = list(outside_partitions())
    if len(set(wirings)) != 203 or len(wirings) != 203:
        raise AssertionError("incomplete enumeration of six-tip wirings")
    for outside in wirings:
        joins = [joined_partition(outside, inside) for inside in support]
        for a, b in combinations(sorted(set(outside)), 2):
            event = [i for i, joined in enumerate(joins) if joined[a] == joined[b]]
            events.append((outside, a, b, event))
    if len(events) != 856:
        raise AssertionError("incomplete enumeration of marked block pairs")
    return events


def verify(bound_side, p, s, t, kagome_hist, martini_hist, support, events):
    """Compare K - M with reference above criticality, or M - K with it below."""
    direction = {"upper": 1, "lower": -1}[bound_side]
    score = critical_value(s, t)
    if direction * score <= 0:
        raise AssertionError(f"wrong martini critical sign for {bound_side} bound")
    kagome, kd = masses(kagome_hist, p, p)
    martini, md = masses(martini_hist, t, s)
    denominator = lcm(kd, md)
    differences = [direction * (kagome[part] * (denominator // kd)
                                - martini[part] * (denominator // md)) for part in support]
    gap, outside, a, b = min(
        (sum(differences[i] for i in event), outside, a, b)
        for outside, a, b, event in events
    )
    if gap <= 0:
        raise AssertionError(f"comparison failed at {outside}, tips {a} and {b}")
    return {
        "bound_side": bound_side, "p": str(p), "s": str(s), "t": str(t),
        "martini_critical_polynomial": str(score),
        "minimum_wired_connection_excess": str(Fraction(gap, denominator)),
        "minimizing_outside_partition": outside, "marked_tips": (a, b),
    }


def main():
    kagome = enumerate_tile("kagome")
    martini = enumerate_tile("martini")
    support = sorted(kagome)
    if set(kagome) != set(martini) or len(support) != 129:
        raise AssertionError("unexpected tile support")
    events = wired_events(support)
    parameters = [("upper", "0.526", "0.808", "0.5243"),
                  ("upper", "0.525534", "0.808", "0.524278"),
                  ("lower", "0.52368", "0.80796", "0.524330")]
    results = [verify(side, *map(Fraction, values), kagome, martini, support, events)
               for side, *values in parameters]
    print(json.dumps({"supported_partitions": len(support), "tests_per_triple": len(events),
                      "comparisons": results}, indent=2))


if __name__ == "__main__":
    main()
