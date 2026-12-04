"""Test the full one-tile martini reference family at p = 263/500.

Run with Python 3 and no external packages. All inequalities deciding the
result are exact. A witness is an increasing set of six-terminal partitions.
"""

import json
import sys
from fractions import Fraction

from substitution import critical_bracket, critical_value, enumerate_tile, masses, minimal_elements


def cover_reference_curve(p, depth_limit=18):
    kagome = masses(enumerate_tile("kagome"), p, p)
    martini_hist = enumerate_tile("martini")
    k_counts, k_den = kagome
    # The three increasing events ask whether any indicated tip connects to
    # another tip in the same tile. Indices here are zero-based.
    witnesses = [
        {part for part in k_counts if any(part.count(part[i]) > 1 for i in tips)}
        for tips in [(0,), (1,), (0, 1, 5)]
    ]
    pieces = []

    def check_interval(low, high, depth):
        if critical_value(high, Fraction(1)) < 0:
            pieces.append((low, high, None))
            return
        # t_critical decreases with s. (low, t_lower(high)) is below every
        # reference point in this interval, separately in both coordinates.
        t_lower, _ = critical_bracket(high)
        if critical_value(high, t_lower) > 0:
            raise ArithmeticError("Lower critical-curve bracket has the wrong sign")
        corner = masses(martini_hist, t_lower, low)
        m_counts, m_den = corner

        def margin(upset):
            return (sum(m_counts.get(x, 0) for x in upset) * k_den
                    - sum(k_counts[x] for x in upset) * m_den)

        for i, upset in enumerate(witnesses):
            if margin(upset) > 0:
                pieces.append((low, high, i))
                return
        if depth >= depth_limit:
            pieces.append((low, high, "undecided"))
            return
        mid = (low + high) / 2
        check_interval(low, mid, depth + 1)
        check_interval(mid, high, depth + 1)

    check_interval(Fraction(0), Fraction(1), 0)
    # Check that the intervals tile [0,1] without gaps.
    if (pieces[0][0] != 0 or pieces[-1][1] != 1
            or any(a[1] != b[0] for a, b in zip(pieces, pieces[1:]))):
        raise ArithmeticError("Incomplete parameter interval cover")
    return pieces, witnesses


if __name__ == "__main__":
    p = Fraction(263, 500)
    pieces, witnesses = cover_reference_curve(p)
    if sys.argv[1:] == ["--json"]:
        intervals = []
        for low, high, index in pieces:
            if index == "undecided":
                raise ArithmeticError("No complete certificate is available")
            row = {"s_low": str(low), "s_high": str(high), "event": index}
            if index is not None:
                row["t_lower"] = str(critical_bracket(high)[0])
            intervals.append(row)
        events = [sorted(minimal_elements(event)) for event in witnesses]
        print(json.dumps({"target_p": str(p), "events": events, "intervals": intervals},
                         separators=(",", ":")))
        raise SystemExit()
    if sys.argv[1:]:
        raise SystemExit("Usage: python3 reference_family.py [--json]")
    for low, high, index in pieces:
        outcome = "no critical point" if index is None else f"event {index}"
        if index == "undecided":
            outcome = "undecided"
        print(f"[{low}, {high}]  {outcome}")
    undecided = sum(i == "undecided" for _, _, i in pieces)
    print(f"{len(pieces)} intervals; {len(witnesses)} increasing events;"
          f" {undecided} unresolved intervals.")
    if undecided:
        raise SystemExit(1)
