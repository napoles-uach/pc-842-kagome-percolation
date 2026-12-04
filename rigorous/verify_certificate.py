"""Independent exact verifier for one_tile_certificate.json, using Python 3.9+.

Each six-tip tile is a ring of six independent three-terminal gadgets. Their
five terminal states suffice to glue the tile. No full-tile bond enumeration
or flow calculation is needed. Run: python3 rigorous/verify_certificate.py
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import sys


PAIRS = tuple(combinations(range(6), 2))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def boundary_histogram():
    """Count assignments of six local partitions, preserving each gadget type."""
    result = defaultdict(Counter)

    def visit(i, blocks, pair_counts, full_counts):
        if i == 6:
            connected = sum(1 << j for j, (a, b) in enumerate(PAIRS)
                            if any(block & (1 << a) and block & (1 << b) for block in blocks))
            counts = pair_counts[0], full_counts[0], pair_counts[1], full_counts[1]
            result[connected][counts] += 1
            return
        # Terminals 0..5 in cyclic order. Interface 6+i is shared by gadgets
        # i and i+1. A local nontrivial block has two or three terminals.
        tip, clockwise, previous = 1 << i, 1 << (6 + i), 1 << (6 + (i - 1) % 6)
        visit(i + 1, blocks, pair_counts, full_counts)
        local_pairs = (tip | clockwise, tip | previous, clockwise | previous)
        for local in (*local_pairs, tip | clockwise | previous):
            merged = local
            separate = []
            for block in blocks:
                if block & local:
                    merged |= block
                else:
                    separate.append(block)
            counts = pair_counts if local in local_pairs else full_counts
            counts[i % 2] += 1
            visit(i + 1, separate + [merged], pair_counts, full_counts)
            counts[i % 2] -= 1

    visit(0, [], [0, 0], [0, 0])
    require(sum(sum(row.values()) for row in result.values()) == 5**6,
            "lost a local partition assignment")
    require(len(result) == 129, "unexpected six-terminal support")
    return result


def local_weights(p, star):
    """Weights for none, one specified pair, all; common denominator q^3."""
    x, q = p.numerator, p.denominator
    y = q - x
    if star:
        return y**3 + 3*x*y**2, x*x*y, x**3
    return y**3, x*y*y, 3*x*x*y + x**3


def assignment_weights(p, star):
    none, pair, full = local_weights(p, star)
    require(none + 3*pair + full == p.denominator**3, "local masses do not sum to one")
    return {(a, b): none**(3 - a - b) * pair**a * full**b
            for a in range(4) for b in range(4 - a)}


def event_probability(row, triangle_p, other_p, stars):
    even = assignment_weights(triangle_p, False)
    odd = assignment_weights(other_p, stars)
    total = sum(n * even[a, b] * odd[c, d] for (a, b, c, d), n in row.items())
    return Fraction(total, (triangle_p.denominator * other_p.denominator)**9)


def critical_difference(s, t):
    """P(all connected) - P(no pair), one martini generator with three s arms.

    Condition on the central t-triangle. If all its corners communicate, any
    two active arms suffice for a pair and three suffice for all. If exactly
    one specified corner pair communicates, both corresponding arms must work.
    This difference is coordinatewise increasing by coupling the open bonds.
    """
    triangle_full = t**3 + 3*t*t*(1-t)
    triangle_pair = t*(1-t)**2
    return triangle_full * (3*s*s - s**3) + 3*triangle_pair*s*s - 1


def event_row(event, histogram):
    """Encode each required tip connection as a bit, then take upward closure."""
    require(isinstance(event, list) and event, "missing event generators")
    masks = []
    for labels in event:
        require(isinstance(labels, list) and len(labels) == 6 and all(
            type(x) is int and x == labels.index(x) for x in labels),
            "invalid canonical six-terminal partition")
        mask = sum(1 << j for j, (a, b) in enumerate(PAIRS) if labels[a] == labels[b])
        require(mask in histogram, "unattainable minimal event partition")
        require(all(mask & m not in (mask, m) for m in masks), "nonminimal event generator")
        masks.append(mask)
    row = Counter()
    for part, counts in histogram.items():
        if any(part & mask == mask for mask in masks):
            row.update(counts)
    return row


def verify(certificate):
    p = Fraction(certificate["target_p"])
    require(p == Fraction(263, 500), "unexpected kagome parameter")
    histogram = boundary_histogram()
    rows = [event_row(event, histogram) for event in certificate["events"]]
    kagome = [event_probability(row, p, p, False) for row in rows]
    end = Fraction(0)
    gaps = []
    intervals = certificate["intervals"]
    for item in intervals:
        low, high = Fraction(item["s_low"]), Fraction(item["s_high"])
        require(low == end and low < high <= 1, "invalid interval ordering, endpoint or cover")
        end = high
        index = item["event"]
        if index is None:
            # (high,1) is the greatest point of this strip.
            require(critical_difference(high, 1) < 0, "strip may contain critical points")
            continue
        require(type(index) is int and 0 <= index < len(rows), "unknown event")
        lower_t = Fraction(item["t_lower"])
        require(0 <= lower_t <= 1 and critical_difference(high, lower_t) < 0,
                "corner does not lie strictly below the critical curve")
        # For any critical point in this strip, s >= low and t > lower_t.
        # Coupling the bonds makes every event in rows increasing in s and t.
        gap = event_probability(rows[index], lower_t, low, True) - kagome[index]
        require(gap > 0, f"nonpositive witness margin on [{low}, {high}]")
        gaps.append(gap)
    require(end == 1 and gaps, "incomplete parameter coverage")
    return {"intervals": len(intervals), "empty_strips": len(intervals) - len(gaps),
            "positive_witnesses": len(gaps), "events": len(rows),
            "smallest_exact_margin": str(min(gaps)), "smallest_margin_approx": float(min(gaps))}


if __name__ == "__main__":
    default_path = Path(__file__).with_name("one_tile_certificate.json")
    certificate_path = Path(sys.argv[1]) if len(sys.argv) == 2 else default_path
    print(json.dumps(verify(json.loads(certificate_path.read_text())), indent=2))
