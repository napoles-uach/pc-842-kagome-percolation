"""Exact six-terminal substitution comparison of Wierman, Yu and Huang (2015).

Run python3 substitution.py to verify the published rational bounds and test
the upper comparison at p=0.5260. Everything affecting the result is integer
or rational arithmetic. No third-party packages are needed.
"""

import json
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import comb, lcm


def tile_edges(kind):
    """Six boundary tips 0..5 in cyclic order. Interior ring nodes are 6..11."""
    if kind not in ("kagome", "martini"):
        raise ValueError("unknown tile")
    first, second = [], []
    for i in range(6):
        tip, left, right = i, 6 + (i - 1) % 6, 6 + i
        if i % 2 == 0:
            first.extend([(tip, left), (left, right), (right, tip)])
        elif kind == "kagome":
            second.extend([(tip, left), (left, right), (right, tip)])
        else:
            center = 12 + i // 2
            second.extend([(center, tip), (center, left), (center, right)])
    return first, second


def enumerate_tile(kind):
    """Count exact configurations of each partition by retained bonds in each group."""
    first, second = tile_edges(kind)
    edges = first + second
    size = max(max(pair) for pair in edges) + 1
    result = defaultdict(Counter)

    def visit(index, labels, opened_first, opened_second):
        if index == len(edges):
            result[labels[:6]][opened_first, opened_second] += 1
            return
        visit(index + 1, labels, opened_first, opened_second)
        a, b = edges[index]
        low, high = sorted((labels[a], labels[b]))
        merged = labels
        if low != high:
            merged = tuple(low if label == high else label for label in labels)
        visit(index + 1, merged, opened_first + (index < len(first)),
              opened_second + (index >= len(first)))

    visit(0, tuple(range(size)), 0, 0)
    totals = sum(result.values(), Counter())
    expected = Counter({(i, j): comb(9, i) * comb(9, j)
                        for i in range(10) for j in range(10)})
    if totals != expected or len(result) != 129:
        raise AssertionError("tile enumeration failed the support or count check")
    return dict(result)


def masses(histogram, first, second):
    """Return unnormalized integer weights and their common denominator."""
    def factors(p):
        if not isinstance(p, Fraction) or not 0 <= p <= 1:
            raise ValueError("pass probabilities as exact Fraction values in [0,1]")
        a, b = p.as_integer_ratio()
        return [a**i * (b-a)**(9-i) for i in range(10)]

    weights = {(i, j): a*b for i, a in enumerate(factors(first))
               for j, b in enumerate(factors(second))}
    numerators = {
        part: sum(n * weights[key] for key, n in counts.items())
        for part, counts in histogram.items()
    }
    denominator = (first.denominator * second.denominator)**9
    if sum(numerators.values()) != denominator:
        raise AssertionError("boundary masses did not normalize")
    return numerators, denominator


def refines(a, b):
    """True when every connected pair in a is also connected in b."""
    return all(b[i] == b[representative] for i, representative in enumerate(a))


def critical_value(s, t):
    """Positive above, negative below the exact martini critical curve."""
    return 2*s**3*t**3 - 3*s**3*t**2 - 3*s**2*t**3 + 3*s**2*t**2 + 3*s**2*t - 1


def critical_bracket(s, bits=55):
    """Two dyadic t's bracketing the critical point at a given s."""
    lower, upper = Fraction(0), Fraction(1)
    if not critical_value(s, lower) < 0 <= critical_value(s, upper):
        raise ValueError("s has no critical solution in the requested interval")
    for _ in range(bits):
        middle = (lower + upper)/2
        if critical_value(s, middle) > 0:
            upper = middle
        else:
            lower = middle
    return lower, upper


class FlowNetwork:
    """Integer Dinic max flow. Each edge stores capacity and reverse-edge index."""

    def __init__(self, size):
        self.edges = [[] for _ in range(size)]
        self.original = []

    def arc(self, u, v, capacity):
        self.original.append((u, len(self.edges[u]), capacity))
        forward = [v, capacity, len(self.edges[v])]
        reverse = [u, 0, len(self.edges[u])]
        self.edges[u].append(forward)
        self.edges[v].append(reverse)

    def levels(self, source):
        level = [-1] * len(self.edges)
        level[source] = 0
        waiting = deque([source])
        while waiting:
            u = waiting.popleft()
            for v, capacity, _ in self.edges[u]:
                if capacity and level[v] == -1:
                    level[v] = level[u] + 1
                    waiting.append(v)
        return level

    def max_flow(self, source, sink, limit):
        flow = 0
        while flow < limit:
            level = self.levels(source)
            if level[sink] == -1:
                break
            position = [0] * len(self.edges)

            def send(u, available):
                if u == sink:
                    return available
                while position[u] < len(self.edges[u]):
                    edge = self.edges[u][position[u]]
                    v, capacity, reverse_id = edge
                    if capacity and level[v] == level[u] + 1:
                        pushed = send(v, min(available, capacity))
                        if pushed:
                            edge[1] -= pushed
                            self.edges[v][reverse_id][1] += pushed
                            return pushed
                    position[u] += 1
                return 0

            while flow < limit:
                pushed = send(source, limit - flow)
                if not pushed:
                    break
                flow += pushed
        return flow

    def check_flow(self, source, sink, total):
        balance = [0] * len(self.edges)
        for u, index, initial in self.original:
            v, residual, reverse_index = self.edges[u][index]
            carried = self.edges[v][reverse_index][1]
            if not 0 <= carried <= initial or initial != residual + carried:
                raise AssertionError("edge flow violates capacity")
            balance[u] -= carried
            balance[v] += carried
        balance[source] += total
        balance[sink] -= total
        if any(balance):
            raise AssertionError("network flow violates conservation")


def dominance(small, large):
    """Maximum over upsets U of P_small(U)-P_large(U), and a maximizing U."""
    a, da = small
    b, db = large
    den = lcm(da, db)
    parts = sorted(a.keys() | b.keys())
    weights = [a.get(part, 0)*(den//da) - b.get(part, 0)*(den//db) for part in parts]
    if sum(weights) != 0:
        raise ValueError("the measures have unequal total mass")
    profit = sum(max(0, w) for w in weights)
    source, sink = len(parts), len(parts) + 1
    network = FlowNetwork(len(parts) + 2)
    for index, weight in enumerate(weights):
        if weight > 0:
            network.arc(source, index, weight)
        elif weight < 0:
            network.arc(index, sink, -weight)
    for i, part in enumerate(parts):
        for j, coarser in enumerate(parts):
            if i != j and refines(part, coarser):
                network.arc(i, j, profit + 1)
    flow = network.max_flow(source, sink, profit)
    network.check_flow(source, sink, flow)
    reachable = network.levels(source)
    upset = tuple(part for i, part in enumerate(parts) if reachable[i] >= 0)
    closed = all(coarser in upset for part in upset for coarser in parts
                 if refines(part, coarser))
    if not closed or profit - flow != sum(w for i, w in enumerate(weights) if reachable[i] >= 0):
        raise AssertionError("failed to verify the cut's exact weight and closure")
    return Fraction(profit-flow, den), upset


def minimal_elements(upset):
    return [part for part in upset
            if all(other == part or not refines(other, part) for other in upset)]


def partition_label(part):
    """Human-readable blocks, using boundary tips numbered 1..6."""
    return "|".join("".join(str(i+1) for i, r in enumerate(part) if r == rep)
                    for rep in sorted(set(part)))


def reproduce():
    kg, mt = enumerate_tile("kagome"), enumerate_tile("martini")
    if kg.keys() != mt.keys():
        raise AssertionError("tile supports differ")
    checks = [
        ("lower", "0.5223943548", "0.806921"),
        ("upper", "0.5267494743", "0.804942"),
        ("upper target", "0.5260", "0.804942"),
    ]
    rows = []
    for name, p_str, s_str in checks:
        p, s = Fraction(p_str), Fraction(s_str)
        t_low, t_high = critical_bracket(s)
        # For a failure witness at criticality, use the lower bound on t.
        t = t_high if name == "upper" else t_low
        value = critical_value(s, t)
        small, large = masses(kg, p, p), masses(mt, t, s)
        if name != "lower":
            small, large = large, small
        deficit, witness = dominance(small, large)
        row = dict(test=name, p=p_str, s=s_str, t=str(t),
                   martini_critical_polynomial_sign=1 if value > 0 else -1,
                   largest_upset_deficit=str(deficit))
        if name == "upper target":
            if not (value < 0 and deficit > 0):
                raise AssertionError("target failed to give the claimed obstruction")
            # A shorter witness than the maximizing upset returned by max flow.
            # Boundary terminal 1 connects to another iff a later label is zero.
            event = [part for part in kg if 0 in part[1:]]
            event_gap = (Fraction(sum(small[0][part] for part in event), small[1])
                         - Fraction(sum(large[0][part] for part in event), large[1]))
            if not 0 < event_gap <= deficit:
                raise AssertionError("short witness does not violate dominance")
            row.update(witness_event="terminal 1 connects to another terminal",
                       witness_gap=str(event_gap),
                       witness_gap_gt_0_000861=event_gap > Fraction(861, 10**6))
        elif deficit != 0 or (value > 0) != (name == "upper") or value == 0:
            raise AssertionError("published endpoint did not pass")
        rows.append(row)
    return dict(configurations_per_tile=2**18, supported_boundary_partitions=len(kg),
                comparisons=rows)


if __name__ == "__main__":
    print(json.dumps(reproduce(), indent=2))
