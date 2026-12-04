#!/usr/bin/env python3
"""Exact critical polynomials for small periodic kagome bond bases.

Run with Python 3.9+ and no third-party dependencies:
    python3 check_torus.py

For each basis, output counts by open bond number k and winding rank, the
coefficients of P(rank 2) - P(rank 0) in ascending powers of p, and an exact
rational bracket for its finite-basis zero. The embedding consists of triangles
on a periodic array of cells (see triangles). Displacements use torus periods.

Method: Scullard and Jacobsen, https://arxiv.org/abs/1209.1451 .
Published comparison polynomials: Scullard, https://arxiv.org/abs/1111.1061 .
"""

import json
from collections import Counter
from math import comb


def triangles(width, height):
    """Each kagome bond belongs to one up or down triangle."""
    def vertex(x, y, kind):
        wx, cx = divmod(x, width)
        wy, cy = divmod(y, height)
        return 3 * (width * cy + cx) + kind, wx, wy

    result = []
    for y in range(height):
        for x in range(width):
            a = vertex(x, y, 0)
            for b, c in [(vertex(x, y, 1), vertex(x, y, 2)),
                         (vertex(x - 1, y, 1), vertex(x, y - 1, 2))]:
                edges = []
                for (u, ux, uy), (v, vx, vy) in [(a, b), (b, c), (c, a)]:
                    edges.append((u, v, vx - ux, vy - uy))
                result.append(edges)
    return result


class WindingForest:
    """Union-find with lifted vertex coordinates in the spanning forest."""

    def __init__(self, vertices):
        self.parent = list(range(vertices))
        self.dx = [0] * vertices
        self.dy = [0] * vertices
        self.rank = 0
        self.direction = (0, 0)

    def copy(self):
        other = object.__new__(WindingForest)
        other.parent = self.parent.copy()
        other.dx = self.dx.copy()
        other.dy = self.dy.copy()
        other.rank = self.rank
        other.direction = self.direction
        return other

    def find(self, u):
        """Return root and displacement of u from its root."""
        x = y = 0
        while u != self.parent[u]:
            x += self.dx[u]
            y += self.dy[u]
            u = self.parent[u]
        return u, x, y

    def join(self, edge):
        u, v, ex, ey = edge
        ru, ux, uy = self.find(u)
        rv, vx, vy = self.find(v)
        dx, dy = ux + ex - vx, uy + ey - vy
        if ru != rv:
            self.parent[rv] = ru
            self.dx[rv], self.dy[rv] = dx, dy
        elif (dx, dy) != (0, 0):
            if self.rank == 0:
                self.rank = 1
                self.direction = (dx, dy)
            elif self.direction[0] * dy != self.direction[1] * dx:
                # Curves with nonzero intersection number on a torus meet.
                # Thus nonparallel cycles belong to one open component.
                self.rank = 2


def sector_counts(width, height):
    cells = triangles(width, height)
    groups = Counter()

    def visit(i, forest, singles, full):
        if i == len(cells):
            groups[forest.rank, singles, full] += 1
            return
        a, b, c = cells[i]
        visit(i + 1, forest, singles, full)
        for edge in (a, b, c):
            branch = forest.copy()
            branch.join(edge)
            visit(i + 1, branch, singles + 1, full)
        # Any two of the three edges connect all three terminals. Replacing
        # a full triangle by this tree preserves lifts because the triangle
        # bounds a disk. The four configurations are counted below.
        branch = forest.copy()
        branch.join(a)
        branch.join(b)
        visit(i + 1, branch, singles, full + 1)

    visit(0, WindingForest(3 * width * height), 0, 0)
    bonds = 3 * len(cells)
    counts = [[0] * (bonds + 1) for _ in range(3)]
    for (rank, singles, full), multiplicity in groups.items():
        for three_edges in range(full + 1):
            # Coefficient of z^k in z^singles (3 z^2 + z^3)^full.
            k = singles + 2 * full + three_edges
            counts[rank][k] += multiplicity * comb(full, three_edges) * 3**(full - three_edges)
    for k in range(bonds + 1):
        assert sum(row[k] for row in counts) == comb(bonds, k)
    return counts


def power_coefficients(difference):
    bonds = len(difference) - 1
    # Expand sum_k difference[k] p^k (1-p)^(bonds-k).
    return [sum(difference[k] * comb(bonds - k, j - k) * (-1)**(j - k)
                for k in range(j + 1)) for j in range(bonds + 1)]


def decimal_bracket(coeffs, places=18):
    denominator = 10**places

    def numerator(t):
        # Horner evaluation of denominator^degree P(t / denominator).
        total = coeffs[-1]
        scale = 1
        for c in reversed(coeffs[:-1]):
            scale *= denominator
            total = total * t + c * scale
        return total

    lo, hi = 0, denominator
    assert numerator(lo) < 0 < numerator(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        value = numerator(mid)
        if value == 0:
            lo = hi = mid
        elif value < 0:
            lo = mid
        else:
            hi = mid
    if lo != hi:
        assert numerator(lo) < 0 < numerator(hi)
    return [f"{v // denominator}.{v % denominator:0{places}d}" for v in (lo, hi)]


def check_basis(width, height):
    rank0, rank1, rank2 = sector_counts(width, height)
    difference = [b - a for a, b in zip(rank0, rank2)]
    bonds = len(difference) - 1
    # Bernstein coefficients difference[k]/binom(bonds,k) are nondecreasing
    # with differing endpoints. The Bernstein derivative is positive in (0,1).
    assert difference[0] == -1 and difference[-1] == 1
    assert all(difference[k] * comb(bonds, k + 1) <= difference[k + 1] * comb(bonds, k)
               for k in range(bonds))
    coeffs = power_coefficients(difference)
    if (width, height) == (1, 1):
        assert coeffs == [-1, 0, 3, 6, -12, 6, -1]
    if (width, height) == (2, 2):
        # Negative of Scullard (2012), Eq. (18), due to sign convention.
        assert coeffs == [-1, 0, 0, 0, 6, 24, 24, 24, -27, -552, -1056, 1224,
                          8548, 4872, -68568, 50664, 226650, -643944, 843684,
                          -684384, 368886, -133152, 31068, -4248, 259]
    return {"cell_periods": [width, height], "bonds": bonds,
            "represented_configurations": 2**bonds, "rank0_by_k": rank0,
            "rank1_by_k": rank1, "rank2_by_k": rank2,
            "coefficients_ascending": coeffs, "finite_zero_interval": decimal_bracket(coeffs)}


if __name__ == "__main__":
    print(json.dumps([check_basis(1, 1), check_basis(2, 2)], indent=2))
