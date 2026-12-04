"""Independent checks of the integer flow reduction and the tile distributions."""

import itertools
import unittest
from fractions import Fraction as F

from substitution import critical_value, dominance, enumerate_tile, masses, refines, reproduce


class SubstitutionTests(unittest.TestCase):
    def test_flow_against_exhaustive_upsets(self):
        # On this diamond, adjacent pairs (1,2) and (3,4) merge independently.
        states = [(0, 1, 2, 3, 4, 5), (0, 0, 2, 3, 4, 5),
                  (0, 1, 2, 2, 4, 5), (0, 0, 2, 2, 4, 5)]
        upsets = [set(u) for n in range(5) for u in itertools.combinations(states, n)
                  if all(t in u for s in u for t in states if refines(s, t))]
        self.assertEqual(len(upsets), 6)
        laws = [{s: labels.count(i) for i, s in enumerate(states)}
                for labels in itertools.combinations_with_replacement(range(4), 3)]
        for a in laws:
            for b in laws:
                gap, witness = dominance((a, 3), (b, 3))
                expected = max(F(sum(a[s]-b[s] for s in u), 3) for u in upsets)
                self.assertEqual(gap, expected)
                self.assertIn(set(witness), upsets)

    def test_deterministic_tiles(self):
        for kind in ("kagome", "martini"):
            histogram = enumerate_tile(kind)
            for p, outcome in [(F(0), tuple(range(6))), (F(1), (0,)*6)]:
                n, d = masses(histogram, p, p)
                self.assertEqual(n[outcome], d)
                self.assertEqual(sum(n.values()), d)

    def test_signed_critical_equation(self):
        # On s=t, x=1/sqrt(2) is the known homogeneous critical value.
        self.assertLess(critical_value(F(7071, 10000), F(7071, 10000)), 0)
        self.assertGreater(critical_value(F(7072, 10000), F(7072, 10000)), 0)

    def test_generator_probabilities(self):
        # The exact three-terminal generator is a triangle with one external arm
        # at each corner. Independently compute P(all connected) - P(all separate).
        for s, t in [(F(0), F(1)), (F(4, 5), F(1, 2)), (F(1), F(2, 5))]:
            all_separate = (1-t)**3
            one_specific_pair = t * (1-t)**2
            all_together = 3*t**2*(1-t) + t**3
            p_none = (all_separate + 3*one_specific_pair*(1-s**2)
                      + all_together*(1-3*s**2+2*s**3))
            self.assertEqual(all_together*s**3 - p_none, critical_value(s, t))

    def test_published_bounds_and_target(self):
        rows = reproduce()["comparisons"]
        self.assertEqual([r["largest_upset_deficit"] for r in rows[:2]], ["0", "0"])
        self.assertTrue(rows[2]["witness_gap_gt_0_000861"])


if __name__ == "__main__":
    unittest.main()
