# Exact six-terminal kagome–martini comparison

The integer calculation gives the following inequalities for independent, homogeneous bond percolation on the infinite kagome lattice.

\[
0.5223943548 \le p_c \le 0.5267494743.
\]

Wierman, Yu and Huang established the comparison construction and published the outward-rounded bounds \(0.522394<p_c<0.526750\). The additional digits above reproduce their two reported reference choices. The lattice decomposition and the martini critical surface are inputs from [Wierman, Yu and Huang, §§2–3, Figure 3 (2015)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p52/pdf/).

## Calculation

1. Number the boundary tips cyclically from 0 through 5. Write \(c_i\) for the interior corner between tips \(i\) and \(i+1\), with indices modulo 6. In the kagome region put a triangle on \((i,c_{i-1},c_i)\) at each tip. In the martini region retain the three even triangles and replace every odd triangle by a three-edge star with the same terminals. To see the tiling, take the line graph of the honeycomb lattice. Color its original hexagonal faces by the three colors of the dual triangular lattice and select one color. Every honeycomb vertex lies on exactly one selected face. The six triangles belonging to the six vertices of each selected face form the kagome region just described. At one honeycomb bipartite color class replace triangles by stars. The same selected faces now give martini tiles with the same six tips for gluing.
2. Enumerate all \(2^{18}\) bond configurations in each model. Each induces a partition of the six tips into connected components. Record the numbers in each partition by count of open bonds in the first and second nine-edge groups. The total for counts \((i,j)\) equals \(\binom9i\binom9j\) for every pair. Both models yield the same 129 partitions.
3. Evaluate each partition mass as an exact integer divided by the common denominator. For the martini model the first group has triangle probability \(t\), and the second group has star probability \(s\). Write \(F(s,t)=2s^3t^3-3s^3t^2-3s^2t^3+3s^2t^2+3s^2t-1\). The martini critical surface has \(F=0\), the subcritical region has \(F<0\), and the supercritical region has \(F>0\). Rational bisection supplies a value on the required side. Both signs used for certification are checked by exact substitution.
4. For a proposed stochastic comparison \(A\preceq B\), give each boundary partition \(i\) the weight \(w_i=A(i)-B(i)\), expressed in common integer units. Form a directed graph with a source arc of capacity \(w_i\) to each positive-weight vertex and a sink arc of capacity \(-w_i\) from each negative-weight vertex. For every strict refinement \(i<j\), add an arc from \(i\) to \(j\) whose capacity exceeds \(P=\sum_{w_i>0} w_i\). The empty upset gives a cut of capacity \(P\). Therefore every minimum cut selects an upward-closed set \(U\) on its source side and has capacity \(P-\sum_{i\in U}w_i\). The maximum upset deficit is \(P\) minus the minimum cut capacity, in common integer units. The code checks a feasible integer flow and an upward-closed cut of the same value. A zero deficit proves all increasing-event inequalities at once.
5. By finite stochastic domination there is an order-preserving coupling of the boundary partitions. Independent copies on the edge-disjoint tiles preserve this coupling throughout the infinite graph. A kagome model dominated by a subcritical martini model cannot percolate. A kagome model dominating a supercritical martini model percolates. These implications give the displayed weak inequalities. The printed inequalities of the original paper are strict because both recomputed endpoints lie inside them.

| Comparison | Kagome \(p\) | Martini \(s\) | Martini \(t\) | Result |
|---|---:|---:|---:|---|
| Lower | 0.5223943548 | 0.806921 | 9470302887545433 / 18014398509481984 | \(F<0\), kagome dominated |
| Upper | 0.5267494743 | 0.804942 | 4758948768973889 / 9007199254740992 | \(F>0\), kagome dominates |
| Upper target | 0.5260 | 0.804942 | 19035795075895555 / 36028797018963968 | \(F<0\), martini already exceeds kagome on an increasing event |

For the last row, the event is that boundary tip 0 has an open connection to another boundary tip inside its tile. The martini probability already exceeds the kagome probability by more than 0.000861. Increasing \(t\) to criticality can only increase that event's probability. This rules out the upper comparison at this specific reference point. The separate reference-family certificate examines the remaining critical reference points.

## Run

From the project directory, use Python 3.9 or later.

```sh
python3 -B rigorous/substitution.py
python3 -B -m unittest discover -s rigorous -p test_substitution.py -v
```

The first command prints the exact discrepancies as rational numbers. The tests compare the flow reduction against all upsets on a four-element diamond for 400 pairs of probability laws, check the bond configurations at both deterministic parameter endpoints, derive the critical polynomial from the triangle-and-arms generator, check its orientation, and reproduce the quoted comparisons.
