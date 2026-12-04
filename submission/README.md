# PC-842 · Bounds for bond percolation on the infinite kagome lattice

Submitted by José Manuel Nápoles-Duarte, Universidad Autónoma de Chihuahua, México.

For independent bonds with a common open probability on the infinite kagome lattice, the certificate gives **0.523680100 ≤ p_c ≤ 0.525533999**. Here $p_c$ is the infimum of the probabilities for which the origin has a positive probability of belonging to an infinite open cluster. The upper bound meets the PC-842 milestone of 0.5260. The exact threshold remains open. [Problem and acceptance](https://github.com/OpenRSI-Foundation/physics-commons/issues/89#issuecomment-7397277099)

## Proof for review

Tile both kagome and martini with cells having six boundary vertices and 18 independent bonds. Hold the rest of a finite network fixed. It partitions the boundary vertices according to their exterior connections. For a given source and target, their connectivity after inserting the cell can be tested by marking two exterior blocks. The certificate compares the probability of connecting the marked blocks for every exterior partition and every pair of distinct blocks, including paths that re-enter a cell. Summing over exterior configurations permits replacing cells one at a time. Taking an exhaustion by finite boxes gives the comparison for the event that the marked vertex belongs to an infinite cluster. [Cell comparison](../formal/VerifiedCell.lean) · [Finite replacement](../formal/FiniteLayout.lean) · [Exhaustion](../formal/KagomeWindows.lean)

| Kagome bond probability | Martini arm probability | Martini triangle probability | Phase transferred to kagome |
|---:|---:|---:|---|
| 0.523680100 | 0.80796 | 0.524330 | Zero probability of an infinite cluster at the origin |
| 0.525533999 | 0.80800 | 0.524278 | Positive probability of an infinite cluster at the origin |

At each witness, the 856 comparisons cover all 203 exterior partitions. Monotonicity of the homogeneous kagome bond model then gives the stated bounds. The external theorem used is the published phase criterion for independent bonds on martini at the two parameter pairs above. Lean verifies the signs of its polynomial and the transfer to kagome. Five closed numerical evaluations use Lean’s native compiler and are cross-checked by two Python implementations using exact arithmetic. [Final theorem and explicit phase assumptions](../formal/mathlib/KagomeThreshold.lean) · [Martini phase criterion, section 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p52/pdf/) · [Published kagome bounds used for comparison](https://doi.org/10.1088/1751-8121/aa76f0)

## Reproduce the result

Run these commands on a CPU with Git, Python 3.9 or later and Elan installed. The immutable code version is `v0.2.0` (commit `0f2510a4d553eb6ce2c02183414abeb203377d08`).

```sh
git clone --branch v0.2.0 https://github.com/napoles-uach/pc-842-kagome-percolation.git
cd pc-842-kagome-percolation
elan toolchain install leanprover/lean4:v4.32.2
python3 -B -m unittest discover -s rigorous -p 'test*.py' -v
mathlib_dir="$(mktemp -d)/mathlib4"
git clone --quiet --depth 1 --branch v4.32.2 https://github.com/leanprover-community/mathlib4.git "$mathlib_dir"
(cd "$mathlib_dir" && lake exe cache get \
  Mathlib/Probability/ProductMeasure.lean Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean \
  Mathlib/Tactic/FinCases.lean Mathlib/Algebra/BigOperators/Fin.lean Mathlib/Data/Fintype/BigOperators.lean)
python3 -B formal/check.py --mathlib "$mathlib_dir"
```

The full check compiles 30 Lean modules, compares all five parameter triples against both original Python verifiers, and prints the axioms used by the physical-interval theorem. The saved output is from the authors’ checker. [Recorded output](../check_output.txt) · [Work log](../log.md) · [Detailed proof guide in Spanish](../formal/README.md)
