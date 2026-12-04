# PC-842 verification record

| Version | Work completed | Evidence |
|---|---|---|
| `v0.1.0` | Enumerated the cell laws, computed the two-terminal comparison for exterior wirings, and archived the original rational results. Added a second verifier based on cuts. | [Exact fractions](rigorous/wired_results.json) · [Connectivity verifier](rigorous/wired_compare.py) · [Cut verifier](rigorous/verify_wired_cuts.py) |
| `ee53008` | Formalized finite replacement and deterministic exhaustion in Lean. | [Commit](https://github.com/napoles-uach/pc-842-kagome-percolation/commit/ee53008) |
| `v0.2.0` | Identified the physical bond products on both lattices, certified two interior witness points, transferred the phase to kagome, and bounded the real infimum. A clean CPU build compiled 30 Lean modules. The two Python verifiers agreed with all five computed rows in exact arithmetic, and the five original unit tests passed. | [Full build output](check_output.txt) · [Theorem](formal/mathlib/KagomeThreshold.lean) · [Original unit tests](rigorous/test_substitution.py) |

The submitted claim is the two-sided interval and the intermediate milestone in PC-842. The external mathematical input is the published martini phase criterion in the two witness cases. The work used OpenAI Codex with AI-assisted proof development, Lean 4.32.2, mathlib v4.32.2 and Python. [Reproduction instructions](submission/README.md)
