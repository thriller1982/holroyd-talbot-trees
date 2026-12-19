# Holroyd–Talbot maximum-star bound for finite trees

This Lean formalization follows Qingyong Liu's *Intersecting families of independent sets in trees*, v1.1.1, at source commit `f10bd51d6989e0e1b967fb9b44652a244575af74`. The paper is available from the [source repository](https://github.com/thriller1982/holroyd-talbot-trees).

The final theorem is `HTTrees.holroydTalbot_trees`, in `HTTrees/TreeHolroydTalbot.lean`. It bounds the cardinality of every intersecting family of independent `r`-sets by the largest star for every finite tree and all `1 ≤ r` and `2r ≤ μ(T)`. The boundary `2r = μ(T)` is included. This is the size bound, not a classification of equality cases. The same result is exposed as the literal `HTTrees.holroydTalbot_finiteTreeBound`, and `HTTrees.holroydTalbot_optimalStar` gives a full star that attains the largest size.

## Reproduce

Install Lean via elan, then run in this directory:

```sh
lake exe cache get
lake build Solution Challenge
lake env lean -DwarningAsError=true Solution.lean
```

The pinned toolchain is Lean 4.37.0. The pinned mathlib revision is `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The source includes the numerical certificates needed by the proof. Certificate generators are not part of the trusted proof and are not needed to build from the included Lean sources. Expect a clean build to take substantial time because it replays the finite arithmetic certificates in Lean.

If the parallel Lake build uses too much memory, fetch the same mathlib cache and run `lake env python replay-lean-low-memory.py` (Python 3.9 or newer). This replays the same Lean proofs one module at a time, saves completed modules separately in `.replay/`, and prints the final axiom audits. The same command resumes after interruption. On a machine with enough memory, add `--jobs 4` to run up to four Lean processes at once.

The final Lean command in the code block prints the axioms of the exact theorem. The expected list is `propext`, `Classical.choice`, and `Quot.sound`. The final proof does not rely on `sorryAx`, native evaluation axioms, or an external numerical solver.

## Reading the comparison statement

[Challenge.lean](Challenge.lean) imports only Mathlib modules. Its definitions express independence, maximality under inclusion, the rank restriction, pairwise intersection for distinct members and the full star. The single intentional placeholder gives the comparison target. [Solution.lean](Solution.lean) imports the proof and reconstructs the same statement without placeholders. Build these modules separately, as they intentionally use the same names.

The public declaration `HTTrees.Palomar.optimalStar` gives one vertex whose full star is feasible and bounds every eligible family. The equivalence in [GraphFacts.lean](HTTrees/GraphFacts.lean) translates the rank condition into the minimum over maximal independent sets. [TreeHolroydTalbot.lean](HTTrees/TreeHolroydTalbot.lean) assembles the proof, including the arithmetic certificates. The low-memory script targets that theorem directly and does not check the separate comparison files.

The [metadata](formalization.yaml) identifies the archived paper and records AI assistance. The [comparator configuration](comparator.json) selects only the optimal-star theorem. The Lean and Python sources are released under [MIT](LICENSE).
