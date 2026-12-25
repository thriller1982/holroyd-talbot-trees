# Holroyd–Talbot bound for finite trees

This Palomar snapshot is licensed in its entirety under the [MIT License](LICENSE), including the documentation, metadata and build configuration.

For every finite nonempty tree and positive r with 2r at most the minimum size of a maximal independent set, a full vertex star attains the largest size of an intersecting family of independent r-sets. The proof includes equality in the rank condition.

The source is the opening theorem on page 1 of Qingyong Liu, [Intersecting families of independent sets in trees, v1.1.1](https://doi.org/10.5281/zenodo.25363673). The paper is cited separately and is outside this snapshot.

## Verification

Run from the repository root with the pinned Lean toolchain.

```sh
lake exe cache get
lake build Solution Challenge
lake env lean -DwarningAsError=true Solution.lean
```

[Challenge.lean](Challenge.lean) gives the comparison target. [Solution.lean](Solution.lean) proves the same statement as HTTrees.Palomar.optimalStar. The [comparator configuration](comparator.json) selects that theorem. See [formalization.yaml](formalization.yaml) for source and proof details.

The proof checks finite arithmetic certificates in Lean. On memory-constrained machines, running lake env python replay-lean-low-memory.py after fetching the cache checks the underlying tree theorem one module at a time. This script omits the separate comparison modules.
