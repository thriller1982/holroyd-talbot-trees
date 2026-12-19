# Intersecting families of independent sets in trees

**Qingyong Liu** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X) · Preprint and verification package v1.2.0 · 19 December 2026

[English PDF, 63 pages](LaTeX/IntersectingIndependentSetsInTrees.pdf) · [LaTeX source](LaTeX/IntersectingIndependentSetsInTrees.tex) · [Version DOI](https://doi.org/10.5281/zenodo.25402713) · [GitHub release](https://github.com/thriller1982/holroyd-talbot-trees/releases/tag/v1.2.0)

**New in v1.2.0.** This edition adds a [Lean 4.37.0 formalization](Lean/README.md) of the theorem on page 1. For a finite tree and a positive integer r with 2r ≤ μ(T), some full star has maximum size among all intersecting families of independent r-sets. Here μ(T) is the smallest size of a maximal independent set. The bound includes equality in the rank restriction. It does not classify the maximizing families.

**Earlier editions.** The five Chinese reports in [v1.1.0](https://doi.org/10.5281/zenodo.25299202) came from an AI-assisted internal review. They do not constitute independent human peer review. [Version 1.1.1](https://doi.org/10.5281/zenodo.25363673) replaced them with [English verification notes](verification/VERIFICATION-NOTES.md) and retained the original checkers, certificates and eight reference logs.

The paper has not changed. Its PDF and TeX are byte-for-byte identical to [v1.0.0, first published on 16 December 2026](https://doi.org/10.5281/zenodo.25297269). The [series DOI](https://doi.org/10.5281/zenodo.25297268) links all versions.

## Check the Lean theorem

From the repository root, with elan installed, run

```sh
cd Lean
lake exe cache get
lake build Solution Challenge
lake env lean -DwarningAsError=true Solution.lean
```

[The proof](Lean/HTTrees/TreeHolroydTalbot.lean) checks its finite certificates in Lean. The [comparison statement](Lean/Challenge.lean) quantifies over all maximal independent sets. [The solution](Lean/Solution.lean) proves `HTTrees.Palomar.optimalStar` using the equivalent minimum-size condition. See the [Lean guide](Lean/README.md) for lower-memory replay and [formalization metadata](Lean/formalization.yaml) for provenance.

## Run the separate Python verification

From the repository root or the extracted [release ZIP](https://github.com/thriller1982/holroyd-talbot-trees/releases/download/v1.2.0/holroyd-talbot-trees-v1.2.0.zip), use Python 3.10 or later with assertions enabled.

~~~sh
python -B verification/verify_all.py
~~~

All **9/9 scripts passed** using only the Python standard library. The checks cover the finite claims of all **11 pseudocode blocks**, including more than 12 million exact integer or rational comparisons and the replay of **3,111 integer witnesses**. For the separation step, the checker proves infeasibility from the multipliers directly, without retracing the simplex pivots.

| Material | Where to start |
| --- | --- |
| Manuscript | [PDF](LaTeX/IntersectingIndependentSetsInTrees.pdf) · [TeX](LaTeX/IntersectingIndependentSetsInTrees.tex) · [Original prompt](holroyd_talbot_prompt.txt) |
| Reproduction | [Verification guide and line-by-line index](verification/README.md) · [Runner](verification/verify_all.py) · [Integer witnesses](verification/changes_witnesses.jsonl) |
| Verification notes | [Scope, checks and clarifications D1 and D2](verification/VERIFICATION-NOTES.md) · [Eight reference logs](verification/audit/) |
| Integrity and attribution | [File checksums](SHA256SUMS.txt) · [Citation metadata](CITATION.cff) · [Documentation license](docs/paper-rights.md) · [Software license](LICENSE) |

## Abstract

How large can a family of pairwise intersecting independent sets of the same size in a tree be? A star gives one construction. Fix a vertex and take every independent set of the prescribed size that contains it.

For a finite nonempty tree $T$, let $\mu(T)$ be the minimum size of an inclusion-maximal independent set. Write $\mathcal I_r(T)$ for the family of independent $r$-sets of $T$. This preprint proposes a proof of the Holroyd–Talbot bound for trees throughout the range $1 \le r \le \lfloor\mu(T)/2\rfloor$. For any intersecting family $\mathcal F \subseteq \mathcal I_r(T)$, the claimed bound is

$$
|\mathcal F| \le \max_{v \in V(T)} \left|\{A \in \mathcal I_r(T) \mid v \in A\}\right|.
$$

The statement includes $\mu(T)=2r$ and imposes no further condition on the order or maximum degree of the tree. It concerns the size of an extremal family. The classification of all equality cases is outside its scope.

This is an independent manuscript with its own repository and DOI series. The [earlier linear-order preprint](https://doi.org/10.5281/zenodo.25241678) treats additional hypotheses on the order of the tree.

## Guide to the argument

The page numbers below refer to the archived PDF. The table of contents is on page 3.

| Section | Starts on | Role in the argument |
| --- | ---: | --- |
| Theorem and outline | 1 | Settle $r\le 3$ directly and outline the rank comparisons. |
| 1. Contractions and shifted families | 4 | Encode intersection conditions using exterior products and contraction maps. |
| 2. Coefficient estimates for forests | 7 | Estimate coefficients of forest independence polynomials and conditional prefix probabilities. |
| 3. Cross-intersection and counting prefixes | 13 | Convert shifted cross-intersection conditions into counting bounds. |
| 4. Stars and support vertices | 21 | Bound a largest star from below and study the neighbours of leaves. |
| 5. A transition between contractions | 37 | Change one coordinate at a time and derive the comparison (T13). |
| 6. Consequences for the possible ranks | 43 | Treat ranks 4 through 21 and reduce $r\ge 22$ to the range (R1). |
| 7. Initial values for the two contractions | 48 | Choose the initial pair of leaves and initialize the second contraction. |
| 8. Two successive changes of covector | 52 | Derive the upper bound on the second rank and give rational checks in §8.3. |
| 9. The generic lower bound | 57 | Obtain the opposing spectral lower bound (G1). |
| 10. Conclusion | 63 | Apply the two bounds to the same generic covector. |

## Building the paper

Use a TeX distribution with pdfLaTeX, the standard article class, `amsmath`, `amssymb` and `geometry`. From a fresh checkout or the extracted archive, run the following commands at the top level.

~~~sh
mkdir build
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=build LaTeX/IntersectingIndependentSetsInTrees.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=build LaTeX/IntersectingIndependentSetsInTrees.tex
~~~

The second pass resolves the table of contents and cross-references. Open [the archived PDF](LaTeX/IntersectingIndependentSetsInTrees.pdf) or compare it with the copy in `build/`. The original v1.0.0 build used MiKTeX pdfTeX 1.40.28. Version v1.2.0 reuses that PDF without rebuilding it. PDF timestamps and TeX installations can change the bytes of a local rebuild.

## Integrity checks

The [release downloads](https://github.com/thriller1982/holroyd-talbot-trees/releases/tag/v1.2.0) include a standalone PDF, TeX file, ZIP, verification report and checksum file. Save the five files in one directory and run `sha256sum -c SHA256SUMS.txt` there to check the four downloads. Use a separate directory for extraction. Inside the extracted ZIP the [internal manifest](SHA256SUMS.txt) covers every other file in the archive. Run the same command there to check those files. In PowerShell, `Get-FileHash -Algorithm SHA256` computes a file's digest.

## AI use and review status

AI tools assisted in developing the argument, drafting the manuscript and preparing the verification scripts. The [original prompt](holroyd_talbot_prompt.txt) documents the research instructions. AI also assisted with the internal review and the preparation of these notes. The term “independent” in the earlier reports referred to a separate examination of the manuscript and a recomputation of finite claims. The reports provide no external referee endorsement.

A successful run confirms that the programmed tests pass. Readers still need to check the mathematical reductions and whether the programs implement the intended statements. The Lean development checks the theorem separately. AI tools also assisted with the formalization and release preparation. Independent human review of the proposed proof and code is welcome.

## Citation and licenses

Liu, Qingyong (2026). *Intersecting families of independent sets in trees* (v1.2.0) [Preprint]. Zenodo. [10.5281/zenodo.25402713](https://doi.org/10.5281/zenodo.25402713). See [CITATION.cff](CITATION.cff) for citation metadata.

The paper, its LaTeX source, the prompt, the verification materials and the documentation are available under [CC BY 4.0](docs/paper-rights.md). The [MIT license](LICENSE) covers the Lean and Python code.
