# Intersecting families of independent sets in trees

**Qingyong Liu** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X) · Preprint v1.0.0 · 16 December 2026

[English PDF, 63 pages](LaTeX/IntersectingIndependentSetsInTrees.pdf) · [LaTeX source](LaTeX/IntersectingIndependentSetsInTrees.tex) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25297269) · [GitHub release](https://github.com/thriller1982/holroyd-talbot-trees/releases/tag/v1.0.0)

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

The second pass resolves the table of contents and cross-references. Open [the archived PDF](LaTeX/IntersectingIndependentSetsInTrees.pdf) or compare it with the copy in `build/`. The release build used MiKTeX pdfTeX 1.40.28. PDF timestamps and TeX installations can change the bytes of a local rebuild.

## Integrity checks

The [release downloads](https://github.com/thriller1982/holroyd-talbot-trees/releases/tag/v1.0.0) include a standalone PDF, TeX file, ZIP and checksum file. Save the four files in one directory and run `sha256sum -c SHA256SUMS.txt` there to check the three downloads. Use a separate directory for extraction. Inside the extracted ZIP the [internal manifest](SHA256SUMS.txt) covers every other file in the archive. Run the same command there to check those files. In PowerShell, `Get-FileHash -Algorithm SHA256` computes a file's digest.

## AI collaboration and review status

AI assistance extended to developing mathematical arguments and drafting the English LaTeX manuscript. The [original prompt](holroyd_talbot_prompt.txt) records the problem, the requested exploration of independent approaches, and the instructions for adversarial checking. It documents what was requested. It provides no independent evidence that the proof is correct.

The release process added the author, ORCID and date to the manuscript and left the proof text unchanged. It checked the PDF build, cross-references and file integrity. The finite arithmetic checks appear as pseudocode in the paper. No standalone verification script accompanied this manuscript. This release has not undergone an independent mathematical audit, and the arithmetic checks were not independently rerun during packaging.

## Citation and licenses

Liu, Qingyong (2026). *Intersecting families of independent sets in trees* (v1.0.0) [Preprint]. Zenodo. [10.5281/zenodo.25297269](https://doi.org/10.5281/zenodo.25297269). See [CITATION.cff](CITATION.cff) for citation metadata.

The paper, its LaTeX source, the prompt and the documentation are available under [CC BY 4.0](LICENSE-DOCS.md). The [MIT license](LICENSE) applies to standalone software.
