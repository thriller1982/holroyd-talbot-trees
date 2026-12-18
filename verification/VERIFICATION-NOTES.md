# Verification notes

These notes accompany [the unchanged manuscript](../LaTeX/IntersectingIndependentSetsInTrees.pdf). The [reproduction guide](README.md) maps all 11 pseudocode blocks to the nine Python programs and explains the certificate inequality.

## Provenance and scope

AI tools assisted in developing the mathematical argument, writing the manuscript, preparing the scripts and reviewing the proof internally. The five Chinese reports archived in [v1.1.0](https://doi.org/10.5281/zenodo.25299202) record that internal process. They do not constitute independent human peer review. This edition retains the computational evidence and summarizes two suggestions for readers. Neither suggestion changes the published text.

A passing run establishes that the implemented finite comparisons and certificate inequalities hold for the inputs the programs construct. The programs do not parse the TeX, derive the reduction from the theorem or check every inference in the proof. A useful independent check is to compare each definition, bound, rounding direction and parameter range in the programs with the corresponding lines of the manuscript.

## Reading the results

- The [eight reference logs](audit/) record the individual outputs except for [spectrum_factors.py](spectrum_factors.py). For that script, look for 98 cases with the maximum at 2, 10,550,810 comparisons for $61\le s<400$ with no ties, and 294,500 grid comparisons with a gap of at least $58836947\cdot10^{-10}$. The grid minimum occurs at indices $(6848,4)$.
- [verify_changes.py](verify_changes.py) reconstructs the subdivision. Of 6,371 nodes, 3,111 leaves use integer separation certificates and 81 are excluded by the order of the cuts. The remaining 3,179 are branching nodes. Starting from 13 roots, each split adds two nodes, giving $13+2\cdot3179=6371$. The certificate test uses exact arithmetic regardless of how the multipliers were found.
- The opening comment of [stars_MS.py](stars_MS.py) mentions a historical file named `stars_review.md`. It is not a runtime input. For example, the expression $e/\rho+k_v\lambda(0.049-e)_+$ for $e\ge0$ is affine up to $0.049$ and increasing thereafter since $\rho>0$. Thus the minimum is attained at zero or at $0.049$. For the other endpoint reductions, compare the inline comments and tests with [lines 2766–3430](../LaTeX/IntersectingIndependentSetsInTrees.tex#L2766-L3430).

## D1. Terminal counts beyond the stated domain

See [lines 1679–1682](../LaTeX/IntersectingIndependentSetsInTrees.tex#L1679-L1682), [1725–1729](../LaTeX/IntersectingIndependentSetsInTrees.tex#L1725-L1729) and [1765–1767](../LaTeX/IntersectingIndependentSetsInTrees.tex#L1765-L1767). The manuscript defines $b_I(L)$ for $0\le I\le p$ by counting the members $C$ of $L$ with $\ell(C)\ge I$. Since $\ell(C)\le p$, the set is empty for $I>p$. The same definition therefore gives $b_I(L)=0$ there. Stating this extension explicitly would clarify the later convention for binomial coefficients. The applications in Section 6 stay within the original domain.

## D2. Coupling after the smaller failure quota is reached

See [lines 3584–3589](../LaTeX/IntersectingIndependentSetsInTrees.tex#L3584-L3589), [3602–3610](../LaTeX/IntersectingIndependentSetsInTrees.tex#L3602-L3610) and [4214–4220](../LaTeX/IntersectingIndependentSetsInTrees.tex#L4214-L4220). Reaching the smaller quota of $b$ failures still allows a run of successes. Suppose the prefix has $i$ successes. For each $0\le p\le k-i$, the event that this prefix is followed by at least $p$ consecutive successes has mass $\Phi(Dt^{i+p}q^b)$ under either law, by the prefix identity with $j=b$. These tail masses determine the distribution of the run length, so the two laws can use the same run.

Only after that run does the smaller-quota string continue entirely with failures. This is the latest possible continuation in the order used in the paper. Increasing the quota can only increase the corresponding cumulative mass. Making this step explicit after line 4217 would clarify the use of (T5).
