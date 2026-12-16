# Independent verification of the finite claims

This package accompanies [*Intersecting families of independent sets in trees*](../LaTeX/IntersectingIndependentSetsInTrees.pdf) by Qingyong Liu. Version [v1.1.0](https://doi.org/10.5281/zenodo.25299202) adds reproducible checks and the P0 review to the [first release](https://doi.org/10.5281/zenodo.25297269). The 63-page PDF and its [TeX source](../LaTeX/IntersectingIndependentSetsInTrees.tex) retain every byte of v1.0.0.

## Run all nine checks

Use Python 3.10 or later with assertions enabled. From the repository root or the extracted ZIP, run

~~~sh
python -B verification/verify_all.py
~~~

From inside this directory, run `python -B verify_all.py`. To replay only the integer certificates, run `python -B verification/verify_changes.py` at the root or `python -B verify_changes.py` here. The data path is resolved from the script's location. Nothing needs to be downloaded or installed beyond Python.

[The runner](verify_all.py) launches each check in a separate process with the current Python executable and `-B -I -S`. This disables bytecode writes, isolates the interpreter and skips site initialization. It prints each check's output, then a table of exit codes and elapsed seconds. A failed check gives the runner a nonzero exit code. Avoid `-O`, `-OO` and `PYTHONOPTIMIZE` because the checks use assertions.

The release test used a fresh CPython 3.12.16 environment with no installed distributions. All nine scripts returned 0 from both working directories. The eight saved outputs matched after normalizing line endings and trimming surrounding whitespace. The counts for the remaining script matched the spectral review. Times vary by machine.

## Eleven pseudocode blocks

The links use one-based line numbers in the distributed TeX, including the opening and closing `verbatim` lines. Some scripts also check nearby scalar comparisons. Blocks 3 and 4 share one script, as do blocks 8 and 9.

| Block and TeX lines | Script and evidence | What the check establishes |
| --- | --- | --- |
| 1 · [986–1009](../LaTeX/IntersectingIndependentSetsInTrees.tex#L986-L1009) | [forest_cubics.py](forest_cubics.py) · [output](audit/forest_results.txt) | Lines 915–1013 and auxiliary estimates in §§2–3. Checks 18 tangent rows, 72 discriminants, 216 curvature conditions and 1,135,924 direct cases for (I)–(III). |
| 2 · [2024–2049](../LaTeX/IntersectingIndependentSetsInTrees.tex#L2024-L2049) | [stars_polynomials.py](stars_polynomials.py) · [output](audit/stars_polynomials.log) | Lines 1951–2168. Tests 47,232 homogeneous coefficients, 2,276 small cases and 36 substitutions for $d=1$. |
| 3 · [2662–2701](../LaTeX/IntersectingIndependentSetsInTrees.tex#L2662-L2701) | [stars_C1.py](stars_C1.py) · [output](audit/stars_C1.log) | Lines 2455–2512 and 2626–2754. Checks the (C1) bounds with outward rounding, 7,011 parameter pairs and 287,451 tests of (C10). |
| 4 · [2712–2748](../LaTeX/IntersectingIndependentSetsInTrees.tex#L2712-L2748) | [stars_C1.py](stars_C1.py) · [output](audit/stars_C1.log) | Iterates the centre constraints, including the uniform tail for $r\ge160$. The 112,176 centre classes require 17,632 updates, at most four per class. |
| 5 · [2988–2999](../LaTeX/IntersectingIndependentSetsInTrees.tex#L2988-L2999) | [stars_MS.py](stars_MS.py) · [output](audit/stars_MS.log) | Lines 2766–3430. Checks both 300-interval product bounds, the support-edge estimates and the single-vertex inequalities (S1)–(S5). |
| 6 · [4113–4149](../LaTeX/IntersectingIndependentSetsInTrees.tex#L4113-L4149) | [verify_ranks.py](verify_ranks.py) · [output](audit/ranks_results.txt) | Lines 4005–4157 and 4248–4447. Checks 251 slopes, 927 interval comparisons, 18 zero-length cases, the rank-four endpoint and the large-rank reductions. |
| 7 · [4796–4826](../LaTeX/IntersectingIndependentSetsInTrees.tex#L4796-L4826) | [verify_pair.py](verify_pair.py) · [output](audit/pair_results.txt) | Lines 4655–4832. Builds four depth-eight probability trees and tests six strict bounds using vertices and edge intersections. |
| 8 · [5286–5304](../LaTeX/IntersectingIndependentSetsInTrees.tex#L5286-L5304) | [verify_changes.py](verify_changes.py) · [output](audit/changes_results.txt) | Lines 5199–5371. Reconstructs 768 moment columns and visits 6,371 nodes over 13 inputs. The cut ordering excludes 81 nodes. |
| 9 · [5324–5339](../LaTeX/IntersectingIndependentSetsInTrees.tex#L5324-L5339) | [verify_changes.py](verify_changes.py) · [witnesses](changes_witnesses.jsonl) | Checks the separation condition for each of the 3,111 witness leaves directly by integer arithmetic. See the certificate argument below. |
| 10 · [5627–5647](../LaTeX/IntersectingIndependentSetsInTrees.tex#L5627-L5647) | [spectrum_factors.py](spectrum_factors.py) · [review and counts](audit/spectrum_review.md) | Lines 5567–5647 and auxiliary margins. Checks 10,550,810 comparisons for $61\le s<400$ with no ties, 294,500 grid comparisons, 98 further cases and tail bounds. |
| 11 · [5891–5913](../LaTeX/IntersectingIndependentSetsInTrees.tex#L5891-L5913) | [spectrum_boxes.py](spectrum_boxes.py) · [output](audit/spectrum_boxes.log) | Lines 5823–5933. Checks rational intervals and midpoint estimates for (G10) and (G11). The node counts are 1,282 and 11,876, with maximum depths 11 and 17. |

Four disjoint counts alone give **12,028,466 exact integer or rational checks**. These comprise 1,135,924 direct forest cases, 47,232 coefficient tests, 10,550,810 spectral comparisons and 294,500 spectral grid tests. This lower bound excludes the integer witnesses and all other checks. The counts measure finite tests. A single test can cover many trees.

## How to verify the witnesses

Each line of [changes_witnesses.jsonl](changes_witnesses.jsonl) has the form `[system, row, path, [[constraint, weight], ...]]`. The system is 2, 5 or 7. The input row is one-based and constraint indices are zero-based. The binary path records successive closed bisections. The checker reconstructs each box from its starting domain, rebuilds the constraints, and checks that every witness is used exactly once.

For rows $A x\le 0$, let $I$ index ordinary variables in $[0,1]$ and $J$ index the nonnegative masses summing to one. The integer weights $\mu_i$ have sum $H>0$. Write $v=\sum_i\mu_i A_i$. For every $j\in J$ the checker verifies

$$
v_j-\sum_{k\in I}\max(0,-v_k)\ \ge\ 10^{-7}H.
$$

The masses contribute at least the minimum of the $v_j$ over $J$. The ordinary variables can reduce this by at most the displayed penalty. The weighted row sum is therefore positive, contradicting feasibility. The checker clears denominators before comparing integers.

The audit used floating-point optimization to discover candidate multipliers. Block 9 is covered by checking the resulting separation inequalities directly. Replaying a simplex pivot sequence or its fallback enumeration is unnecessary for that test. The distributed copy of `verify_changes.py` omits the original optional NumPy search and write mode, rejects duplicate keys, and checks the witness count. Its mathematical validation and subdivision rules are unchanged. The other eight scripts, the witness data and the eight reference logs are byte-identical to the audit inputs.

## Which manuscript was checked?

The original P0 audit used the unsigned TeX. Only lines 9 and 10 differ from the published TeX, which fills in the author, ORCID and date. The mathematical body, line numbering and all 11 blocks agree. These hashes distinguish the review input from the two identical public versions.

| Material | SHA-256 |
| --- | --- |
| Published TeX, both versions | `3e7a1d82bbd1868bb21d739dfd2e6a1246db80210e6a92077b609f7327994cb8` |
| Published PDF, both versions | `a83cec0e5ccd2bc4ed1146b3d91e42c260bfa87679cd63524cce8b47f53a74b7` |
| Unsigned TeX used in the audit | `f14e76a32400aafe20dfb8e123e57199bda85050a7e3c5e7f81aa77e15b6e640` |
| Bytes following `\begin{document}` through EOF, all three TeX copies | `fd5111231592136429312b66b23d659e81ac00066bd9ec38b66a60dedfbab52e` |

To reconstruct the audit input in memory, run the following Python from the repository root. This leaves both files untouched.

~~~python
from hashlib import sha256
from pathlib import Path

tex = Path("LaTeX/IntersectingIndependentSetsInTrees.tex").read_bytes()
lines = tex.splitlines(keepends=True)
lines[8:10] = [b"\\author{}\n", b"\\date{}\n"]
print(sha256(b"".join(lines)).hexdigest())
print(sha256(tex.split(rb"\begin{document}", 1)[1]).hexdigest())
~~~

## Review archive and two optional clarifications

The [P0 report](audit/REFEREE-REPORT.md) and its four supporting reviews are in Chinese. The reviews cover [forests and prefixes](audit/forest_review.md), [stars and supports](audit/stars_review.md), [rank transitions and contractions](audit/transition_review.md), and [exterior algebra and spectral estimates](audit/spectrum_review.md). Release edits explain the two source hashes, update links and commands, and distinguish witness discovery from replay. The report's two original D paragraphs are reproduced verbatim below.

**D1.** Extend the terminal count by zero for $I>p$. The defining set is empty in that range.

**D2.** When the smaller failure quota is reached, the initial run of further successes can still be coupled under both laws using the prefix formula with $j=b$. Only after this run does the smaller-quota string have an all-failure continuation.

<details>
<summary>Original wording of D1 and D2 from the P0 report</summary>

**D1　末段计数的定义域，第 1679–1682、1725–1729、1765–1767 行。** 首次定义 \(b_I(L)\) 时限于 \(I\le p\)，一般性陈述后面又约定负下标二项式为零。建议把 \(I>p\) 时的 \(b_I(L)=0\) 也写出。因为 \(\ell(C)\le p\)，这是原集合定义的直接延伸。第 6 节实际调用均在原定义域内。

**D2　改变失败配额后的续串，第 3584–3589、3602–3610、4214–4220 行。** 仅说两种分布在首次耗尽较小配额前一致，容易使人误以为一到第 \(b\) 次失败就立即全补失败。实际均匀串可能还有一段连续成功。设此时已有 \(i\) 次成功。对每个 \(0\le p\le k-i\)，指定此前的前缀且随后至少有 \(p\) 次连续成功，其质量仍由第 3584–3589 行带 \(j=b\) 的公式给出。因此两种配额下这段连续成功次数具有相同分布，可以一并耦合。此后小配额串只剩失败，是最晚的续串，大配额的累计质量只会更大。建议在第 4217 行后补这一句推导。原稿已有足以推出结论的恒等式，(T5) 及其小秩误差界无需更改。

</details>

The report records no A, B or C findings. These scripts verify finite claims and certificates. The algebraic and combinatorial arguments still require mathematical review. No Lean 4 formalization is included. Independent checks and corrections are welcome.
