module

public import HTTrees.EligibleBinomialOrder
public import HTTrees.EligibleQuantileCoupling

@[expose] public section

namespace HTTrees

private theorem prefix_eq_restricted_total {p : ℕ→ℚ} {n : ℕ}
    (hp : ∀ i≥n,p i=0) (k : ℕ) :
    lowerCumulative p k=∑ i∈(Finset.range n).filter (fun i => i<k),p i := by
  by_cases h : k≤n
  · have E : (Finset.range n).filter (fun i => i<k)=Finset.range k := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [E]
    rfl
  · have E : (Finset.range n).filter (fun i => i<k)=Finset.range n := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [E]
    exact (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) (fun i _ hi =>
      hp i (by simpa only [Finset.mem_range,not_lt] using hi))).symm

private theorem eligible_count_shift_prefix (b c s k : ℕ) :
    lowerCumulative (eligibleCountShift b c s) (k+1)=lowerCumulative (eligibleCountWeight b c s) k := by
  unfold lowerCumulative
  rw [Finset.sum_range_succ']
  simp [eligibleCountShift]

private theorem prefix_div (p : ℕ→ℚ) (Z : ℚ) (k : ℕ) :
    lowerCumulative (fun i => p i/Z) k=lowerCumulative p k/Z := by
  simp only [lowerCumulative,div_eq_mul_inv,Finset.sum_mul]

/-- The count of chosen block vertices admits a coupling that increases
by zero or one when an eligible sample grows by one vertex. -/
theorem eligible_count_quantile_coupling (b c s N : ℕ) (hN : s+2≤N)
    (hP : 0<lowerCumulative (eligibleCountWeight b c s) N)
    (hQ : 0<lowerCumulative (eligibleCountWeight b c (s+1)) N) :
    let p (i : ℕ) := eligibleCountWeight b c s i/lowerCumulative (eligibleCountWeight b c s) N
    let q (j : ℕ) := eligibleCountWeight b c (s+1) j/lowerCumulative (eligibleCountWeight b c (s+1)) N
    (∀ i<N, ∑ j∈Finset.range N,quantileCoupling p q i j=p i) ∧
    (∀ j<N, ∑ i∈Finset.range N,quantileCoupling p q i j=q j) ∧
    (∀ i j, (j<i ∨ i+1<j) → quantileCoupling p q i j=0) := by
  let A := eligibleCountWeight b c s
  let B := eligibleCountWeight b c (s+1)
  let A' := eligibleCountShift b c s
  let p (i : ℕ) := A i/lowerCumulative A N
  let q (i : ℕ) := B i/lowerCumulative B N
  have p0 (i : ℕ) : 0≤p i := div_nonneg (eligibleCountWeight_nonneg ..) hP.le
  have q0 (i : ℕ) : 0≤q i := div_nonneg (eligibleCountWeight_nonneg ..) hQ.le
  have p1 : lowerCumulative p N=1 := by rw [prefix_div,div_self (ne_of_gt hP)]
  have q1 : lowerCumulative q N=1 := by rw [prefix_div,div_self (ne_of_gt hQ)]
  have Az (i : ℕ) (hi : N≤i) : A i=0 := if_neg (by omega)
  have Bz (i : ℕ) (hi : N≤i) : B i=0 := if_neg (by omega)
  have A'z (i : ℕ) (hi : N≤i) : A' i=0 := by
    unfold A' eligibleCountShift eligibleCountWeight
    rw [if_neg (by omega : i≠0),if_neg (by omega)]
  have sumEq : lowerCumulative A' N=lowerCumulative A N := by
    conv_lhs => rw [← show N-1+1=N by omega,eligible_count_shift_prefix]
    rw [← show N-1+1=N by omega,lowerCumulative_succ]
    have H : A (N-1)=0 := if_neg (by omega)
    rw [H,add_zero,Nat.add_sub_cancel]
  have low (k : ℕ) : lowerCumulative q k≤lowerCumulative p k := by
    have H := likelihoodRatio_normalized_lowerTail (Finset.range N) A B k hP hQ
      (fun i _ j _ hij => eligible_count_mlr_upper b c s hij)
    rw [← prefix_eq_restricted_total Az,← prefix_eq_restricted_total Bz] at H
    change lowerCumulative B k/lowerCumulative B N≤lowerCumulative A k/lowerCumulative A N at H
    simpa only [p,q,prefix_div] using H
  have up (k : ℕ) : lowerCumulative p k≤lowerCumulative q (k+1) := by
    have hPos : 0<lowerCumulative A' N := sumEq.symm ▸ hP
    have H := likelihoodRatio_normalized_lowerTail (Finset.range N) B A' (k+1) hQ hPos
      (fun i _ j _ hij => eligible_count_mlr_shift_lower b c s hij)
    rw [← prefix_eq_restricted_total Bz,← prefix_eq_restricted_total A'z] at H
    change lowerCumulative A' (k+1)/lowerCumulative A' N≤lowerCumulative B (k+1)/lowerCumulative B N at H
    rw [sumEq,show lowerCumulative A' (k+1)=lowerCumulative A k from eligible_count_shift_prefix ..] at H
    simpa only [p,q,prefix_div] using H
  exact ⟨fun _ hi => quantileCoupling_row p0 q0 p1 q1 hi,
    fun _ hj => quantileCoupling_column p0 q0 p1 q1 hj,quantileCoupling_band p0 q0 low up⟩

#print axioms eligible_count_quantile_coupling

end HTTrees
