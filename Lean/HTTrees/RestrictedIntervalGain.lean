module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HTTrees

private def intervalIncrement (w : ℕ→ℚ) (t : ℕ) : ℚ :=
  if t=0 then w 0-1 else w t-w (t-1)

private theorem intervalWeight_prefix (w : ℕ→ℚ) (j : ℕ) :
    w j=1+∑ t∈Finset.range (j+1),intervalIncrement w t := by
  induction j with
  | zero => simp [intervalIncrement]
  | succ j ih =>
    rw [Finset.sum_range_succ,intervalIncrement,if_neg (Nat.succ_ne_zero _),Nat.succ_sub_one]
    linarith only [ih]

/-- Summation by parts for the initial interval in the manuscript's
refined near-cross estimate. The differences `d` may have either sign. -/
theorem weighted_suffix_gain {n : ℕ} (w d : ℕ→ℚ) (h0 : 0<n → 1≤w 0)
    (hmon : ∀ t, t+1<n → w t≤w (t+1))
    (hTail : ∀ t<n,0≤∑ j∈(Finset.range n).filter (fun j => t≤j),d j) :
    ∑ j∈Finset.range n,d j≤∑ j∈Finset.range n,w j*d j := by
  classical
  have E (j : ℕ) (hj : j<n) :
      ∑ t∈Finset.range (j+1),intervalIncrement w t =
        ∑ t∈Finset.range n, if t≤j then intervalIncrement w t else 0 := by
    have H : (Finset.range n).filter (fun t => t≤j)=Finset.range (j+1) := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    rw [← Finset.sum_filter,H]
  have F : (∑ j∈Finset.range n,w j*d j)=
      (∑ j∈Finset.range n,d j)+
        ∑ t∈Finset.range n,intervalIncrement w t*(∑ j∈(Finset.range n).filter (fun j => t≤j),d j) := by
    calc
      _ = ∑ j∈Finset.range n,d j+
          ∑ j∈Finset.range n,∑ t∈Finset.range n,
            if t≤j then intervalIncrement w t*d j else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [intervalWeight_prefix w j,E j (Finset.mem_range.mp hj),add_mul,one_mul,Finset.sum_mul]
        simp only [ite_mul,zero_mul]
      _ = _ := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t ht
        rw [← Finset.sum_filter,Finset.mul_sum]
  have T : 0≤∑ t∈Finset.range n,intervalIncrement w t*(∑ j∈(Finset.range n).filter (fun j => t≤j),d j) := by
    apply Finset.sum_nonneg
    intro t ht
    have ht' := Finset.mem_range.mp ht
    refine mul_nonneg ?_ (hTail t ht')
    unfold intervalIncrement
    split
    · rename_i h
      exact sub_nonneg.mpr (h0 (by omega))
    · rename_i h
      apply sub_nonneg.mpr
      simpa only [show t-1+1=t by omega] using hmon (t-1) (by omega)
  rw [F]
  linarith only [T]

/-- The extra contribution from the later run lengths is nonnegative
under the singleton comparisons in equation (interval-gain). -/
theorem weighted_interval_gain {N I : ℕ} (hI : I≤N) (w d : ℕ→ℚ)
    (h0 : 0<I → 1≤w 0) (hmon : ∀ t, t+1<I → w t≤w (t+1))
    (hTail : ∀ t<I,0≤∑ j∈(Finset.range I).filter (fun j => t≤j),d j)
    (hW : ∀ j, I≤j → j<N → 0≤w j)
    (hD : ∀ j, I≤j → j<N → 0≤d j) :
    ∑ j∈Finset.range I,d j≤∑ j∈Finset.range N,w j*d j := by
  apply (weighted_suffix_gain w d h0 hmon hTail).trans
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hI)
  intro j hj hj'
  have A := Finset.mem_range.mp hj
  have B : I≤j := by simpa only [Finset.mem_range,not_lt] using hj'
  exact mul_nonneg (hW j B A) (hD j B A)

#print axioms weighted_interval_gain

end HTTrees
