module

public import HTTrees.ForestMomentSmoothing

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

/-- Finite dual of multiplication by 1−cX. It preserves positivity under
the indicated ratio condition on the test weights. -/
theorem weighted_series_sub_X_nonneg (N : ℕ) (w : ℕ→ℚ) (c : ℚ) (R : ℚ⟦X⟧)
    (hR : CoeffNN R) (hw : ∀ j<N,0 ≤ w j)
    (hs : ∀ j,j+1<N → c*w (j+1) ≤ w j) :
    0 ≤ ∑ j∈Finset.range N,w j*coeff j ((1-C c*X)*R) := by
  cases N with
  | zero => simp
  | succ n =>
    simp only [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul,mul_sub,Finset.sum_sub_distrib]
    rw [sub_nonneg]
    conv_lhs => rw [Finset.sum_range_succ']
    rw [coeff_zero_X_mul,mul_zero,mul_zero,add_zero]
    conv_rhs => rw [Finset.sum_range_succ]
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (hw n (by omega)) (hR n)))
    apply Finset.sum_le_sum
    intro j hj
    rw [coeff_succ_X_mul,← mul_assoc, mul_comm (w (j+1)) c]
    exact mul_le_mul_of_nonneg_right (hs j (by have := Finset.mem_range.mp hj; omega)) (hR j)

theorem weighted_smooth_nonneg (N : ℕ) (w : ℕ→ℚ) (E : ℚ⟦X⟧)
    (hE : SmoothNN E) (hw : ∀ j<N,0 ≤ w j)
    (hs : ∀ j,j+1<N → w (j+1) ≤ rho*w j) :
    0 ≤ ∑ j∈Finset.range N,w j*coeff j E := by
  let R := E*smoothing
  have H : E=(1-C (1/rho)*X)*R := by
    unfold R
    rw [mul_comm E smoothing,←mul_assoc,smoothing,one_sub_CX_mul_geom,one_mul]
  rw [H]
  apply weighted_series_sub_X_nonneg N w _ R hE hw
  intro j hj
  have hr : 0<rho := by norm_num [rho]
  have E := hs j hj
  rw [one_div,← div_eq_inv_mul]
  exact (div_le_iff₀ hr).mpr (by simpa only [mul_comm] using E)

theorem weighted_reverse_nonneg (N : ℕ) (w : ℕ→ℚ) {E R₁ R₂ : ℚ⟦X⟧}
    (h : E=R₁+(1-X)*R₂) (h₁ : CoeffNN R₁) (h₂ : CoeffNN R₂)
    (hw : ∀ j<N,0 ≤ w j) (hs : ∀ j,j+1<N → w (j+1) ≤ w j) :
    0 ≤ ∑ j∈Finset.range N,w j*coeff j E := by
  rw [h]
  simp only [map_add,mul_add,Finset.sum_add_distrib]
  apply add_nonneg
  · exact Finset.sum_nonneg fun j hj=>mul_nonneg (hw j (Finset.mem_range.mp hj)) (h₁ j)
  · simpa only [map_one,one_mul] using weighted_series_sub_X_nonneg N w 1 R₂ h₂ hw
      (fun j hj=>by simpa only [one_mul] using hs j hj)

#print axioms weighted_smooth_nonneg
#print axioms weighted_reverse_nonneg
end HTTrees.ForestAnalytic
