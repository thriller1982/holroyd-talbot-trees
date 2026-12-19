module

public import HTTrees.ExteriorAmbientCuts

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem shiftedNormalized_coeff_zero_le_one (P : Finset (Finset ℕ)) (m : ℕ) :
    coeff 0 (shiftedNormalized P m) ≤ 1 := by
  rw [coeff_zero_eq_constantCoeff,shiftedNormalized,map_mul,map_pow,map_sub,map_one,
    constantCoeff_X,sub_zero,one_pow,one_mul,map_sum]
  have E : constantCoeff ratio=0 := by simp [ratio]
  simp only [map_pow,E]
  by_cases h : (∅ : Finset ℕ)∈P
  · rw [Finset.sum_eq_single_of_mem ∅ h (fun A _ hA => zero_pow (Finset.card_ne_zero.mpr
      (Finset.ne_empty_iff_nonempty.mp hA)))]
    simp
  · rw [Finset.sum_eq_zero (fun A hA => zero_pow (Finset.card_ne_zero.mpr
      (Finset.ne_empty_iff_nonempty.mp (fun he => h (he ▸ hA)))))]
    norm_num

theorem ExteriorAmbient.cutError_le_central {n : ℕ} (A : ExteriorAmbient n) {p q k : ℕ}
    (h : p+q=2*k+2) :
    A.cutError p q ≤ (((2*k+2).choose (k+1) : ℕ) : ℚ) := by
  unfold cutError normalization
  apply le_trans (mul_le_of_le_one_left (by positivity) (shiftedNormalized_coeff_zero_le_one _ _))
  rw [h]
  exact_mod_cast (by simpa only [show (2*k+2)/2=k+1 by omega] using Nat.choose_le_middle p (2*k+2))

#print axioms ExteriorAmbient.cutError_le_central

end HTTrees.Exterior
