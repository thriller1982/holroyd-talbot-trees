module

public import HTTrees.CappedFiberWeights
public import HTTrees.QuotaPrefixIntervals
public import HTTrees.IntervalScaling
public import HTTrees.ForestLocalDifferential
public import HTTrees.ForestProductOrder

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

theorem shiftedNormalized_coeffNN {P : Finset (Finset ℕ)} {m : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P m) :
    CoeffNN (shiftedNormalized P m) := by
  have H := shifted_scaled_series P m hdown hshift hext (1-X) ratio (by
    rw [mul_add,mul_one,q_mul_ratio,sub_add_cancel])
  rw [q_mul_ratio] at H
  rw [shiftedNormalized,H]
  exact (coeffNN_sum _ _ (fun _ _ => coeffNN_X.pow _)).add
    (coeffNN_sum _ _ (fun _ _ => (coeffNN_X.pow _).mul (coeffNN_ratio.pow _)))

theorem shiftedNormalized_shift_depth (P : Finset (Finset ℕ)) (m c : ℕ) :
    shiftedNormalized P (m+c) = (1-X)^c*shiftedNormalized P m := by
  simp only [shiftedNormalized,pow_add]
  ring

/-- At admissible quotas the total count is the quota weight. -/
theorem quotaWeight_shiftedNormalized (P : Finset (Finset ℕ)) (k b : ℕ) :
    quotaWeight (shiftedNormalized P (k+b)) k b = ((shiftedRank P k).card : ℚ) := by
  rw [quotaWeight,phi_eq_subst_coeff (Nat.le_add_right k b),shiftedNormalized_substitution,
    coeff_shiftedFaceSeries]

theorem phi_pow_prefix (H : ℚ⟦X⟧) (k b : ℕ) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ b) :
    phi k (k+b) ((X^i*(1-X)^j)*H) = quotaWeight H (k-i) (b-j) := by
  calc
    _ = phi ((k-i)+i) (((k-i)+b)+i) (X^i*((1-X)^j*H)) := by
      rw [Nat.sub_add_cancel hi,show k-i+b+i=k+b by omega,mul_assoc]
    _ = quotaWeight ((1-X)^j*H) (k-i) (b-j+j) := by
      rw [phi_X_pow_mul,quotaWeight,Nat.sub_add_cancel hj]
    _ = _ := quotaWeight_add_depth H (k-i) (b-j) j

/-- Uniform k-face counts at a prescribed prefix equal the quota distribution's
weight once the specified successes and failures have been consumed. -/
theorem shiftedPattern_count_quotaWeight {P : Finset (Finset ℕ)} {k b q : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P (k+b))
    {S : Finset ℕ} (hS : S ⊆ Finset.range q) (hk : S.card ≤ k) (hb : q-S.card ≤ b) :
    ((shiftedPattern P q k S).card : ℚ) =
      quotaWeight (shiftedNormalized P (k+b)) (k-S.card) (b-(q-S.card)) := by
  let F : ℚ⟦X⟧ := X^S.card*(1-X)^(q-S.card)
  have hSq : S.card ≤ q := by simpa using Finset.card_le_card hS
  have H := phi_eq_subst_coeff (Nat.le_add_right k b) (F*shiftedNormalized P (k+b))
  rw [map_mul momentSubst,mul_comm (momentSubst F),← mul_assoc,shiftedNormalized_substitution] at H
  rw [shiftedPattern_coefficient hdown hshift hext hS hk (by omega),← H]
  exact phi_pow_prefix _ k b hk hb

#print axioms shiftedNormalized_coeffNN
#print axioms shiftedPattern_count_quotaWeight

end HTTrees
