module

public import HTTrees.QuotaPrefixMass

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem quotaWeight_add_depth (H : ℚ⟦X⟧) (k b c : ℕ) :
    quotaWeight ((1-X)^c*H) k (b+c) = quotaWeight H k b := by
  induction c with
  | zero => simp
  | succ c ih =>
    unfold quotaWeight at *
    rw [pow_succ',mul_assoc,show k+(b+(c+1))=(k+(b+c))+1 by omega,
      phi_pascal (Nat.le_add_right k (b+c)),ih]

theorem quotaPrefixMass_upperEnvelope {H : ℚ⟦X⟧} (hH : CoeffNN H) (k b : ℕ) (s : ℚ) :
    quotaPrefixMass H k b s ≤ quotaWeight H k b*clampUnit ((2:ℚ)^k*s) := by
  induction n : k+b using Nat.strong_induction_on generalizing k b s with
  | ind n ih =>
    cases b with
    | zero => rw [quotaPrefixMass]
    | succ b =>
      cases k with
      | zero =>
        rw [quotaPrefixMass,pow_zero,one_mul]
        apply mul_le_mul_of_nonneg_left _ (quotaWeight_nonneg hH _ _)
        by_cases hs : s ≤ 1
        · apply clampUnit_mono
          have hp : (1:ℚ) ≤ (2:ℚ)^(b+1) := one_le_pow₀ (by norm_num)
          have HH := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hs)
          nlinarith
        · rw [clampUnit_eq_one (by linarith : 1 ≤ s)]
          exact clampUnit_le_one _
      | succ k =>
        rw [quotaPrefixMass]
        split
        · have HP := ih (k+(b+1)) (by omega) k (b+1) (2*s) rfl
          rw [show (2:ℚ)^k*(2*s)=(2:ℚ)^(k+1)*s by rw [pow_succ]; ring] at HP
          exact HP.trans (mul_le_mul_of_nonneg_right
            (by rw [quotaWeight_split]; exact le_add_of_nonneg_right (quotaWeight_nonneg hH _ _))
            (clampUnit_nonneg _))
        · rename_i hn
          have hp : (1:ℚ) ≤ (2:ℚ)^k := one_le_pow₀ (by norm_num)
          have hh : (1:ℚ) ≤ (2:ℚ)^(k+1)*s := by
            rw [pow_succ]
            have H := mul_nonneg (sub_nonneg.mpr hp) (show (0:ℚ) ≤ 2*s by linarith)
            nlinarith
          rw [clampUnit_eq_one hh,mul_one,quotaWeight_split]
          exact add_le_add le_rfl (quotaPrefixMass_bounds hH _ _ _).2

/-- Enlarging the failure quota, while changing H by the compensating
factor, moves the cut mass weakly to the right. -/
theorem quotaPrefixMass_depth_mono {H : ℚ⟦X⟧} (hH : CoeffNN H) (c : ℕ)
    (hH' : CoeffNN ((1-X)^c*H)) (k b : ℕ) (s : ℚ) :
    quotaPrefixMass ((1-X)^c*H) k (b+c) s ≤ quotaPrefixMass H k b s := by
  induction n : k+b using Nat.strong_induction_on generalizing k b s with
  | ind n ih =>
    cases b with
    | zero =>
      rw [quotaPrefixMass]
      have H' := quotaPrefixMass_upperEnvelope hH' k (0+c) s
      rwa [quotaWeight_add_depth] at H'
    | succ b =>
      cases k with
      | zero =>
        rw [show b.succ+c=(b+c)+1 by omega,quotaPrefixMass,quotaPrefixMass,
          ← show b.succ+c=(b+c)+1 by omega,quotaWeight_add_depth]
        apply mul_le_mul_of_nonneg_left _ (quotaWeight_nonneg hH _ _)
        rw [show b.succ+c=b+c+1 by omega]
        by_cases hs : s ≤ 1
        · apply clampUnit_mono
          have hp : (2:ℚ)^(b+1) ≤ (2:ℚ)^(b+c+1) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have H := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hs)
          linarith
        · have hb' : (1:ℚ) ≤ 1-2^(b+1)*(1-s) := by
            have hh := mul_nonpos_of_nonneg_of_nonpos (show (0:ℚ) ≤ 2^(b+1) by positivity)
              (show 1-s ≤ 0 by linarith)
            linarith
          rw [clampUnit_eq_one hb']
          exact clampUnit_le_one _
      | succ k =>
        rw [show b.succ+c=(b+c)+1 by omega,quotaPrefixMass,quotaPrefixMass]
        split
        · rw [← show b.succ+c=(b+c)+1 by omega]
          exact ih (k+(b+1)) (by omega) k (b+1) (2*s) rfl
        · rw [← show b.succ+c=(b+c)+1 by omega,quotaWeight_add_depth]
          exact add_le_add le_rfl (ih (k+1+b) (by omega) (k+1) b (2*s-1) rfl)

theorem quotaPrefixCDF_depth_mono {H : ℚ⟦X⟧} (hH : CoeffNN H) (c : ℕ)
    (hH' : CoeffNN ((1-X)^c*H)) (k b : ℕ) (s : ℚ) :
    quotaPrefixCDF ((1-X)^c*H) k (b+c) s ≤ quotaPrefixCDF H k b s := by
  unfold quotaPrefixCDF
  rw [quotaWeight_add_depth]
  exact div_le_div_of_nonneg_right (quotaPrefixMass_depth_mono hH c hH' k b s)
    (quotaWeight_nonneg hH k b)

#print axioms quotaWeight_add_depth
#print axioms quotaPrefixCDF_depth_mono

end HTTrees.ForestAnalytic
