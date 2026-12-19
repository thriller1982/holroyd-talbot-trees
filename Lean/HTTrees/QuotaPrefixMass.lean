module

public import HTTrees.ForestMomentMixture
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- Total mass of the binomial experiment with the given quotas. -/
noncomputable def quotaWeight (H : ℚ⟦X⟧) (k b : ℕ) : ℚ := phi k (k+b) H

theorem quotaWeight_nonneg {H : ℚ⟦X⟧} (hH : CoeffNN H) (k b : ℕ) :
    0 ≤ quotaWeight H k b := phi_nonneg _ _ hH

theorem quotaWeight_split (H : ℚ⟦X⟧) (k b : ℕ) :
    quotaWeight H (k+1) (b+1) = quotaWeight H k (b+1)+quotaWeight H (k+1) b := by
  unfold quotaWeight
  have H' := phi_pascal (k:=k+1) (M:=k+1+b) (by omega) H
  rw [sub_mul,one_mul,phi_sub,show k+1+b+1 = (k+(b+1))+1 by omega,phi_X_mul] at H'
  rw [show k+1+(b+1) = (k+(b+1))+1 by omega]
  linarith

def clampUnit (x : ℚ) : ℚ := max 0 (min 1 x)

theorem clampUnit_nonneg (x : ℚ) : 0 ≤ clampUnit x := le_max_left _ _

theorem clampUnit_le_one (x : ℚ) : clampUnit x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem clampUnit_mono : Monotone clampUnit :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem clampUnit_eq_zero {x : ℚ} (h : x ≤ 0) : clampUnit x = 0 := by
  unfold clampUnit
  rw [min_eq_right (h.trans (by norm_num)),max_eq_left h]

theorem clampUnit_eq_one {x : ℚ} (h : 1 ≤ x) : clampUnit x = 1 := by
  unfold clampUnit
  rw [min_eq_left h,max_eq_right (by norm_num)]

/-- Unnormalized mass at a rational cut. Success is put first. At a
quota boundary the remaining forced bits precede a fair binary tail. -/
noncomputable def quotaPrefixMass (H : ℚ⟦X⟧) : ℕ → ℕ → ℚ → ℚ
  | k, 0, s => quotaWeight H k 0 * clampUnit ((2:ℚ)^k*s)
  | 0, b+1, s => quotaWeight H 0 (b+1) * clampUnit (1-(2:ℚ)^(b+1)*(1-s))
  | k+1, b+1, s =>
    if s ≤ 1/2 then quotaPrefixMass H k (b+1) (2*s)
    else quotaWeight H k (b+1)+quotaPrefixMass H (k+1) b (2*s-1)
termination_by k b _ => k+b

theorem quotaPrefixMass_bounds {H : ℚ⟦X⟧} (hH : CoeffNN H) (k b : ℕ) (s : ℚ) :
    0 ≤ quotaPrefixMass H k b s ∧ quotaPrefixMass H k b s ≤ quotaWeight H k b := by
  induction n : k+b using Nat.strong_induction_on generalizing k b s with
  | ind n ih =>
    cases b with
    | zero =>
      rw [quotaPrefixMass]
      exact ⟨mul_nonneg (quotaWeight_nonneg hH _ _) (clampUnit_nonneg _),
        mul_le_of_le_one_right (quotaWeight_nonneg hH _ _) (clampUnit_le_one _)⟩
    | succ b =>
      cases k with
      | zero =>
        rw [quotaPrefixMass]
        exact ⟨mul_nonneg (quotaWeight_nonneg hH _ _) (clampUnit_nonneg _),
          mul_le_of_le_one_right (quotaWeight_nonneg hH _ _) (clampUnit_le_one _)⟩
      | succ k =>
        rw [quotaPrefixMass,quotaWeight_split]
        split
        · have H := ih (k+(b+1)) (by omega) k (b+1) (2*s) rfl
          exact ⟨H.1,H.2.trans (le_add_of_nonneg_right (quotaWeight_nonneg hH _ _))⟩
        · have H := ih (k+1+b) (by omega) (k+1) b (2*s-1) rfl
          exact ⟨add_nonneg (quotaWeight_nonneg hH _ _) H.1,add_le_add le_rfl H.2⟩

theorem quotaPrefixMass_mono {H : ℚ⟦X⟧} (hH : CoeffNN H) (k b : ℕ) :
    Monotone (quotaPrefixMass H k b) := by
  induction n : k+b using Nat.strong_induction_on generalizing k b with
  | ind n ih =>
    intro s t hst
    cases b with
    | zero =>
      simp only [quotaPrefixMass]
      exact mul_le_mul_of_nonneg_left (clampUnit_mono
        (mul_le_mul_of_nonneg_left hst (by positivity))) (quotaWeight_nonneg hH _ _)
    | succ b =>
      cases k with
      | zero =>
        simp only [quotaPrefixMass]
        apply mul_le_mul_of_nonneg_left (clampUnit_mono ?_) (quotaWeight_nonneg hH _ _)
        gcongr
      | succ k =>
        simp only [quotaPrefixMass]
        by_cases hs : s ≤ 1/2
        · rw [ite_eq_left hs]
          by_cases ht : t ≤ 1/2
          · rw [ite_eq_left ht]
            have Hmon := ih (k+(b+1)) (by omega) k (b+1) rfl
            exact Hmon (show 2*s ≤ 2*t by linarith)
          · rw [ite_eq_right ht]
            exact ((quotaPrefixMass_bounds hH k (b+1) (2*s)).2).trans
              (le_add_of_nonneg_right (quotaPrefixMass_bounds hH (k+1) b (2*t-1)).1)
        · rw [ite_eq_right hs,ite_eq_right (fun ht => hs (hst.trans ht))]
          have Hmon := ih (k+1+b) (by omega) (k+1) b rfl
          exact add_le_add le_rfl (Hmon (show 2*s-1 ≤ 2*t-1 by linarith))

/-- Normalized cut weights; a zero total produces zero without
requiring a choice of conditional distribution. -/
noncomputable def quotaPrefixCDF (H : ℚ⟦X⟧) (k b : ℕ) (s : ℚ) : ℚ :=
  quotaPrefixMass H k b s / quotaWeight H k b

theorem quotaPrefixCDF_recursion {H : ℚ⟦X⟧} {k b : ℕ} (s : ℚ)
    (hH : CoeffNN H) (h : 0 < quotaWeight H (k+1) (b+1)) :
    let p := quotaWeight H k (b+1)/quotaWeight H (k+1) (b+1)
    quotaPrefixCDF H (k+1) (b+1) s =
      if s ≤ 1/2 then p*quotaPrefixCDF H k (b+1) (2*s)
      else p+(1-p)*quotaPrefixCDF H (k+1) b (2*s-1) := by
  dsimp only
  unfold quotaPrefixCDF
  rw [quotaPrefixMass]
  split <;> rename_i hs
  · by_cases hz : quotaWeight H k (b+1)=0
    · have hM : quotaPrefixMass H k (b+1) (2*s)=0 := by
        have HH := quotaPrefixMass_bounds hH k (b+1) (2*s)
        linarith
      simp [hz,hM]
    · field_simp
  · by_cases hz : quotaWeight H (k+1) b=0
    · have hM : quotaPrefixMass H (k+1) b (2*s-1)=0 := by
        have HH := quotaPrefixMass_bounds hH (k+1) b (2*s-1)
        linarith
      simp [hz,hM]
    · have he := quotaWeight_split H k b
      rw [show 1-quotaWeight H k (b+1)/quotaWeight H (k+1) (b+1) =
          quotaWeight H (k+1) b/quotaWeight H (k+1) (b+1) by field_simp; linarith]
      field_simp

#print axioms quotaPrefixMass_bounds
#print axioms quotaPrefixCDF_recursion

end HTTrees.ForestAnalytic
