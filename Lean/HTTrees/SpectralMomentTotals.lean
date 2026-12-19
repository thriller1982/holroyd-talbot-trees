module

public import HTTrees.SpectralBinomialMoments
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped BigOperators PowerSeries

theorem spectral_moment_t_antitone (r : ℕ) : Antitone (spectralMomentT r) := by
  intro a b hab
  unfold spectralMomentT spectralMomentU
  have E : ((r-b:ℕ):ℚ)/(r:ℚ)  ≤  ((r-a:ℕ):ℚ)/r :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left hab r) (by positivity)
  have L : (0:ℚ)<1+((r-b:ℕ):ℚ)/r := by positivity
  have R : (0:ℚ)<1+((r-a:ℕ):ℚ)/r := by positivity
  apply (div_le_div_iff₀ L R).mpr
  nlinarith only [E]

theorem spectral_moment_b_ratio (H : ℚ⟦X⟧) (r : ℕ) (hr : 2 ≤ r)
    (hH : CoeffNN H) (hP : 0<phi (r-1) (2*r-1) H) (hP₀ : 0<phi r (2*r) H) :
    let a := phi (r-2) (2*r-2) H/phi (r-1) (2*r-1) H
    let b := phi r (2*r) H/phi (r-1) (2*r-1) H
    let v : ℚ := 1/(r:ℚ)
    0<a+v ∧ (1+v)/(a+v) ≤ b := by
  intro a b v
  let P := phi (r-1) (2*r-1) H
  let w (j : ℕ) := coeff j H*spectralMomentCount r j/P
  have h0 (j : ℕ) : 0 ≤ w j := by
    unfold w spectralMomentCount
    exact div_nonneg (mul_nonneg (hH _) (by positivity)) hP.le
  have hb : 0<b := div_pos hP₀ hP
  apply spectral_b_lower (Finset.range (r+1)) w (spectralMomentT r) (spectralMomentZ r) a b v
    (fun j _=>h0 j) (by unfold v; positivity) hb (spectral_moment_t_antitone r)
  · unfold w
    simp only [div_mul_eq_mul_div₀,←Finset.sum_div]
    rw [spectral_moment_phi_first H r (by omega)]
    exact div_self hP.ne'
  · unfold w
    rw [←Finset.sum_div]
    rfl
  · unfold w
    simp only [div_mul_eq_mul_div₀,←Finset.sum_div]
    rw [spectral_moment_phi_second H r hr]
  · intro j hj
    have hjr : j ≤ r := by have := Finset.mem_range.mp hj; omega
    have hR : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
    have E : spectralMomentU r j=0∨v ≤ spectralMomentU r j := by
      by_cases h : j=r
      · subst j; left; simp [spectralMomentU]
      · right
        apply div_le_div_of_nonneg_right _ hR.le
        exact_mod_cast (show 1 ≤ r-j by omega)
    exact spectral_z_lower (by unfold spectralMomentU; positivity) (by unfold v; positivity) E
      ((div_lt_one hR).mpr (by exact_mod_cast (show 1<r by omega)))

#print axioms spectral_moment_b_ratio
end HTTrees
