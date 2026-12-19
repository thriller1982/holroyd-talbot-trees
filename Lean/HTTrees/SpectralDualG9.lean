module

public import HTTrees.SpectralDualFormulas
public import HTTrees.SpectralGraphReverse

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

theorem spectral_moment_tz_nonneg {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ r) :
    0 ≤ spectralMomentT r j ∧ 0 ≤ spectralMomentZ r j := by
  constructor
  · unfold spectralMomentT spectralMomentU
    positivity
  · by_cases he : j=r
    · subst j; simp [spectralMomentZ,spectralMomentT,spectralMomentU]
    have R : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
    have U : (1:ℚ)/r ≤ spectralMomentU r j := by
      unfold spectralMomentU
      apply div_le_div_of_nonneg_right _ R.le
      exact_mod_cast (show 1 ≤ r-j by omega)
    unfold spectralMomentZ
    exact mul_nonneg (by unfold spectralMomentT spectralMomentU; positivity)
      (div_nonneg (sub_nonneg.mpr U) (by linarith))

theorem spectral_g9_plus {r : ℕ} (hr : 2 ≤ r) (H : ℚ⟦X⟧) (eta₀ eta : ℚ) (heta : eta₀ ≤ eta)
    (hH : SmoothNN (differentialE ((2+eta)*r) H)) (hC : CoeffNN H)
    {F : ℚ→ℚ} (hm : Monotone F) (hF : ∀ j  ≤  r, 0  ≤  F (spectralMomentU r j)) :
    ∑ j∈Finset.range (r+1), coeff j H*spectralMomentCount r j*
      spectralDplus eta₀ (spectralMomentU r j) (1/(r:ℚ)) F ≤ 0 := by
  let w := spectralDualW r F
  have B := spectral_positive_dual H ((2+eta)*r) hH hm hF
  change 0  ≤  ∑ j∈Finset.range (r+1), ((j:ℚ)*w (j-1)+(3*(j:ℚ)-(2+eta)*r)*w j-
        (j:ℚ)/3*w (j+1))*coeff j H at B
  have R : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  refine le_trans (Finset.sum_le_sum (g:=fun j=>coeff j H*spectralMomentCount r j*
    spectralDplus eta (spectralMomentU r j) (1/(r:ℚ)) F) ?_) ?_
  · intro j hj
    have HJ := Finset.mem_range.mp hj
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hC _) (by unfold spectralMomentCount; positivity))
    have L := mul_nonneg (sub_nonneg.mpr heta) (mul_nonneg (spectral_moment_tz_nonneg hr
      (by omega : j ≤ r)).1 (hF j (by omega)))
    unfold spectralDplus spectralMomentT at *
    nlinarith only [L]
  · apply nonpos_of_mul_nonpos_right _ R
    conv_lhs => rw [mul_comm]
    rw [Finset.sum_mul]
    have E (j : ℕ) (hj : j∈Finset.range (r+1)) :
        coeff j H*spectralMomentCount r j*spectralDplus eta (spectralMomentU r j) (1/(r:ℚ)) F*r =
          -(((j:ℚ)*w (j-1)+(3*(j:ℚ)-(2+eta)*r)*w j-(j:ℚ)/3*w (j+1))*coeff j H) := by
      have Q := spectralDplus_transpose hr (by have := Finset.mem_range.mp hj; omega : j ≤ r) eta F
      change -((j:ℚ)*w (j-1)+(3*(j:ℚ)-(2+eta)*r)*w j-(j:ℚ)/3*w (j+1)) = _ at Q
      have T := congrArg (·*coeff j H) Q
      linarith only [T]
    rw [Finset.sum_congr rfl E,Finset.sum_neg_distrib]
    exact neg_nonpos.mpr B

theorem spectral_g9_minus {r : ℕ} (hr : 62 ≤ r) (H : ℚ⟦X⟧) (eta eta₁ w₀ : ℚ) (heta : eta ≤ eta₁)
    (hw : 0 ≤ w₀) {R₁ R₂ : ℚ⟦X⟧} (h₁ : CoeffNN R₁) (h₂ : CoeffNN R₂) (hC : CoeffNN H)
    (hH : (C ((2+eta)*r)+C ((4*eta-2)*r)*X)*H-(1-X^2)*derivative H=R₁+(1-X)*R₂) :
    ∑ j∈Finset.range (r+1), coeff j H*spectralMomentCount r j*
      spectralDminus eta₁ (spectralMomentU r j) (1/(r:ℚ)) (spectralNegativeTest w₀) ≤ 0 := by
  let F := spectralNegativeTest w₀
  let w := spectralDualW r F
  have B := spectral_negative_dual hr H ((2+eta)*r) ((4*eta-2)*r) w₀ hw h₁ h₂ hH
  change 0 ≤ ∑ j∈Finset.range (r+1), (((2+eta)*r)*w j-(j:ℚ)*w (j-1)+
    ((4*eta-2)*r+(j:ℚ))*w (j+1))*coeff j H at B
  have R : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  refine le_trans (Finset.sum_le_sum (g:=fun j=>coeff j H*spectralMomentCount r j*
    spectralDminus eta (spectralMomentU r j) (1/(r:ℚ)) F) ?_) ?_
  · intro j hj
    have HJ := Finset.mem_range.mp hj
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hC _) (by unfold spectralMomentCount; positivity))
    have h := spectral_moment_tz_nonneg (by omega : 2 ≤ r) (by omega : j ≤ r)
    have p (u : ℚ) : 0 ≤ F u := by unfold F spectralNegativeTest; positivity
    have L := mul_nonneg (sub_nonneg.mpr heta) (mul_nonneg h.1 (p (spectralMomentU r j)))
    have T := mul_nonneg (sub_nonneg.mpr heta) (mul_nonneg h.2 (p (spectralMomentU r j-1/(r:ℚ))))
    change spectralDminus eta₁ (spectralMomentU r j) (1/(r:ℚ)) F ≤ spectralDminus eta (spectralMomentU r j) (1/(r:ℚ)) F
    unfold spectralDminus spectralMomentZ at *
    unfold spectralMomentT at *
    nlinarith only [L,T]
  · apply nonpos_of_mul_nonpos_right _ R
    conv_lhs => rw [mul_comm]
    rw [Finset.sum_mul]
    have E (j : ℕ) (hj : j∈Finset.range (r+1)) :
        coeff j H*spectralMomentCount r j*spectralDminus eta (spectralMomentU r j) (1/(r:ℚ)) F*r =
          -((((2+eta)*r)*w j-(j:ℚ)*w (j-1)+((4*eta-2)*r+(j:ℚ))*w (j+1))*coeff j H) := by
      have Q := spectralDminus_transpose (by omega : 2 ≤ r)
        (by have := Finset.mem_range.mp hj; omega : j ≤ r) eta F
      change -(((2+eta)*r)*w j-(j:ℚ)*w (j-1)+((4*eta-2)*r+(j:ℚ))*w (j+1)) = _ at Q
      have T := congrArg (·*coeff j H) Q
      linarith only [T]
    rw [Finset.sum_congr rfl E,Finset.sum_neg_distrib]
    exact neg_nonpos.mpr B

#print axioms spectral_g9_plus
#print axioms spectral_g9_minus
end HTTrees.ForestAnalytic
