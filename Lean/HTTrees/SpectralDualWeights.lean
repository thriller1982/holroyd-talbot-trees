module

public import HTTrees.SpectralBinomialMoments
public import HTTrees.SpectralWeightedPositivity

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries

def spectralDualW (r : ℕ) (F : ℚ→ℚ) (j : ℕ) : ℚ :=
  spectralMomentCount r j*spectralMomentT r j*F (spectralMomentU r j)

def spectralNegativeTest (w u : ℚ) : ℚ := w*((3/2)/(1+u))^20

theorem spectralDualW_zero (r : ℕ) (F : ℚ→ℚ) {j : ℕ} (hj : r ≤ j) :
    spectralDualW r F j=0 := by
  simp [spectralDualW,spectralMomentT,spectralMomentU,Nat.sub_eq_zero_of_le hj]

theorem spectral_moment_t_half (r j : ℕ) :
    spectralMomentT r j ≤ 1/2 := by
  let u := spectralMomentU r j
  have u0 : 0 ≤ u := by dsimp [u,spectralMomentU]; positivity
  have u1 : u ≤ 1 := by
    by_cases h : r=0
    · simp [u,spectralMomentU,h]
    have p : (0:ℚ)<r := by exact_mod_cast Nat.pos_of_ne_zero h
    apply (div_le_iff₀ p).mpr
    simp only [one_mul]
    exact_mod_cast (Nat.sub_le r j)
  apply (div_le_iff₀ (show 0<1+u by linarith)).mpr
  linarith

theorem spectralDualW_succ_identity {r j : ℕ} (h : j<r) (F : ℚ→ℚ) :
    spectralDualW r F (j+1)=
      (spectralMomentCount r j*spectralMomentT r j)*
      spectralMomentT r (j+1)*F (spectralMomentU r (j+1)) := by
  unfold spectralDualW
  rw [spectral_moment_ct h,spectralMomentCount]
  rw [show 2*r-(j+1)=2*r-1-j by omega,show r-(j+1)=r-1-j by omega]

theorem spectralDualW_nonneg {r j : ℕ} {F : ℚ→ℚ} (h : 0 ≤ F (spectralMomentU r j)) :
    0 ≤ spectralDualW r F j := by
  unfold spectralDualW
  exact mul_nonneg (mul_nonneg (by unfold spectralMomentCount; positivity) (by unfold spectralMomentT spectralMomentU; positivity)) h

theorem spectralDualW_smooth_ratio {r j : ℕ} (h : j<r) {F : ℚ→ℚ} (hF : Monotone F)
    (h0 : 0 ≤ F (spectralMomentU r (j+1))) :
    spectralDualW r F (j+1) ≤ rho*spectralDualW r F j := by
  let C := spectralMomentCount r j*spectralMomentT r j
  have C0 : 0 ≤ C := by dsimp [C,spectralMomentCount,spectralMomentT,spectralMomentU]; positivity
  have E : spectralMomentU r (j+1) ≤ spectralMomentU r j := by
    unfold spectralMomentU
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show r-(j+1) ≤ r-j by omega)
  rw [spectralDualW_succ_identity h,spectralDualW]
  change C*spectralMomentT r (j+1)*F (spectralMomentU r (j+1)) ≤ rho*(C*F (spectralMomentU r j))
  rw [mul_assoc, mul_left_comm rho]
  apply mul_le_mul_of_nonneg_left _ C0
  exact mul_le_mul ((spectral_moment_t_half _ _).trans (by norm_num [rho])) (hF E) h0 (by norm_num [rho])

theorem spectralDualW_reverse_ratio {r j : ℕ} (hr : 62 ≤ r) (h : j<r) (w : ℚ) (hw : 0 ≤ w) :
    spectralDualW r (spectralNegativeTest w) (j+1) ≤ spectralDualW r (spectralNegativeTest w) j := by
  let u := spectralMomentU r j
  let u' := spectralMomentU r (j+1)
  have p : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have d : u=u'+1/(r:ℚ) := by
    unfold u u' spectralMomentU
    rw [←add_div]
    congr 1
    exact_mod_cast (show r-j=r-(j+1)+1 by omega)
  have u0 : 0 ≤ u := by dsimp [u,spectralMomentU]; positivity
  have up : 0 ≤ u' := by dsimp [u',spectralMomentU]; positivity
  have t : 1/(r:ℚ) ≤ 1/62 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hr)
  have e : (3/2:ℚ)/(1+u') ≤ (1+1/62)*((3/2:ℚ)/(1+u)) := by
    have H := mul_nonneg (show (0:ℚ) ≤ 1/62 by norm_num) up
    have hp : (1:ℚ)+u>0 := by linarith
    have hp' : (1:ℚ)+u'>0 := by linarith
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hp' hp).mpr
    nlinarith only [H,d,t]
  have E := pow_le_pow_left₀ (show 0 ≤ (3/2:ℚ)/(1+u') by positivity) e 20
  rw [mul_pow] at E
  have c : (1/2:ℚ)*(1+1/62)^20 ≤ 1 := by norm_num
  have test : (1/2:ℚ)*spectralNegativeTest w u' ≤ spectralNegativeTest w u := by
    unfold spectralNegativeTest
    have H₁ := mul_le_mul_of_nonneg_left E (show 0 ≤ (1/2:ℚ)*w by positivity)
    have H₂ := mul_le_mul_of_nonneg_right c (show 0 ≤ w*((3/2:ℚ)/(1+u))^20 by positivity)
    nlinarith only [H₁,H₂]
  rw [spectralDualW_succ_identity h,spectralDualW]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold spectralMomentCount spectralMomentT spectralMomentU; positivity)
  change spectralMomentT r (j+1)*spectralNegativeTest w u' ≤ spectralNegativeTest w u
  exact (mul_le_mul_of_nonneg_right (spectral_moment_t_half _ _)
    (by unfold spectralNegativeTest; positivity)).trans test

#print axioms spectralDualW_reverse_ratio
end HTTrees.ForestAnalytic
