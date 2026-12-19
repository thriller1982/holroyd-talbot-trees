module

public import HTTrees.ForestSmooth

@[expose] public section

namespace HTTrees.ForestAnalytic

def branchEta : ℚ := (1-2*(1/3)*rho)*(1-rho)/(1+rho)^2

def branchC (g d : ℚ) : ℚ :=
  (4-(1/3)*rho)*d + branchEta*(g-1)*(g-d) - (1/3)*(g+1)

theorem branchEta_pos : 0 < branchEta := by norm_num [branchEta,rho]

theorem branch_quadratic_bound (g : ℚ) :
    g*(1+1/3+branchEta-branchEta*g) ≤ (1+1/3+branchEta)^2/(4*branchEta) := by
  have hp : 0 < 4*branchEta := by have H := branchEta_pos; positivity
  apply (le_div_iff₀ hp).mpr
  nlinarith [sq_nonneg (2*branchEta*g-(1+1/3+branchEta))]

theorem branchC_upper (g d : ℚ) (hd : 0 ≤ d) (hdg : d ≤ g) :
    g - branchC g d < 5 := by
  let L : ℚ := 1+1/3+branchEta-branchEta*g
  let K : ℚ := 1+1/3-4+(1/3)*rho
  have hk : K ≤ 0 := by norm_num [K,rho]
  have HE : g-branchC g d = 1/3 + (g-d)*L + d*K := by
    unfold branchC L K
    ring
  have hD : d*K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hk
  have H := branch_quadratic_bound g
  have hc : (1/3 : ℚ) + (1+1/3+branchEta)^2/(4*branchEta) < 5 := by
    norm_num [branchEta,rho]
  rw [HE]
  by_cases hL : 0 ≤ L
  · have H' := mul_le_mul_of_nonneg_right (show g-d ≤ g by linarith) hL
    change g*L ≤ _ at H
    linarith
  · have H' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hdg) (le_of_not_ge hL)
    linarith

/-- The two scalar inequalities ensuring the last no-direct-leaf
contribution has nonnegative smoothed coefficients. -/
theorem branchC_bounds (g d : ℕ) (hg : 1 ≤ g) (hd : d ≤ g) :
    ((g : ℚ) - branchC g d)*rho ≤ 3 ∧ -branchC g d*rho ≤ 2 := by
  have H := branchC_upper (g : ℚ) (d : ℚ) (by positivity) (by exact_mod_cast hd)
  have he : (0 : ℚ) < rho := by norm_num [rho]
  have h₁ := mul_le_mul_of_nonneg_right H.le he.le
  refine ⟨?_,?_⟩
  · norm_num [rho] at h₁ ⊢
    linarith
  · by_cases hg' : 2 ≤ g
    · have hG : (2 : ℚ) ≤ g := by exact_mod_cast hg'
      have h₂ := mul_le_mul_of_nonneg_right hG he.le
      norm_num [rho] at h₁ h₂ ⊢
      linarith
    · have hg₁ : g = 1 := by omega
      subst g
      have hD : d = 0 ∨ d = 1 := by omega
      rcases hD with rfl | rfl <;> norm_num [branchC,rho,branchEta]

open PowerSeries
open scoped PowerSeries

private theorem smoothNN_affine {a b : ℚ} (ha : 0 < a) (hb : b*rho ≤ a) :
    SmoothNN ((C a : ℚ⟦X⟧) - C b*X) := by
  have hr : 0 < rho := by norm_num [rho]
  have hb' : b/a ≤ 1/rho := by
    apply (div_le_div_iff₀ ha hr).mpr
    simpa using hb
  have HE : (C a : ℚ⟦X⟧) - C b*X = C a*(1-C (b/a)*X) := by
    rw [mul_sub,mul_one,← mul_assoc,← map_mul,mul_div_cancel₀ _ ha.ne']
  rw [HE]
  exact (coeffNN_C ha.le).mul_smooth (smoothNN_one_sub_CX hb')

/-- Final smoothed positivity after the no-direct-leaf arm estimates
have supplied the coefficient comparison Q ≥ R. -/
theorem no_direct_leaf_final (g d : ℕ) (hg : 1 ≤ g) (hd : d ≤ g)
    (B Q R : ℚ⟦X⟧) (hB : CoeffNN B) (hR : CoeffNN R) (hQR : CoeffNN (Q-R)) :
    SmoothNN (X*B*(C 2*Q + (1-C (g : ℚ)*X)*(Q-R) + C (branchC g d)*X*Q)) := by
  have H := branchC_bounds g d hg hd
  let c := branchC g d
  have H₁ : SmoothNN ((C 2 : ℚ⟦X⟧) - C (-c)*X) :=
    smoothNN_affine (by norm_num) H.2
  have H₂ : SmoothNN ((C 3 : ℚ⟦X⟧)-C ((g : ℚ)-c)*X) :=
    smoothNN_affine (by norm_num) H.1
  apply (coeffNN_X.mul hB).mul_smooth
  have HE : C 2*Q + (1-C (g : ℚ)*X)*(Q-R) + C c*X*Q =
      ((C 2 : ℚ⟦X⟧)-C (-c)*X)*R + (C 3-C ((g : ℚ)-c)*X)*(Q-R) := by
    simp only [map_sub,map_neg,map_ofNat]
    ring
  change SmoothNN (C 2*Q + (1-C (g : ℚ)*X)*(Q-R) + C c*X*Q)
  rw [HE]
  exact (H₁.mul_coeffNN hR).add (H₂.mul_coeffNN hQR)

#print axioms no_direct_leaf_final
#print axioms branchC_bounds

end HTTrees.ForestAnalytic
