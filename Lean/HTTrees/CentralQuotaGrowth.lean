module

public import HTTrees.ForestE3
public import HTTrees.ForestMomentDual
public import HTTrees.QuotaPrefixMass

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

private theorem smoothing_split :
    smoothing = 1+C (1/rho)*X*smoothing := by
  have H := one_sub_CX_mul_geom (1/rho)
  change (1-C (1/rho)*X)*smoothing=1 at H
  rw [sub_mul,one_mul] at H
  exact eq_add_of_sub_eq H

private theorem differential_smoothing_split (h : ℚ) (H : ℚ⟦X⟧) :
    differentialE h H*smoothing = derivative H -
      (C h*H-C (3+1/rho)*(X*derivative H))*smoothing -
      (C (1/3)*X^2*derivative H)*smoothing := by
  have HH := congrArg (fun P => derivative H*P) smoothing_split
  rw [mul_add,mul_one] at HH
  rw [differentialE,differentialPoly,map_add]
  linear_combination HH

private theorem centralCoeff_term (h : ℚ) (H : ℚ⟦X⟧) (i : ℕ) :
    coeff i (C h*H-C (3+1/rho)*(X*derivative H)) =
      (h-(3+1/rho)*(i : ℚ))*coeff i H := by
  rw [map_sub,coeff_C_mul,coeff_C_mul,coeff_X_mul_forest_derivative]
  ring

/-- The nonnegative smoothed differential coefficients imply
the product-growth recurrence used in the central cost estimate. -/
theorem centralCoeff_growth {H : ℚ⟦X⟧} (hH : CoeffNN H) {h : ℚ}
    (hE : SmoothNN (differentialE h H)) (i : ℕ) :
    max (h-5*(i : ℚ)) 0*coeff i H ≤ ((i : ℚ)+1)*coeff (i+1) H := by
  by_cases hi : 5*(i : ℚ) ≤ h
  · rw [max_eq_left (sub_nonneg.mpr hi)]
    let P := C h*H-C (3+1/rho)*(X*derivative H)
    have hP (j : ℕ) (hj : j ≤ i) : 0≤coeff j P := by
      have Hj : (j : ℚ) ≤  i := by exact_mod_cast hj
      rw [centralCoeff_term]
      apply mul_nonneg _ (hH j)
      norm_num [rho]
      have Hj0 : 0≤(j : ℚ) := by positivity
      linarith
    have hc : coeff i P≤coeff i (P*smoothing) := by
      rw [coeff_mul]
      have H' : (i,0)∈Finset.antidiagonal i := by simp
      have H0 : coeff 0 smoothing=1 := by simp [smoothing,geom]
      rw [← mul_one (coeff i P),← H0]
      apply Finset.single_le_sum (f:=fun p : ℕ × ℕ => coeff p.1 P*coeff p.2 smoothing) _ H'
      intro p hp
      exact mul_nonneg (hP p.1 (by have HE := Finset.mem_antidiagonal.mp hp; omega))
        (coeffNN_geom (by norm_num [rho]) p.2)
    have hD : CoeffNN (derivative H) := by
      intro j
      rw [coeff_forest_derivative]
      exact mul_nonneg (hH _) (by positivity)
    have hN : CoeffNN ((C (1/3)*X^2*derivative H)*smoothing) :=
      (((coeffNN_C (by norm_num)).mul (coeffNN_X.pow 2)).mul hD).mul
        (coeffNN_geom (by norm_num [rho]))
    have HE := hE i
    change 0 ≤ coeff i (differentialE h H*smoothing) at HE
    rw [differential_smoothing_split,map_sub,map_sub,coeff_forest_derivative] at HE
    have Hl : (h-5*(i : ℚ))*coeff i H≤coeff i P := by
      rw [centralCoeff_term]
      apply mul_le_mul_of_nonneg_right _ (hH i)
      norm_num [rho]
      have hi0 : 0≤(i : ℚ) := by positivity
      linarith
    linarith [hN i]
  · rw [max_eq_right (by linarith),zero_mul]
    exact mul_nonneg (by positivity) (hH _)

noncomputable def centralGrowth (h : ℚ) (i : ℕ) : ℚ :=
  ∏ j ∈ Finset.range i, max (h-5*(j : ℚ)) 0 / ((j : ℚ)+1)

theorem centralGrowth_le_coeff {H : ℚ⟦X⟧} (hH : CoeffNN H) {h c : ℚ}
    (hE : SmoothNN (differentialE h H)) (hc : c≤h) (h0 : 1≤coeff 0 H) (i : ℕ) :
    centralGrowth c i ≤ coeff i H := by
  induction i with
  | zero => simpa [centralGrowth] using h0
  | succ i ih =>
    rw [centralGrowth,Finset.prod_range_succ,← centralGrowth]
    have hd : 0 < (i : ℚ)+1 := by positivity
    have hA : 0≤max (c-5*(i : ℚ)) 0 / ((i : ℚ)+1) := by positivity
    have hB : max (c-5*(i : ℚ)) 0 ≤ max (h-5*(i : ℚ)) 0 :=
      max_le_max (sub_le_sub_right hc _) le_rfl
    apply (mul_le_mul_iff_left₀ hd).mp
    calc
      _ = centralGrowth c i*max (c-5*(i : ℚ)) 0 := by field_simp
      _ ≤ coeff i H*max (c-5*(i : ℚ)) 0 := mul_le_mul_of_nonneg_right ih (le_max_right _ _)
      _ ≤ coeff i H*max (h-5*(i : ℚ)) 0 := mul_le_mul_of_nonneg_left hB (hH i)
      _ ≤ _ := by simpa only [mul_comm] using centralCoeff_growth hH hE i

/-- Lower bound obtained by applying the coefficient recurrence termwise
to any quota weight of the smoothly positive forest series. -/
theorem centralGrowth_quota_bound {H : ℚ⟦X⟧} (hH : CoeffNN H) {h c : ℚ}
    (hE : SmoothNN (differentialE h H)) (hc : c≤h) (h0 : 1≤coeff 0 H) (k b : ℕ) :
    (∑ i ∈ Finset.range (k+1), centralGrowth c i * (((k+b-i).choose (k-i) : ℕ) : ℚ)) ≤
      quotaWeight H k b := by
  unfold quotaWeight phi
  exact Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_right (centralGrowth_le_coeff hH hE hc h0 i) (by positivity))

#print axioms centralCoeff_growth
#print axioms centralGrowth_quota_bound

end HTTrees.ForestAnalytic
