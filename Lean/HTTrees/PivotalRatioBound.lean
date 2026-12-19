module

public import HTTrees.PivotalRatio

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

noncomputable def pivotalGeom : ℚ⟦X⟧ := (1-momentX)⁻¹

theorem pivotalGeom_mul : pivotalGeom*(1-momentX)=1 :=
  PowerSeries.inv_mul_cancel _ (by simp [momentX])

theorem pivotalGeom_rec : pivotalGeom=1+momentX*pivotalGeom := by
  have H := pivotalGeom_mul
  rw [mul_sub,mul_one,mul_comm pivotalGeom] at H
  exact eq_add_of_sub_eq H

theorem pivotalGeom_coeff_zero : coeff 0 pivotalGeom=1 := by
  rw [pivotalGeom_rec,map_add]
  simp [momentX,mul_assoc,coeff_zero_X_mul]

theorem phi_le_pivotalGeom {H : ℚ⟦X⟧} (hH : CoeffNN H) {k M : ℕ} (hm : 2*k≤M) :
    phi k M H≤phi k M (pivotalGeom*H) := by
  induction k generalizing M with
  | zero =>
    have H0 : constantCoeff pivotalGeom=1 := by
      rw [← coeff_zero_eq_constantCoeff,pivotalGeom_coeff_zero]
    simp [phi,H0]
  | succ k ih =>
    have Hmom := phi_momentX_pow_mul (k:=k) (M:=M-2) 1 (by omega) (pivotalGeom*H)
    rw [pow_one,show M-2+2=M by omega] at Hmom
    have Hrewrite : pivotalGeom*H = H+momentX*(pivotalGeom*H) := by
      conv_lhs => rw [pivotalGeom_rec,add_mul,one_mul]
      ring
    rw [Hrewrite,phi_add,Hmom]
    exact le_add_of_nonneg_right ((phi_nonneg _ _ hH).trans (ih (by omega)))

noncomputable def pivotalUpper : ℚ⟦X⟧ := X^2*pivotalGeom
noncomputable def pivotalFour : ℚ⟦X⟧ := C 4*X^3-C 3*X^4

theorem pivotalUpper_sub_four :
    pivotalUpper-pivotalFour=X^2*((1-X)*pivotalRatio) := by
  have H : X^2-pivotalFour*(1-momentX)=X^2*((1-X)*pivotalNumerator) := by
    norm_num [pivotalFour,pivotalNumerator,pivotalNumeratorCoeff,momentCubic,momentX]
    have H4 : (C (4 : ℚ) : ℚ⟦X⟧)=C 3+1 := by
      rw [show (4 : ℚ)=3+1 by norm_num,map_add,map_one]
    rw [H4]
    ring
  unfold pivotalUpper pivotalRatio pivotalGeom
  calc
    _ = (X^2-pivotalFour*(1-momentX))*(1-momentX)⁻¹ := by
      rw [sub_mul,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [momentX]),mul_one]
    _ = _ := by rw [H]; ring

theorem pivotalUpper_phi_bound_two {H : ℚ⟦X⟧} (hH : CoeffNN H) {r : ℕ} (hr : 2≤r) :
    phi r (2*r-1) (X^2*H) ≤ phi r (2*r-1) (pivotalUpper*H) := by
  have H1 := phi_X_pow_mul (r-2) (2*r-3) 2 H
  have H2 := phi_X_pow_mul (r-2) (2*r-3) 2 (pivotalGeom*H)
  rw [Nat.sub_add_cancel hr,show 2*r-3+2=2*r-1 by omega] at H1 H2
  rw [H1,pivotalUpper,mul_assoc,H2]
  exact phi_le_pivotalGeom hH (by omega)

theorem pivotalUpper_phi_bound_four {H : ℚ⟦X⟧} (hH : CoeffNN H) {r : ℕ} (hr : 2≤r) :
    phi r (2*r-1) (pivotalFour*H) ≤ phi r (2*r-1) (pivotalUpper*H) := by
  apply sub_nonneg.mp
  rw [← phi_sub,← sub_mul,pivotalUpper_sub_four]
  have Hr := phi_X_pow_mul (r-2) (2*r-3) 2 ((1-X)*(pivotalRatio*H))
  rw [Nat.sub_add_cancel hr,show 2*r-3+2=2*r-1 by omega] at Hr
  rw [mul_assoc,mul_assoc,Hr,← show 2*r-4+1=2*r-3 by omega,
    phi_pascal (by omega : r-2 ≤ 2*r-4),mul_comm pivotalRatio,
    show 2*r-4=2*(r-2) by omega]
  exact pivotalRatio_average hH _

theorem forest_pivotalUpper_eq_momentL {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) {r : ℕ} (hr : 1≤r) :
    phi r (2*r-1) (pivotalUpper*forestH G D (2*r)) =
      momentL G D r ((1-X)*pivotalUpper) := by
  rw [momentL_eq_phi,mul_assoc]
  have H := phi_pascal (k:=r) (M:=2*r-1) (show r≤2*r-1 by omega)
    (pivotalUpper*forestH G D (2*r))
  rw [show 2*r-1+1=2*r by omega] at H
  exact H.symm

theorem forest_pivotalUpper_max_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r : ℕ}
    (hm : IsAdmissible G D (2*r)) (hr : 2≤r) :
    max (phi r (2*r-1) (X^2*forestH G D (2*r)))
      (phi r (2*r-1) (pivotalFour*forestH G D (2*r))) ≤
        momentL G D r ((1-X)*pivotalUpper) := by
  rw [← forest_pivotalUpper_eq_momentL G D (by omega)]
  exact max_le (pivotalUpper_phi_bound_two (coeffNN_forestH hG hm) hr)
    (pivotalUpper_phi_bound_four (coeffNN_forestH hG hm) hr)

#print axioms pivotalUpper_phi_bound_four
#print axioms forest_pivotalUpper_max_bound

end HTTrees.ForestAnalytic
