module

public import HTTrees.MiddleMomentBounds
public import HTTrees.ForestMomentSubstitution
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

/-- The manuscript's L_r functional, with formal substitution of t. -/
noncomputable def momentL (G : SimpleGraph V) (D : Finset V) (r : ℕ) :
    ℚ⟦X⟧ →ₗ[ℚ] ℚ :=
  (coeff r).comp ((LinearMap.mulLeft ℚ (independenceSeries G D (X : ℚ⟦X⟧))).comp
    momentSubst.toLinearMap)

theorem momentL_eq_phi {G : SimpleGraph V} (D : Finset V) (r : ℕ) (F : ℚ⟦X⟧) :
    momentL G D r F = phi r (2*r) (F*forestH G D (2*r)) := by
  rw [mul_comm F,← show ((2*r : ℕ) : ℤ) = (2*r : ℤ) by exact_mod_cast rfl]
  rw [forest_phi_actual_coeff G D (show r ≤ 2*r by omega)]
  rfl

theorem forest_first_moment {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r : ℕ}
    (hm : IsAdmissible G D (2*r)) (hD : 4*r ≤ D.card) (hr : 1 ≤ r) :
    momentL G D r X ≤ (38766/100000-(25/1000)/(r : ℚ))*momentL G D r 1 := by
  rw [momentL_eq_phi,momentL_eq_phi,one_mul]
  exact forest_first_middle_moment hG D hm hD hr

theorem forest_G_moment {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r : ℕ}
    (hm : IsAdmissible G D (2*r)) (hD : 4*r ≤ D.card) (hr : 1 ≤ r) :
    momentL G D r momentG ≤ (62503/100000-(28/100)/(r : ℚ))*momentL G D r X := by
  have H := forest_second_middle_moment hG D hm hD le_rfl hr false
  change phi r (2*r) (momentG*forestH G D (2*r)) ≤
    (62503/100000)*phi r (2*r) (X*1*forestH G D (2*r)) -
      (28/100)/(r : ℚ)*phi r (2*r) (X*forestH G D (2*r)) at H
  rw [momentL_eq_phi,momentL_eq_phi]
  simp only [mul_one] at H
  rw [sub_mul]
  exact H

theorem momentL_shift {G : SimpleGraph V} (D : Finset V) {r j : ℕ}
    (hj : j ≤ r) (P : ℚ⟦X⟧) :
    momentL G D r (momentX^j*P) = phi (r-j) (2*(r-j)) (P*forestH G D (2*r)) := by
  rw [momentL_eq_phi,mul_assoc]
  have H := phi_momentX_pow_mul (k:=r-j) (M:=2*(r-j)) j (by omega) (P*forestH G D (2*r))
  rwa [Nat.sub_add_cancel hj,show 2*(r-j)+2*j=2*r by omega] at H

theorem phi_X_pow_zero_of_lt {k M d : ℕ} (h : k < d) (P : ℚ⟦X⟧) :
    phi k M (X^d*P) = 0 := by
  unfold phi
  apply Finset.sum_eq_zero
  intro i hi
  rw [coeff_X_pow_mul',ite_eq_right (not_le_of_gt (show i < d by
    have H := Finset.mem_range.mp hi
    omega)),zero_mul]

theorem momentL_shifted_X_vanish {G : SimpleGraph V} (D : Finset V) {r j : ℕ}
    (hrj : r ≤ j) (P : ℚ⟦X⟧) :
    momentL G D r (momentX^j*(X*P)) = 0 := by
  rw [momentL_eq_phi,show (momentX^j*(X*P))*forestH G D (2*r) =
    X^(j+1)*((1-X)^j*P*forestH G D (2*r)) by rw [momentX,mul_pow,pow_succ]; ring]
  exact phi_X_pow_zero_of_lt (by omega) _

noncomputable def momentF : ℚ⟦X⟧ := momentG*(1-momentX)⁻¹

theorem momentF_mul_one_sub : momentF*(1-momentX) = momentG := by
  rw [momentF,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [momentX]),mul_one]

/-- Exact finite telescoping: no analytic convergence is involved. -/
theorem one_sub_momentX_pow_mul_F (d : ℕ) :
    (1-momentX^d)*momentF = ∑ j ∈ Finset.range d,momentX^j*momentG := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ,← ih,← momentF_mul_one_sub]
    ring

private theorem forest_F_summand {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V)
    {r : ℕ} (hm : IsAdmissible G D (2*r)) (hD : 4*r ≤ D.card) (hr : 1 ≤ r) (j : ℕ) :
    momentL G D r (momentX^j*momentG) ≤
      (81958/100000)*momentL G D r (momentX^j*(X*(1-momentX))) -
      (22/100)/(r : ℚ)*momentL G D r (momentX^j*X) := by
  by_cases hj : j < r
  · have H := forest_second_middle_moment hG D hm hD (k:=r-j) (Nat.sub_le ..) (by omega) true
    let S := forestH G D (2*r)
    change phi (r-j) (2*(r-j)) (momentG*S) ≤
      (81958/100000)*phi (r-j) (2*(r-j)) (X*(1-momentX)*S) -
        (22/100)/((r-j : ℕ) : ℚ)*phi (r-j) (2*(r-j)) (X*S) at H
    rw [momentL_shift D hj.le,momentL_shift D hj.le,momentL_shift D hj.le]
    have hn : 0 ≤ phi (r-j) (2*(r-j)) (X*S) :=
      phi_nonneg _ _ (coeffNN_X.mul (coeffNN_forestH hG hm))
    have hr' : (0 : ℚ) < ((r-j : ℕ) : ℚ) := by exact_mod_cast (show 0 < r-j by omega)
    have hle : (22/100 : ℚ)/(r : ℚ) ≤ (22/100)/((r-j : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) hr' (by exact_mod_cast Nat.sub_le r j)
    exact H.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hle hn) _)
  · have H := momentL_shifted_X_vanish (G:=G) D (by omega : r ≤ j)
    rw [show momentG = X*((2-X)*X) by unfold momentG; ring,H,
      momentL_shifted_X_vanish D (by omega : r ≤ j),
      show momentX^j*X = momentX^j*(X*1) by simp,H]
    simp

/-- All d terms of the manuscript's F bound, including the zero
tail beyond the middle rank. -/
theorem forest_F_moment {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V)
    {r : ℕ} (hm : IsAdmissible G D (2*r)) (hD : 4*r ≤ D.card) (hr : 1 ≤ r) (d : ℕ) :
    momentL G D r ((1-momentX^d)*momentF) ≤
      (81958/100000)*momentL G D r ((1-momentX^d)*X) -
      (22/100)/(r : ℚ)*(∑ j ∈ Finset.range d,momentL G D r (momentX^j*X)) := by
  have htel : (1-momentX^d)*X = ∑ j ∈ Finset.range d,momentX^j*(X*(1-momentX)) := by
    induction d with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ,← ih,pow_succ]; ring
  rw [one_sub_momentX_pow_mul_F,htel,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun j _ => forest_F_summand hG D hm hD hr j)

#print axioms forest_first_moment
#print axioms forest_G_moment
#print axioms forest_F_moment

end HTTrees.ForestAnalytic
