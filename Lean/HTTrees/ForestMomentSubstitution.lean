module

public import HTTrees.ForestMomentMixture
public import HTTrees.ForestNormalized
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- t as a formal power series in z. -/
noncomputable def toZ : ℚ⟦X⟧ := X*geom (-1)

theorem toZ_hasSubst : PowerSeries.HasSubst toZ := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  simp [toZ]

noncomputable def momentSubst : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := PowerSeries.substAlgHom toZ_hasSubst

theorem momentSubst_X : momentSubst X = toZ :=
  PowerSeries.substAlgHom_X toZ_hasSubst

theorem momentSubst_C (a : ℚ) : momentSubst (C a) = C a :=
  momentSubst.commutes a

theorem one_add_X_mul_geom_neg : (1+X : ℚ⟦X⟧)*geom (-1) = 1 := by
  have H := one_sub_CX_mul_geom (-1)
  simpa only [map_neg,map_one,neg_mul,one_mul,sub_neg_eq_add] using H

theorem toZ_cancel : (1+X : ℚ⟦X⟧)*toZ = X := by
  dsimp [toZ]
  rw [← mul_left_comm X,one_add_X_mul_geom_neg,mul_one]

theorem momentSubst_ratio : momentSubst ratio = X := by
  have H := congrArg momentSubst q_mul_ratio
  simp only [map_mul,map_sub,map_one,momentSubst_X] at H
  have H' := congrArg (fun Q : ℚ⟦X⟧ => (1+X)*Q) H
  rw [← mul_assoc, mul_sub,mul_one,toZ_cancel,add_sub_cancel_right,one_mul] at H'
  exact H'

theorem forestH_momentSubst {V : Type*} [DecidableEq V] (G : SimpleGraph V) (D : Finset V) (M : ℕ) :
    (1+X)^M * momentSubst (forestH G D M) = independenceSeries G D (X : ℚ⟦X⟧) := by
  have H : momentSubst (independenceSeries G D ratio) = independenceSeries G D (X : ℚ⟦X⟧) := by
    simp [independenceSeries,momentSubst_ratio]
  rw [forestH,scaleAt_nat,map_mul,map_pow,map_sub,map_one,momentSubst_X,H,
    ← mul_assoc,← mul_pow,mul_sub,mul_one,toZ_cancel,add_sub_cancel_right,one_pow,one_mul]

private theorem coeff_toZ_pow_eq_zero {j i : ℕ} (h : j < i) : coeff j (toZ^i) = 0 := by
  rw [toZ,mul_pow,coeff_X_pow_mul',ite_eq_right (not_le_of_gt h)]

theorem momentSubst_coeff_congr_prefix (k : ℕ) {H T : ℚ⟦X⟧}
    (h : ∀ i ≤ k, coeff i H = coeff i T) : coeff k (momentSubst H) = coeff k (momentSubst T) := by
  simp only [momentSubst,PowerSeries.coe_substAlgHom toZ_hasSubst]
  rw [PowerSeries.coeff_subst' toZ_hasSubst,PowerSeries.coeff_subst' toZ_hasSubst]
  apply finsum_congr
  intro i
  by_cases hi : i ≤ k
  · rw [h i hi]
  · rw [coeff_toZ_pow_eq_zero (by omega),smul_zero,smul_zero]

theorem phi_eq_subst_coeff {k M : ℕ} (hKM : k ≤ M) (H : ℚ⟦X⟧) :
    phi k M H = coeff k ((1+X)^M*momentSubst H) := by
  let T : ℚ⟦X⟧ := ∑ i ∈ Finset.range (k+1), C (coeff i H)*X^i
  have hT (i : ℕ) (hi : i ≤ k) : coeff i T = coeff i H := by
    have him : i ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    simp only [T,map_sum,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,him,ite_eq_left]
  have hSub : coeff k ((1+X)^M*momentSubst H) = coeff k ((1+X)^M*momentSubst T) := by
    rw [coeff_mul,coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have H := Finset.mem_antidiagonal.mp hp
    rw [momentSubst_coeff_congr_prefix p.2 (fun i hi => (hT i (by omega)).symm)]
  rw [hSub]
  simp only [T,map_sum,map_mul,map_pow,momentSubst_C,momentSubst_X,Finset.mul_sum]
  unfold phi
  symm
  apply Finset.sum_congr rfl
  intro i hi
  have hii := Finset.mem_range.mp hi
  have hM : i ≤ M := by omega
  have HH : ((1+X : ℚ⟦X⟧)^M)*toZ^i = X^i*(1+X)^(M-i) := by
    calc
      _ = ((1+X)^i*(1+X)^(M-i))*toZ^i := by rw [← pow_add,Nat.add_sub_of_le hM]
      _ = ((1+X)*toZ)^i*(1+X)^(M-i) := by rw [mul_pow]; ac_rfl
      _ = _ := by rw [toZ_cancel]
  rw [← mul_left_comm (C (coeff i H)),HH,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega)]
  have HP : coeff (k-i) ((1+X : ℚ⟦X⟧)^(M-i)) = ((M-i).choose (k-i) : ℚ) := by
    have H := Polynomial.coeff_one_add_X_pow ℚ (M-i) (k-i)
    rw [← Polynomial.coeff_coe] at H
    simpa using H
  rw [HP]

/-- At natural normalization the finite binomial transform evaluates
the original independence polynomial times a substituted test series. -/
theorem forest_phi_actual_coeff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (D : Finset V)
    {k M : ℕ} (hKM : k ≤ M) (F : ℚ⟦X⟧) :
    phi k M (forestH G D M*F) =
      coeff k (independenceSeries G D (X : ℚ⟦X⟧)*momentSubst F) := by
  rw [phi_eq_subst_coeff hKM,map_mul momentSubst,← mul_assoc,forestH_momentSubst]

#print axioms phi_eq_subst_coeff
#print axioms forest_phi_actual_coeff

end HTTrees.ForestAnalytic
