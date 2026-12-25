module

public import HTTrees.ForestSmooth

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

noncomputable def ratio : ℚ⟦X⟧ := X * geom 1

theorem coeffNN_ratio : CoeffNN ratio := coeffNN_X.mul (coeffNN_geom (by decide))

theorem derivative_ratio : derivative ratio = geom 1 ^ 2 := by
  have H : (1-X : ℚ⟦X⟧)*geom 1^2 = geom 1 := by
    have H₀ : (1-X : ℚ⟦X⟧)*geom 1 = 1 := by simpa using one_sub_CX_mul_geom 1
    rw [pow_two,← mul_assoc,H₀,one_mul]
  rw [ratio,Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_X,derivative_geom_one,mul_one]
  linear_combination -H

private theorem coeffNN_coeff_pos_mul_X_pow (c : ℚ) (hc : 0 ≤ c) (k : ℕ) :
    CoeffNN ((C c : ℚ⟦X⟧)*X^k) :=
  (coeffNN_C hc).mul (coeffNN_X.pow k)

/-- Algebraic step of the first local tree reduction, after its
independence-series decomposition and coefficient comparison. -/
theorem local_double_leaf (h : ℚ) (P Q : ℚ⟦X⟧)
    (hP : SmoothNN (differentialE (h-1) P)) (hQ : SmoothNN (differentialE (h-3) Q))
    (hQnn : CoeffNN Q) (hcomp : CoeffNN (Q+C 2*ratio*Q-P)) :
    SmoothNN (differentialE h (P+ratio*Q)) := by
  have Hinv : (1-X : ℚ⟦X⟧)*geom 1 = 1 := by simpa using one_sub_CX_mul_geom 1
  have H₂ : (1-X : ℚ⟦X⟧)*geom 1^2 = geom 1 := by
    rw [pow_two,← mul_assoc,Hinv,one_mul]
  have HE : differentialE h (P+ratio*Q) =
      differentialE (h-1) P + ratio*differentialE (h-3) Q +
        (Q+C 2*ratio*Q-P) + (C (11/3)*X^2*geom 1^2)*Q := by
    unfold differentialE
    rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_ratio]
    simp only [map_sub,map_one]
    rw [show (C (11/3) : ℚ⟦X⟧) = C 4-C (1/3) by rw [← map_sub]; norm_num]
    unfold differentialPoly ratio
    simp only [map_ofNat]
    linear_combination Q * Hinv + (Q*(1+4*X)) * H₂
  rw [HE]
  refine (((hP.add (coeffNN_ratio.mul_smooth hQ)).add hcomp.smooth).add ?_)
  exact (((coeffNN_coeff_pos_mul_X_pow (11/3) (by norm_num) 2).mul
    ((coeffNN_geom (c := 1) (by decide)).pow 2)).mul hQnn).smooth

/-- Exact differential identity in the second local reduction. -/
theorem local_single_leaf_identity (h : ℚ) (P Q R : ℚ⟦X⟧)
    (hP : P = Q+X*R) :
    differentialE h (P+X*Q) =
      differentialE (h-1) P + X*differentialE (h-2) Q +
        X*(Q-R) - C (1/3)*X^2*Q := by
  unfold differentialE
  simp only [map_add,Derivation.leibniz,smul_eq_mul,derivative_X,mul_one,map_sub,map_one]
  unfold differentialPoly
  simp only [map_ofNat]
  linear_combination -hP

/-- Algebra for the case where the stripped branch dominates R/(1-t). -/
theorem local_single_leaf_strong (Q R : ℚ⟦X⟧)
    (hQ : CoeffNN Q) (hR : CoeffNN R) (hQR : CoeffNN (Q-R*geom 1)) :
    SmoothNN (X*(Q-R) - C (1/3)*X^2*Q) := by
  have HH₀ := (smoothNN_one_sub_CX (c := 1) (by norm_num [rho])).mul_coeffNN hQR
  have HH : SmoothNN ((1-X)* (Q-R*geom 1)) := by simpa only [map_one,one_mul] using HH₀
  have EE : (1-X)* (Q-R*geom 1) = Q-R-X*Q := by
    have H : (1-X : ℚ⟦X⟧)*geom 1 = 1 := by simpa using one_sub_CX_mul_geom 1
    rw [mul_sub,mul_left_comm (1-X) R, H,mul_one,sub_mul,one_mul]
    ring
  rw [EE] at HH
  have HE : X*(Q-R) - C (1/3)*X^2*Q = X*(Q-R-X*Q) + (C (2/3)*X^2)*Q := by
    have H := (C (R := ℚ)).map_sub 1 (1/3)
    rw [map_one,show (1-(1/3) : ℚ) = 2/3 by norm_num] at H
    rw [H]
    ring
  rw [HE]
  exact (coeffNN_X.mul_smooth HH).add
    (((coeffNN_coeff_pos_mul_X_pow (2/3) (by norm_num) 2).mul hQ).smooth)

/-- The weaker comparison Q ≥ (1+t)R also suffices for the
second local reduction. -/
theorem local_single_leaf_weak (Q R : ℚ⟦X⟧)
    (hR : CoeffNN R) (hQR : CoeffNN (Q-(1+X)*R)) :
    SmoothNN (X*(Q-R)-C (1/3)*X^2*Q) := by
  let A : ℚ⟦X⟧ := 1-C (1/3)*X
  let B : ℚ⟦X⟧ := 1-C (1/2)*X
  have hA : SmoothNN A := smoothNN_one_sub_CX (by norm_num [rho])
  have hB : SmoothNN B := smoothNN_one_sub_CX (by norm_num [rho])
  have H : X*(Q-R)-C (1/3)*X^2*Q =
      X*(A*(Q-(1+X)*R)) + ((C (2/3) * X^2)*R)*B := by
    have H₁ : (C (2/3) : ℚ⟦X⟧) = 1-C (1/3) := by
      have hh := (C (R := ℚ)).map_sub 1 (1/3)
      rwa [map_one,show (1-(1/3) : ℚ) = 2/3 by norm_num] at hh
    have H₂ : (C (2/3) : ℚ⟦X⟧)*C (1/2) = C (1/3) := by rw [← map_mul]; norm_num
    dsimp [A,B]
    linear_combination -(X^2*R)*H₁ + (X^3*R)*H₂
  rw [H]
  exact (coeffNN_X.mul_smooth (hA.mul_coeffNN hQR)).add
    (((coeffNN_coeff_pos_mul_X_pow (2/3) (by norm_num) 2).mul hR).mul_smooth hB)

theorem local_single_leaf (h : ℚ) (P Q R : ℚ⟦X⟧)
    (hP : P = Q+X*R) (hEP : SmoothNN (differentialE (h-1) P))
    (hEQ : SmoothNN (differentialE (h-2) Q))
    (hQ : CoeffNN Q) (hR : CoeffNN R)
    (hcomp : CoeffNN (Q-R*geom 1) ∨ CoeffNN (Q-(1+X)*R)) :
    SmoothNN (differentialE h (P+X*Q)) := by
  rw [local_single_leaf_identity h P Q R hP,add_sub_assoc]
  refine (hEP.add (coeffNN_X.mul_smooth hEQ)).add ?_
  rcases hcomp with h | h
  · exact local_single_leaf_strong Q R hQ hR h
  · exact local_single_leaf_weak Q R hR h

/-- The two small polynomial base cases for the differential inequality. -/
theorem differentialE_edge : SmoothNN (differentialE 1 (1+X)) := by
  have H : differentialE 1 (1+X) = (C 2*X)*(1-C (1/6)*X) := by
    simp only [differentialE,map_one,map_add,Derivation.map_one_eq_zero,derivative_X,zero_add,mul_one,one_mul]
    unfold differentialPoly
    have hc : (C 2 : ℚ⟦X⟧)*C (1/6) = C (1/3) := by rw [← map_mul]; norm_num
    simp only [map_ofNat] at hc ⊢
    linear_combination X^2*hc
  rw [H]
  exact ((coeffNN_C (by norm_num)).mul coeffNN_X).mul_smooth
    (smoothNN_one_sub_CX (by norm_num [rho]))

theorem differentialE_pathFour : SmoothNN (differentialE 2 (1+C 2*X)) := by
  have hc : derivative (C 2 : ℚ⟦X⟧) = 0 := MvPowerSeries.pderiv_C
  have H : differentialE 2 (1+C 2*X) = (C 2*X)*(1-C (1/3)*X) := by
    simp only [differentialE,map_add,Derivation.map_one_eq_zero,Derivation.leibniz,smul_eq_mul,hc,
      derivative_X,mul_one,mul_zero,add_zero,zero_add]
    unfold differentialPoly
    simp only [map_ofNat]
    ring
  rw [H]
  exact ((coeffNN_C (by norm_num)).mul coeffNN_X).mul_smooth
    (smoothNN_one_sub_CX (by norm_num [rho]))

#print axioms differentialE_edge
#print axioms differentialE_pathFour
#print axioms local_single_leaf
#print axioms local_single_leaf_weak
#print axioms derivative_ratio
#print axioms local_double_leaf
#print axioms local_single_leaf_identity
#print axioms local_single_leaf_strong

end HTTrees.ForestAnalytic
