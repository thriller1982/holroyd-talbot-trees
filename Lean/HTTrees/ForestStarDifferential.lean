module

public import HTTrees.ForestNormalized

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem differentialE_geom_pow (n : ℕ) :
    differentialE (n : ℚ) (geom 1^n) =
      C (n : ℚ)*(C 4-C (1/3)*X)*X*geom 1*(geom 1^n) := by
  induction n with
  | zero => simp [differentialE]
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ,differentialE_product,ih,differentialE_geom_one,map_add,map_one]
    ring

private theorem geom_X_add_one : (geom 1 : ℚ⟦X⟧) = 1+X*geom 1 :=
  one_add_ratio_eq_geom.symm

theorem coeffNN_geom_pow_sub_one (n : ℕ) : CoeffNN ((geom 1)^n - 1) := by
  induction n with
  | zero => simpa using coeffNN_zero
  | succ n ih =>
    have H : (geom 1)^(n+1)-1 = ((geom 1)^n-1)+X*((geom 1)^n)*(geom 1) := by
      rw [pow_succ]
      linear_combination ((geom 1)^n)*geom_X_add_one
    rw [H]
    exact ih.add ((coeffNN_X.mul ((coeffNN_geom (by decide : 0 ≤ (1 : ℚ))).pow n)).mul
      (coeffNN_geom (by decide)))

/-- A sharp telescoping bound for the deficit of a geometric power. -/
theorem coeffNN_geom_pow_telescope (n : ℕ) :
    CoeffNN (C (n : ℚ)*X*(geom 1)^n - ((geom 1)^n-1)) := by
  induction n with
  | zero => simpa using coeffNN_zero
  | succ n ih =>
    have H : C ((n+1 : ℕ) : ℚ)*X*(geom 1)^(n+1) - ((geom 1)^(n+1)-1) =
        (C (n : ℚ)*X*(geom 1)^n - ((geom 1)^n-1))*geom 1 +
          X*geom 1*((geom 1)^n-1) := by
      rw [Nat.cast_succ,map_add,map_one,pow_succ]
      linear_combination -geom_X_add_one
    rw [H]
    exact (ih.mul (coeffNN_geom (by decide))).add
      ((coeffNN_X.mul (coeffNN_geom (by decide))).mul (coeffNN_geom_pow_sub_one n))

theorem differentialE_star_factor_identity (n : ℕ) :
    differentialE ((n : ℚ)+1) ((geom 1)^n+X) =
      C (n : ℚ)*(C 4-C (1/3)*X)*X*geom 1*(geom 1)^n
        - ((geom 1)^n-1) + (C 2-C (n : ℚ))*X-C (1/3)*X^2 := by
  rw [differentialE_add,differentialE_change_index,differentialE_geom_pow]
  simp only [map_one,one_mul]
  unfold differentialE differentialPoly
  rw [derivative_X,mul_one,map_add,map_one]
  simp only [map_ofNat]
  ring

/-- The nontrivial star factor estimate in §2 for at least three leaves. -/
theorem star_factor_large (n : ℕ) (hn : 2 ≤ n) :
    CoeffNN (differentialE ((n : ℚ)+1) ((geom 1)^n+X) -
      (C 4*X-C (1/3)*X^2)*(geom 1)^n) := by
  let R := (geom 1)^n
  have hn' : 2 ≤ (n : ℚ) := by exact_mod_cast hn
  have hR : CoeffNN R := (coeffNN_geom (by decide : 0 ≤ (1 : ℚ))).pow n
  have hG := coeffNN_geom (by decide : 0 ≤ (1 : ℚ))
  have hA := coeffNN_geom_pow_sub_one n
  have hB := coeffNN_geom_pow_telescope n
  rw [differentialE_star_factor_identity]
  have HE :
    C (n : ℚ)*(C 4-C (1/3)*X)*X*geom 1*R
      -(R-1)+(C 2-C (n : ℚ))*X-C (1/3)*X^2 -(C 4*X-C (1/3)*X^2)*R =
      (C (n : ℚ)*X*R-(R-1)) + (C (2*(n : ℚ)-2)*X)*R
        +(C ((n : ℚ)-2)*X)*(R-1)
        + (C (n : ℚ)*C (11/3)*X^2)*(geom 1*R) + C (1/3)*X^2*(R-1) := by
    have H : (C 4 : ℚ⟦X⟧)-C (1/3) = C (11/3) := by rw [← map_sub]; norm_num
    simp only [map_sub,map_mul,map_ofNat] at H ⊢
    linear_combination (C (n : ℚ)*4*X*R)*geom_X_add_one +
      (C (n : ℚ)*X^2*geom 1*R)*H
  change CoeffNN (_ - (C 4*X-C (1/3)*X^2)*R)
  rw [HE]
  refine (((hB.add (((coeffNN_C ?_).mul coeffNN_X).mul hR)).add
    (((coeffNN_C ?_).mul coeffNN_X).mul hA)).add ?_).add ?_
  · linarith
  · linarith
  · exact (((coeffNN_C (by positivity)).mul (coeffNN_C (by norm_num))).mul
      (coeffNN_X.pow 2)).mul (hG.mul hR)
  · exact ((coeffNN_C (by norm_num)).mul (coeffNN_X.pow 2)).mul hA

private theorem star_weight_nonnegative :
    CoeffNN ((C 4-C (1/3)*X)*geom 1) := by
  have H : (C 4-C (1/3)*X)*geom 1 =
      C 4+C (11/3)*X*geom 1 := by
    have hc : (C 4 : ℚ⟦X⟧) - C (1/3) = C (11/3) := by rw [← map_sub]; norm_num
    linear_combination C 4*geom_X_add_one + X*geom 1*hc
  rw [H]
  exact (coeffNN_C (by norm_num)).add
    (((coeffNN_C (by norm_num)).mul coeffNN_X).mul (coeffNN_geom (by decide)))

theorem differentialE_two_leaf_star : CoeffNN (differentialE 2 (geom 1+X)) := by
  have H := differentialE_star_factor_identity 1
  simp only [Nat.cast_one,pow_one,map_one,one_mul] at H
  rw [show (1+1 : ℚ) = 2 by norm_num] at H
  rw [H]
  have HE :
    (C 4-C (1/3)*X)*X*geom 1*geom 1 -(geom 1-1)+(C 2-1)*X-C (1/3)*X^2 =
      C 4*X + C (8/3)*X^2*geom 1 + C (1/3)*X^2*(geom 1-1) +
        C (11/3)*X^2*geom 1^2 := by
    have hc₁ : (C 3 : ℚ⟦X⟧)-C (1/3)=C (8/3) := by rw [← map_sub]; norm_num
    have hc₂ : (C 4 : ℚ⟦X⟧)-C (1/3)=C (11/3) := by rw [← map_sub]; norm_num
    simp only [map_ofNat] at hc₁ hc₂ ⊢
    linear_combination (4*X*geom 1+4*X-1-X)*geom_X_add_one +
      (X^2*geom 1)*hc₁ + (X^2*geom 1^2)*hc₂
  rw [HE]
  have hG := coeffNN_geom (by decide : 0 ≤ (1 : ℚ))
  exact ((((coeffNN_C (by norm_num)).mul coeffNN_X).add
      (((coeffNN_C (by norm_num)).mul (coeffNN_X.pow 2)).mul hG)).add
      (((coeffNN_C (by norm_num)).mul (coeffNN_X.pow 2)).mul (by simpa only [pow_one] using coeffNN_geom_pow_sub_one 1))).add
    (((coeffNN_C (by norm_num)).mul (coeffNN_X.pow 2)).mul (hG.pow 2))

theorem differentialE_star_arbitrary (n : ℕ) :
    SmoothNN (differentialE ((n : ℚ)+1) ((geom 1)^n+X)) := by
  cases n with
  | zero => simpa using differentialE_edge
  | succ n =>
    cases n with
    | zero => simpa [show (1+1 : ℚ) = 2 by norm_num] using differentialE_two_leaf_star.smooth
    | succ k =>
      have hn : 2 ≤ k+1+1 := by omega
      have H := star_factor_large (k+1+1) hn
      have HH : CoeffNN ((C 4*X-C (1/3)*X^2)*geom 1^(k+1+1)) := by
        have he : (C 4*X-C (1/3)*X^2)*geom 1^(k+1+1) =
            X*((C 4-C (1/3)*X)*geom 1)*geom 1^(k+1) := by rw [pow_succ]; ring
        rw [he]
        exact (coeffNN_X.mul star_weight_nonnegative).mul
          ((coeffNN_geom (by decide : 0 ≤ (1 : ℚ))).pow _)
      have H' := H.add HH
      rw [sub_add_cancel] at H'
      exact H'.smooth

#print axioms differentialE_star_arbitrary
#print axioms differentialE_geom_pow
#print axioms star_factor_large

end HTTrees.ForestAnalytic
