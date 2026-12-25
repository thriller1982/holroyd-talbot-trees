module

public import HTTrees.ForestArmPair
public import HTTrees.ForestStarDifferential

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

private theorem geom_X_add_one : (geom 1 : ℚ⟦X⟧) = 1+X*geom 1 :=
  one_add_ratio_eq_geom.symm

inductive ArmKind where
  | star (n : ℕ)
  | path4
  deriving DecidableEq

noncomputable def ArmKind.R : ArmKind → ℚ⟦X⟧
  | .star n => geom 1^n
  | .path4 => 1+X

noncomputable def ArmKind.P (k : ArmKind) : ℚ⟦X⟧ := k.R+X

def ArmKind.rIndex : ArmKind → ℚ
  | .star n => n
  | .path4 => 1

def ArmKind.large : ArmKind → ℚ
  | .star (n+1) => 1
  | _ => 0

noncomputable def ArmKind.U (k : ArmKind) : ℚ⟦X⟧ := differentialE (k.rIndex+1) k.P-X

theorem ArmKind.coeffNN_R (k : ArmKind) : CoeffNN k.R := by
  cases k with
  | star n => exact (coeffNN_geom (by decide : 0 ≤ (1 : ℚ))).pow n
  | path4 => exact coeffNN_one.add coeffNN_X

theorem ArmKind.coeffNN_P (k : ArmKind) : CoeffNN k.P :=
  k.coeffNN_R.add coeffNN_X

theorem two_leaf_star_factor :
    CoeffNN (differentialE 2 (geom 1+X)-(C 4*X-C (1/3)*X^2)*geom 1) := by
  have H := differentialE_star_factor_identity 1
  simp only [Nat.cast_one,pow_one,map_one,one_mul] at H
  rw [show (1+1 : ℚ)=2 by norm_num] at H
  rw [H]
  have HE :
    (C 4-C (1/3)*X)*X*geom 1*geom 1-(geom 1-1)+(C 2-1)*X-C (1/3)*X^2 -
      (C 4*X-C (1/3)*X^2)*geom 1 =
        C (8/3)*X^2*geom 1^2+X^3*geom 1^2+C (1/3)*X^3*geom 1 := by
    have hc : (C 3 : ℚ⟦X⟧)-C (1/3) = C (8/3) := by rw [← map_sub]; norm_num
    simp only [map_ofNat] at hc ⊢
    linear_combination (4*X*geom 1+X^2*geom 1+C (1/3)*X^2-1-X)*geom_X_add_one + (X^2*geom 1^2)*hc
  rw [HE]
  have hG := coeffNN_geom (by decide : 0 ≤ (1 : ℚ))
  exact ((((coeffNN_C (by norm_num)).mul (coeffNN_X.pow 2)).mul (hG.pow 2)).add
    ((coeffNN_X.pow 3).mul (hG.pow 2))).add
      (((coeffNN_C (by norm_num)).mul (coeffNN_X.pow 3)).mul hG)

theorem star_factor_nontrivial {n : ℕ} (hn : 1 ≤ n) :
    CoeffNN (differentialE ((n : ℚ)+1) (geom 1^n+X) -
      (C 4*X-C (1/3)*X^2)*geom 1^n) := by
  by_cases he : n=1
  · subst n
    simpa [show (1+1 : ℚ)=2 by norm_num] using two_leaf_star_factor
  · exact star_factor_large n (by omega)

private theorem differentialE_edge_value :
    differentialE 1 (1+X) = 2*X-C (1/3)*X^2 := by
  simp [differentialE,differentialPoly,map_ofNat]
  ring

private theorem differentialE_path_value :
    differentialE 2 (1+2*X) = 2*X-2*C (1/3)*X^2 := by
  have d2 : derivative (2 : ℚ⟦X⟧) = 0 := by
    simpa only [map_ofNat,derivative] using (MvPowerSeries.pderiv_C (R := ℚ) (i := ()) (r := 2))
  simp [differentialE,differentialPoly,Derivation.leibniz,d2,smul_eq_mul,map_ofNat]
  ring

/-- All star arms supply the same base-strength term; large stars
have the additional coefficientwise strength used in the paper. -/
theorem star_arm_base (n : ℕ) :
    CoeffNN ((ArmKind.star n).U - (X-C (1/3)*X^2)*(ArmKind.star n).R) := by
  cases n with
  | zero =>
    simp only [ArmKind.U,ArmKind.rIndex,ArmKind.P,ArmKind.R,pow_zero,Nat.cast_zero,zero_add,
      differentialE_edge_value,mul_one]
    rw [show (2 : ℚ⟦X⟧)*X-C (1/3)*X^2-X-(X-C (1/3)*X^2) = 0 by ring]
    exact coeffNN_zero
  | succ n =>
    let k := n+1
    have H := star_factor_nontrivial (n := k) (by omega)
    have hG := coeffNN_geom (by decide : 0 ≤ (1 : ℚ))
    have hr := coeffNN_geom_pow_sub_one k
    have H' : CoeffNN (3*X*geom 1^k-X) := by
      have hh : (3*X*geom 1^k-X : ℚ⟦X⟧) =
          2*X*geom 1^k+X*(geom 1^k-1) := by ring
      rw [hh]
      exact (((coeffNN_C (c := 2) (by norm_num)).mul coeffNN_X).mul (hG.pow k) |>.add
        (coeffNN_X.mul hr))
    change CoeffNN (differentialE ((k : ℚ)+1) (geom 1^k+X)-X -
      (X-C (1/3)*X^2)*geom 1^k)
    convert H.add H' using 1
    simp only [map_ofNat]
    ring

private theorem strong_weight_geom :
    CoeffNN ((C 4-C (1/3)*X)*geom 1-C (4-(1/3)*rho)) := by
  have H : (C 4-C (1/3)*X)*geom 1-C (4-(1/3)*rho) =
      C ((1/3)*rho)+C (11/3)*X*geom 1 := by
    have Hc : (C 4 : ℚ⟦X⟧)-C (1/3)=C (11/3) := by rw [← map_sub]; norm_num
    rw [map_sub, map_mul]
    linear_combination C 4*geom_X_add_one + X*geom 1*Hc
  rw [H]
  exact ((coeffNN_C (by norm_num [rho])).add
    (((coeffNN_C (by norm_num)).mul coeffNN_X).mul (coeffNN_geom (by decide))))

theorem star_arm_R_strength (n : ℕ) :
    CoeffNN (X*differentialE (ArmKind.star n).rIndex (ArmKind.star n).R -
      C ((4-(1/3)*rho)*(ArmKind.star n).large)*X^2*(ArmKind.star n).R) := by
  cases n with
  | zero => simp [ArmKind.rIndex,ArmKind.R,ArmKind.large,differentialE,coeffNN_zero]
  | succ n =>
    let k := n+1
    let c : ℚ := 4-(1/3)*rho
    change CoeffNN (X*differentialE (k : ℚ) (geom 1^k)-C (c*1)*X^2*geom 1^k)
    rw [differentialE_geom_pow,mul_one]
    have H : X*(C (k : ℚ)*(C 4-C (1/3)*X)*X*geom 1*geom 1^k)-C c*X^2*geom 1^k =
      X^2*geom 1^k*(C (k : ℚ)*((C 4-C (1/3)*X)*geom 1-C c)+C ((k : ℚ)-1)*C c) := by
      simp only [map_sub,map_one]
      ring
    rw [H]
    exact ((coeffNN_X.pow 2).mul ((coeffNN_geom (by decide : 0 ≤ (1 : ℚ))).pow k)).mul
      (((coeffNN_C (by positivity)).mul strong_weight_geom).add
        ((coeffNN_C (by dsimp [k]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) n])).mul
          (coeffNN_C (by norm_num [c,rho]))))

/-- Per-arm estimate feeding the first sum of the no-direct-leaf proof. -/
theorem arm_direct_term (k : ArmKind) (P Q : ℚ⟦X⟧)
    (hP : CoeffNN P) (hQ : CoeffNN Q) (hQP : CoeffNN (Q-P)) :
    SmoothNN (k.U*P+X*differentialE k.rIndex k.R*Q -
      ((X-C (1/3)*X^2)*k.R*P+C ((4-(1/3)*rho)*k.large)*X^2*k.R*Q)) := by
  cases k with
  | star n =>
    have H₁ := (star_arm_base n).mul hP
    have H₂ := (star_arm_R_strength n).mul hQ
    convert (H₁.add H₂).smooth using 1
    ring
  | path4 =>
    have H₁ := differentialE_edge_value
    have H₂ := differentialE_path_value
    simp only [ArmKind.U,ArmKind.rIndex,ArmKind.P,ArmKind.R,ArmKind.large,mul_zero,
      map_zero,zero_mul,add_zero]
    rw [show (1+X+X : ℚ⟦X⟧)=1+2*X by ring,show (1+1 : ℚ)=2 by norm_num,H₁,H₂]
    have H : (2*X-2*C (1/3)*X^2-X)*P+X*(2*X-C (1/3)*X^2)*Q -
        (X-C (1/3)*X^2)*(1+X)*P =
      X^2*((1-C (1/3))*P + (2-C (1/3)*X)*(Q-P)) := by ring
    rw [H]
    have hp' : CoeffNN ((1-C (1/3))*P) := by
      have hh := (C (R := ℚ)).map_sub 1 (1/3)
      rw [map_one] at hh
      rw [← hh]
      exact (coeffNN_C (by norm_num)).mul hP
    have hw : SmoothNN ((2 : ℚ⟦X⟧)-C (1/3)*X) := by
      have hh : (2 : ℚ⟦X⟧)-C (1/3)*X = C 2*(1-C (1/6)*X) := by
        rw [mul_sub,mul_one,← mul_assoc,← map_mul]; norm_num [map_ofNat]
      rw [hh]
      exact (coeffNN_C (by norm_num)).mul_smooth (smoothNN_one_sub_CX (by norm_num [rho]))
    exact (coeffNN_X.pow 2).mul_smooth (hp'.smooth.add (hw.mul_coeffNN hQP))

/-- The uniform lower bound on E(P_i)-t used in the pair interactions. -/
theorem ArmKind.interaction_base (k : ArmKind) :
    SmoothNN (k.U-C pairLambda*X*k.R) := by
  cases k with
  | star n =>
    have H := star_arm_base n
    have H' : (ArmKind.star n).U-C pairLambda*X*(ArmKind.star n).R =
        ((ArmKind.star n).U-(X-C (1/3)*X^2)*(ArmKind.star n).R) +
          ((X*C (1-(1/3)*rho-pairLambda)+C (1/3)*X*(C rho-X))*(ArmKind.star n).R) := by
      simp only [map_sub,map_mul,map_one]
      ring
    rw [H']
    refine H.smooth.add ((?_ : SmoothNN (X*C (1-(1/3)*rho-pairLambda)+
      C (1/3)*X*(C rho-X))).mul_coeffNN (ArmKind.star n).coeffNN_R)
    exact ((coeffNN_X.mul (coeffNN_C (by norm_num [pairLambda,rho]))).smooth).add
      (((coeffNN_C (by norm_num)).mul coeffNN_X).mul_smooth smoothNN_rho_sub_X)
  | path4 =>
    simp only [ArmKind.U,ArmKind.rIndex,ArmKind.P,ArmKind.R]
    rw [show (1+1 : ℚ) = 2 by norm_num, show (1+X+X : ℚ⟦X⟧) = 1+2*X by ring,
      differentialE_path_value]
    have H : 2*X-2*C (1/3)*X^2-X-C pairLambda*X*(1+X) =
        C (2*(1/3)+pairLambda)*X*(C rho-X) := by
      have hh : (C (2*(1/3)+pairLambda) : ℚ⟦X⟧)*C rho = C (1-pairLambda) := by
        rw [← map_mul]
        norm_num [pairLambda,rho]
      simp only [map_sub,map_add,map_mul,map_ofNat,map_one] at hh ⊢
      linear_combination -X*hh
    rw [H]
    exact ((coeffNN_C (by norm_num [pairLambda,rho])).mul coeffNN_X).mul_smooth
      smoothNN_rho_sub_X

#print axioms ArmKind.interaction_base
#print axioms arm_direct_term

end HTTrees.ForestAnalytic
