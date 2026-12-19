module

public import HTTrees.ForestArmAssembly

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- Scalar positivity in the case of one direct leaf and a larger star. -/
theorem one_direct_leaf_tail (g d : ℕ) (hg : 1 ≤ g) (hgd : g ≤ d+2)
    (P Q R : ℚ⟦X⟧) (hP : P = (1-X)*Q+X*R) (hQ : CoeffNN Q)
    (hR : CoeffNN R) (hQR : CoeffNN (Q-R)) :
    SmoothNN ((1-X)*(Q-R)+C ((g : ℚ)-1)*X*R+
      (2*P-C (g : ℚ)*C (1/3)*X*P-C (1/3)*X*(1-X)*Q+
        (C 4-C (1/3)*X)*C (d : ℚ)*X*Q)) := by
  let beta : ℚ := 2*(1-rho)/rho
  let sigma : ℚ := beta+(4-(1/3)*rho)*(d : ℚ)-(1/3)*((g : ℚ)+1)
  have he := parent_branch_comparison P Q R hP hQ hR hQR
  have hb : 0 ≤ beta := by norm_num [beta,rho]
  have hs : 0 ≤ sigma := by
    have H : (g : ℚ) ≤ (d : ℚ)+2 := by exact_mod_cast hgd
    dsimp [sigma,beta]
    norm_num [rho]
    linarith [Nat.cast_nonneg (α := ℚ) d]
  have hw : SmoothNN (1-X : ℚ⟦X⟧) := by
    simpa only [map_one,one_mul] using smoothNN_one_sub_CX (c := 1) (by norm_num [rho])
  have hg₁ : 0 ≤ (g : ℚ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast hg)
  have ht₁ := (hw.mul_coeffNN hQR).add
    (((coeffNN_C hg₁).mul coeffNN_X).mul hR).smooth
  have H :
    2*P-C (g : ℚ)*C (1/3)*X*P-C (1/3)*X*(1-X)*Q+
        (C 4-C (1/3)*X)*C (d : ℚ)*X*Q =
      C 2*(P-C (1-rho)*Q) + C (g : ℚ)*C (1/3)*X*(Q-P)
      +C (1/3)*X^2*Q + C (d : ℚ)*C (1/3)*X*(C rho-X)*Q
      +(C sigma*X+C beta*(C rho-X))*Q := by
    have hbeta : beta*rho = 2*(1-rho) := by norm_num [beta,rho]
    have Hβ := congrArg (C (R := ℚ)) hbeta
    dsimp [sigma] at *
    simp only [map_mul,map_add,map_sub,map_one,map_ofNat] at Hβ ⊢
    linear_combination -Q*Hβ
  rw [H]
  have ht₂ := (coeffNN_C (c := 2) (by norm_num)).mul_smooth he.2
  have ht₃ := ((((coeffNN_C (c := (g : ℚ)) (Nat.cast_nonneg _)).mul (coeffNN_C (c := 1/3) (by norm_num))).mul
    coeffNN_X).mul he.1).smooth
  have ht₄ := (((coeffNN_C (c := 1/3) (by norm_num)).mul (coeffNN_X.pow 2)).mul hQ).smooth
  have ht₅ := ((((coeffNN_C (c := (d : ℚ)) (Nat.cast_nonneg _)).mul (coeffNN_C (c := 1/3) (by norm_num))).mul
    coeffNN_X).mul_smooth smoothNN_rho_sub_X).mul_coeffNN hQ
  have ht₆ := (((coeffNN_C hs).mul coeffNN_X).smooth.add
    ((coeffNN_C hb).mul_smooth smoothNN_rho_sub_X)).mul_coeffNN hQ
  exact ht₁.add ((((ht₂.add ht₃).add ht₄).add ht₅).add ht₆)

/-- The one-direct-leaf case after the graph gives its series
factorization and the aggregate lower bound on the stars. -/
theorem one_direct_leaf_assemble (nA n h : ℚ) (g d : ℕ)
    (hg : 1 ≤ g) (hgd : g ≤ d+2) (A P Q R : ℚ⟦X⟧)
    (hAP : nA+n=h-1) (hBQ : (d : ℚ)+n=h-(g : ℚ)-2)
    (hA : CoeffNN A) (hPN : CoeffNN P) (hQ : CoeffNN Q) (hR : CoeffNN R)
    (hP : P=(1-X)*Q+X*R) (hQR : CoeffNN (Q-R))
    (hEP : SmoothNN (differentialE n P)) (hEQ : SmoothNN (differentialE n Q))
    (hArms : SmoothNN (differentialE nA A-(A-geom 1^(d+1)) -
        ((C ((g : ℚ)+2)*X-C (g : ℚ)*C (1/3)*X^2)*geom 1^(d+1)))) :
    SmoothNN (differentialE h (A*P+X*geom 1^d*Q)) := by
  let B := geom 1^(d+1)
  let U := geom 1^d
  let S := (C ((g : ℚ)+2)*X-C (g : ℚ)*C (1/3)*X^2)*B
  have Hinv : (1-X : ℚ⟦X⟧)*geom 1 = 1 := q_mul_geom
  have hU : (1-X)*B = U := by
    dsimp [B,U]
    rw [pow_succ',← mul_assoc,Hinv,one_mul]
  have hEU : differentialE (d : ℚ) U =
      (C 4-C (1/3)*X)*C (d : ℚ)*X*B := by
    rw [show U=geom 1^d from rfl, differentialE_geom_pow,show B=geom 1^(d+1) from rfl,pow_succ]
    ring
  have HP : differentialE h (A*P) = differentialE nA A*P+A*differentialE n P-A*P := by
    have e := differentialE_product nA n A P
    rw [hAP] at e
    simpa only [show h-1+1=h by ring,e,map_one,one_mul] using differentialE_change_index (h-1) 1 (A*P)
  have HQ : differentialE h (X*(U*Q)) =
      X*(differentialE (d : ℚ) U*Q+U*differentialE n Q)+
        (1+C (1-(g : ℚ))*X-C (1/3)*X^2)*(U*Q) := by
    have e := differentialE_product ((d : ℚ)) n U Q
    rw [hBQ] at e
    have e' := differentialE_product ((g : ℚ)+2) (h-(g : ℚ)-2) X (U*Q)
    rw [show (g : ℚ)+2+(h-g-2)=h by ring,e] at e'
    rw [e',differentialE,derivative_X,mul_one,differentialPoly]
    simp only [map_add,map_sub,map_ofNat,map_one]
    ring
  change SmoothNN (differentialE h (A*P+X*U*Q))
  rw [differentialE_add,HP,mul_assoc X U Q,HQ,hEU]
  have HX : differentialE nA A*P+A*differentialE n P-A*P +
        (X*((C 4-C (1/3)*X)*C (d : ℚ)*X*B*Q+U*differentialE n Q) +
          (1+C (1-(g : ℚ))*X-C (1/3)*X^2)*(U*Q)) =
      (differentialE nA A-(A-B)-S)*P + A*differentialE n P + (X*U)*differentialE n Q +
      X*B*((1-X)*(Q-R)+C ((g : ℚ)-1)*X*R+
        (2*P-C (g : ℚ)*C (1/3)*X*P-C (1/3)*X*(1-X)*Q+
          (C 4-C (1/3)*X)*C (d : ℚ)*X*Q)) := by
    dsimp [S]
    rw [← hU]
    simp only [map_add,map_sub,map_ofNat,map_one]
    linear_combination B*(C (g : ℚ)*X-1)*hP
  rw [HX]
  have hBU : CoeffNN U := (coeffNN_geom (by decide : 0 ≤ (1 : ℚ))).pow d
  have hBB : CoeffNN B := (coeffNN_geom (by decide : 0 ≤ (1 : ℚ))).pow (d+1)
  exact (((hArms.mul_coeffNN hPN).add (hA.mul_smooth hEP)).add
    ((coeffNN_X.mul hBU).mul_smooth hEQ)).add
    ((coeffNN_X.mul hBB).mul_smooth (one_direct_leaf_tail g d hg hgd P Q R hP hQ hR hQR))

#print axioms one_direct_leaf_assemble

end HTTrees.ForestAnalytic
