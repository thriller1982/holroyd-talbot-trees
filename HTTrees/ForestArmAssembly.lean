module

public import HTTrees.ForestProductOrder
public import HTTrees.ForestLocalDifferential
public import HTTrees.ForestStarDifferential

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

private theorem coeffNN_sub_trans {P Q R : ℚ⟦X⟧}
    (h₁ : CoeffNN (R-Q)) (h₂ : CoeffNN (Q-P)) : CoeffNN (R-P) := by
  convert h₁.add h₂ using 1
  ring

private theorem smoothNN_sub_trans {P Q R : ℚ⟦X⟧}
    (h₁ : SmoothNN (R-Q)) (h₂ : SmoothNN (Q-P)) : SmoothNN (R-P) := by
  convert h₁.add h₂ using 1
  ring

/-- Deletion versus contraction for the branch still attached to the
parent: the lower comparison is in the smoothed order. -/
theorem parent_branch_comparison (P Q R : ℚ⟦X⟧)
    (hP : P = (1-X)*Q+X*R) (hQ : CoeffNN Q) (hR : CoeffNN R) (hQR : CoeffNN (Q-R)) :
    CoeffNN (Q-P) ∧ SmoothNN (P-C (1-rho)*Q) := by
  constructor
  · have H : Q-P = X*(Q-R) := by rw [hP]; ring
    rw [H]
    exact coeffNN_X.mul hQR
  · have H : P-C (1-rho)*Q = (C rho-X)*Q + X*R := by
      rw [hP,map_sub,map_one]
      ring
    rw [H]
    exact (smoothNN_rho_sub_X.mul_coeffNN hQ).add (coeffNN_X.mul hR).smooth

/-- Exact differential assembly for the branch with no direct leaf. -/
theorem no_direct_leaf_differential_identity
    (nA nB nP nQ h g : ℚ) (A B P Q : ℚ⟦X⟧)
    (hAP : nA+nP = h-1) (hBQ : nB+nQ = h-g-1) :
    differentialE h (A*P+X*B*Q) =
      (differentialE nA A-(A-B))*P + X*differentialE nB B*Q +
        B*((1+C (2-g)*X-C (1/3)*X^2)*Q-P) +
        A*differentialE nP P + X*B*differentialE nQ Q := by
  have H₁ : differentialE h (A*P) =
      differentialE nA A*P + A*differentialE nP P - A*P := by
    have H := differentialE_product nA nP A P
    rw [hAP] at H
    have H' := differentialE_change_index (h-1) 1 (A*P)
    rw [show h-1+1 = h by ring,map_one,one_mul,H] at H'
    exact H'
  have H₂ : differentialE h (X*(B*Q)) =
      X*(differentialE nB B*Q+B*differentialE nQ Q) +
        (1+C (2-g)*X-C (1/3)*X^2)*(B*Q) := by
    have H := differentialE_product nB nQ B Q
    rw [hBQ] at H
    have HE := differentialE_product (g+1) (h-g-1) X (B*Q)
    rw [show g+1+(h-g-1) = h by ring,H] at HE
    rw [HE,differentialE,derivative_X,mul_one,differentialPoly,map_add,map_one,map_sub]
    simp only [map_ofNat]
    ring
  rw [differentialE_add,H₁,mul_assoc X B Q,H₂]
  ring

/-- Combines the per-arm lower bounds (including interaction terms) with
the final parent-branch contribution. -/
theorem no_direct_leaf_assemble (nA nB nP nQ h : ℚ) (g d : ℕ)
    (hg : 1 ≤ g) (hd : d ≤ g) (A B P Q R : ℚ⟦X⟧)
    (hAP : nA+nP = h-1) (hBQ : nB+nQ = h-(g : ℚ)-1)
    (hA : CoeffNN A) (hB : CoeffNN B) (hQ : CoeffNN Q) (hR : CoeffNN R)
    (hP : P = (1-X)*Q+X*R) (hQR : CoeffNN (Q-R))
    (hEP : SmoothNN (differentialE nP P)) (hEQ : SmoothNN (differentialE nQ Q))
    (hArms : SmoothNN ((differentialE nA A-(A-B))*P+X*differentialE nB B*Q -
       (C (g : ℚ)*(X-C (1/3)*X^2)*B*P +
        C ((4-(1/3)*rho)*(d : ℚ)+branchEta*((g : ℚ)-1)*((g : ℚ)-d))*X^2*B*Q))) :
    SmoothNN (differentialE h (A*P+X*B*Q)) := by
  let L : ℚ := (4-(1/3)*rho)*(d : ℚ)+branchEta*((g : ℚ)-1)*((g : ℚ)-d)
  let base : ℚ⟦X⟧ := X*B*(C 2*Q+(1-C (g : ℚ)*X)*(Q-R)+C (branchC g d)*X*Q)
  let fixup : ℚ⟦X⟧ := C (g : ℚ)*C (1/3)*X^2*B*(Q-P)
  have he : C (g : ℚ)*(X-C (1/3)*X^2)*B*P + C L*X^2*B*Q +
      B*((1+C (2-(g : ℚ))*X-C (1/3)*X^2)*Q-P) = base+fixup := by
    dsimp [base,fixup]
    have H : branchC g d = L - (1/3)*((g : ℚ)+1) := rfl
    simp only [H,map_sub,map_mul,map_add,map_one]
    simp only [map_ofNat]
    linear_combination B*(C (g : ℚ)*X-1)*hP
  rw [no_direct_leaf_differential_identity nA nB nP nQ h g A B P Q hAP hBQ]
  have H' : (differentialE nA A-(A-B))*P + X*differentialE nB B*Q +
        B*((1+C (2-(g : ℚ))*X-C (1/3)*X^2)*Q-P) =
      ((differentialE nA A-(A-B))*P + X*differentialE nB B*Q -
        (C (g : ℚ)*(X-C (1/3)*X^2)*B*P+C L*X^2*B*Q)) + (base+fixup) := by
    rw [← he]
    ring
  rw [H']
  have hb : SmoothNN base := no_direct_leaf_final g d hg hd B Q R hB hR hQR
  have hf : CoeffNN fixup :=
     ((((coeffNN_C (by positivity)).mul (coeffNN_C (by norm_num))).mul (coeffNN_X.pow 2)).mul hB).mul
       (parent_branch_comparison P Q R hP hQ hR hQR).1
  exact ((hArms.add (hb.add hf.smooth)).add (hA.mul_smooth hEP)).add
    ((coeffNN_X.mul hB).mul_smooth hEQ)

#print axioms no_direct_leaf_assemble

end HTTrees.ForestAnalytic
