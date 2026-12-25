module

public import HTTrees.ForestArmAssembly

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

def pairLambda : ℚ := (1-2*(1/3)*rho)/(1+rho)

theorem pairLambda_nonnegative : 0 ≤ pairLambda := by norm_num [pairLambda,rho]

/-- Every indicated pair of arms contributes the claimed interaction
coefficient. The graph supplies that the second arm has R=1 or 1+t. -/
theorem one_branch_interaction (U Ri Rj Bsmall P Q : ℚ⟦X⟧)
    (hBsmall : CoeffNN Bsmall) (hRi : CoeffNN Ri) (hRj : CoeffNN Rj)
    (hP : CoeffNN P) (hU : SmoothNN (U-C pairLambda*X*Ri))
    (hRjupper : SmoothNN (C (1+rho)-Rj)) (hPQ : SmoothNN (P-C (1-rho)*Q)) :
    SmoothNN (U*(X*Bsmall)*P - C branchEta*X^2*(Ri*Rj*Bsmall)*Q) := by
  let tau : ℚ := 1/(1+rho)
  have htau : 0 ≤ tau := by norm_num [tau,rho]
  have hL : CoeffNN (C pairLambda : ℚ⟦X⟧) := coeffNN_C pairLambda_nonnegative
  have HC : (C tau : ℚ⟦X⟧)*C (1+rho) = 1 := by rw [← map_mul]; norm_num [tau,rho]
  have step₁ : SmoothNN (U*(X*Bsmall)*P - C pairLambda*X^2*(Ri*Bsmall)*P) := by
    have H := hU.mul_coeffNN ((coeffNN_X.mul hBsmall).mul hP)
    convert H using 1
    ring
  have step₂ : SmoothNN (C pairLambda*X^2*(Ri*Bsmall)*P -
      C (pairLambda*tau)*X^2*(Ri*Rj*Bsmall)*P) := by
    have H := (coeffNN_C htau).mul_smooth hRjupper
    have HH : SmoothNN (1-(C tau : ℚ⟦X⟧)*Rj) := by
      rwa [mul_sub,HC] at H
    have HE := HH.mul_coeffNN ((((hL.mul (coeffNN_X.pow 2)).mul hRi).mul hBsmall).mul hP)
    convert HE using 1
    rw [map_mul]
    ring
  have step₃ : SmoothNN (C (pairLambda*tau)*X^2*(Ri*Rj*Bsmall)*P -
      C branchEta*X^2*(Ri*Rj*Bsmall)*Q) := by
    have H := hPQ.mul_coeffNN
      ((((coeffNN_C (mul_nonneg pairLambda_nonnegative htau)).mul (coeffNN_X.pow 2)).mul
        hRi).mul hRj |>.mul hBsmall)
    convert H using 1
    rw [show branchEta = pairLambda*tau*(1-rho) by unfold branchEta pairLambda tau; norm_num [rho],
      map_mul,map_mul]
    simp only [map_mul]
    ring
  have H := (step₁.add step₂).add step₃
  convert H using 1
  ring

theorem small_arm_smoothed_upper (R : ℚ⟦X⟧) (h : R=1 ∨ R=1+X) :
    SmoothNN (C (1+rho)-R) := by
  rcases h with rfl | rfl
  · rw [map_add,map_one,add_sub_cancel_left]
    exact (coeffNN_C (by norm_num [rho])).smooth
  · rw [map_add,map_one,add_sub_add_left_eq_sub]
    exact smoothNN_rho_sub_X

#print axioms one_branch_interaction
#print axioms small_arm_smoothed_upper

end HTTrees.ForestAnalytic
