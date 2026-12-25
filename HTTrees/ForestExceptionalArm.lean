module

public import HTTrees.ForestLocalDifferential

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- Differential estimate in the exceptional four-vertex arm case.
The graph supplies P = V+X R and the coefficient comparison V ≥ R. -/
theorem exceptional_arm (h : ℚ) (P V R : ℚ⟦X⟧)
    (hP : P = V+X*R) (hVnn : CoeffNN V) (hVR : CoeffNN (V-R))
    (hEP : SmoothNN (differentialE (h-2) P)) (hEV : SmoothNN (differentialE (h-3) V)) :
    SmoothNN (differentialE h ((1+X)*P+X*V)) := by
  have H : differentialE h ((1+X)*P+X*V) =
      (1+X)*differentialE (h-2) P + X*differentialE (h-3) V +
      X*(P-R) - C (1/3)*X^2*(P+V) := by
    unfold differentialE differentialPoly
    simp only [map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,derivative_X,
      map_sub,map_ofNat,zero_add,mul_one]
    linear_combination -hP
  rw [H,add_sub_assoc]
  refine (((coeffNN_one.add coeffNN_X).mul_smooth hEP).add
    (coeffNN_X.mul_smooth hEV)).add ?_
  have hL₀ : SmoothNN (1-X : ℚ⟦X⟧) := by
    have H₀ := smoothNN_one_sub_CX (c := 1) (by norm_num [rho])
    simpa only [map_one,one_mul] using H₀
  have H₁ : X*(P-R)-C (1/3)*X^2*(P+V) =
      (X*(V-R))*(1-X) + (C (1/3)*X^2*V)*(1-X) + C (1/3)*X^3*(V-R) := by
    have HC : (C (1/3) : ℚ⟦X⟧)*3 = 1 := by rw [← map_ofNat C 3,← map_mul]; norm_num
    linear_combination (X-C (1/3)*X^2)*hP - (X^2*V)*HC
  rw [H₁]
  exact (((coeffNN_X.mul hVR).mul_smooth hL₀).add
    ((((coeffNN_C (by norm_num)).mul (coeffNN_X.pow 2)).mul hVnn).mul_smooth hL₀)).add
    (((coeffNN_C (by norm_num)).mul (coeffNN_X.pow 3)).mul hVR).smooth

#print axioms exceptional_arm

end HTTrees.ForestAnalytic
