module

public import HTTrees.MiddleMomentAveraging
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries Polynomial

theorem forest_derivative_C (q : ℚ) : derivative (C q) = 0 :=
  MvPowerSeries.pderiv_C

theorem forest_derivative_L : derivative differentialPoly = C 3 - C (2/3)*X := by
  have H : (C (2/3) : ℚ⟦X⟧) = C (1/3)+C (1/3) := by
    rw [← map_add]
    norm_num
  rw [H]
  simp only [differentialPoly,map_sub,map_add,Derivation.leibniz,smul_eq_mul,derivative_X,
    forest_derivative_C,pow_two,mul_one]
  have h1 : derivative (1 : ℚ⟦X⟧) = 0 := Derivation.map_one_eq_zero _
  rw [h1,zero_add]
  ring

noncomputable def momentA : ℚ⟦X⟧ := 2*momentX-(1-2*X)*differentialPoly
noncomputable def momentU : ℚ⟦X⟧ := 1+C 5*X-C 7*X^2+X^3
noncomputable def momentG : ℚ⟦X⟧ := (2-X)*X^2

private noncomputable def pX : ℚ[X] := Polynomial.X*(1-Polynomial.X)
private noncomputable def pL : ℚ[X] := 1+Polynomial.C 3*Polynomial.X-Polynomial.C (1/3)*Polynomial.X^2
private noncomputable def pL' : ℚ[X] := Polynomial.C 3-Polynomial.C (2/3)*Polynomial.X
private noncomputable def pA : ℚ[X] := 2*pX-(1-2*Polynomial.X)*pL
private noncomputable def pU : ℚ[X] := 1+Polynomial.C 5*Polynomial.X-Polynomial.C 7*Polynomial.X^2+Polynomial.X^3
private noncomputable def pCubic (W : ℕ → ℚ) : ℚ[X] :=
  Polynomial.C (W 0)+Polynomial.C (W 1)*Polynomial.X+
    Polynomial.C (W 2)*Polynomial.X^2+Polynomial.C (W 3)*Polynomial.X^3

private theorem coe_polyCubic (W : ℕ → ℚ) : (pCubic W : ℚ⟦X⟧) = momentCubic W := by
  simp [pCubic,momentCubic]

@[simp] private theorem coe_polynomial_two : ((2 : ℚ[X]) : ℚ⟦X⟧) = 2 := by
  rw [show (2 : ℚ[X])=1+1 by norm_num,Polynomial.coe_add,Polynomial.coe_one]
  norm_num

theorem momentX_derivative_XL :
    momentX*derivative (X*differentialPoly) = X*momentU := by
  have HP : pX*(pL+Polynomial.X*pL') = Polynomial.X*pU := by
    apply Polynomial.funext
    intro t
    simp [pX,pL,pL',pU]
    ring
  have H := congrArg (fun q : ℚ[X] => (q : ℚ⟦X⟧)) HP
  simp only [Derivation.leibniz,smul_eq_mul,derivative_X,forest_derivative_L,mul_one]
  rw [add_comm (X*(C 3-C (2/3)*X)) differentialPoly]
  simpa [pX,pL,pL',pU,momentX,momentU,differentialPoly] using H

theorem momentCubic_affine (f Y : ℕ → ℚ) (k : ℚ) :
    momentCubic (fun i => k*f i+Y i) = C k*momentCubic f+momentCubic Y := by
  simp only [momentCubic,map_add,map_mul]
  ring

theorem firstMoment_f_series :
    momentCubic firstMoment_f = C (38766/100000)-X+C (24636/100000)*momentA := by
  have HP : pCubic firstMoment_f =
      Polynomial.C (38766/100000)-Polynomial.X+Polynomial.C (24636/100000)*pA := by
    apply Polynomial.funext
    intro t
    norm_num [pCubic,firstMoment_f,pA,pX,pL]
    ring
  simpa [coe_polyCubic,pA,pX,pL,momentA,momentX,differentialPoly] using
    congrArg (fun q : ℚ[X] => (q : ℚ⟦X⟧)) HP

theorem firstMoment_Y_series :
    momentCubic firstMoment_Y = C (24636/100000)*momentX*derivative differentialPoly-C (25/1000) := by
  have HP : pCubic firstMoment_Y = Polynomial.C (24636/100000)*pX*pL'-Polynomial.C (25/1000) := by
    apply Polynomial.funext
    intro t
    norm_num [pCubic,firstMoment_Y,pX,pL']
    ring
  rw [forest_derivative_L]
  simpa [coe_polyCubic,pX,pL',momentX] using congrArg (fun q : ℚ[X] => (q : ℚ⟦X⟧)) HP

theorem gMoment_f_series :
    momentCubic gMoment_f = C (62503/100000)-(2*X-X^2)+C (30172/100000)*momentA := by
  have HP : pCubic gMoment_f =
      Polynomial.C (62503/100000)-(2*Polynomial.X-Polynomial.X^2)+Polynomial.C (30172/100000)*pA := by
    apply Polynomial.funext
    intro t
    norm_num [pCubic,gMoment_f,pA,pX,pL]
    ring
  simpa [coe_polyCubic,pA,pX,pL,momentA,momentX,differentialPoly] using
    congrArg (fun q : ℚ[X] => (q : ℚ⟦X⟧)) HP

theorem gMoment_Y_series :
    momentCubic gMoment_Y = C (30172/100000)*momentU-C (28/100) := by
  have HP : pCubic gMoment_Y = Polynomial.C (30172/100000)*pU-Polynomial.C (28/100) := by
    apply Polynomial.funext
    intro t
    norm_num [pCubic,gMoment_Y,pU]
    ring
  simpa [coe_polyCubic,pU,momentU] using congrArg (fun q : ℚ[X] => (q : ℚ⟦X⟧)) HP

theorem fMoment_f_series :
    momentCubic fMoment_f = C (81958/100000)*(1-momentX)-(2*X-X^2)+C (34709/100000)*momentA := by
  have HP : pCubic fMoment_f =
      Polynomial.C (81958/100000)*(1-pX)-(2*Polynomial.X-Polynomial.X^2)+Polynomial.C (34709/100000)*pA := by
    apply Polynomial.funext
    intro t
    norm_num [pCubic,fMoment_f,pA,pX,pL]
    ring
  simpa [coe_polyCubic,pA,pX,pL,momentA,momentX,differentialPoly] using
    congrArg (fun q : ℚ[X] => (q : ℚ⟦X⟧)) HP

theorem fMoment_Y_series :
    momentCubic fMoment_Y = C (34709/100000)*momentU-C (22/100) := by
  have HP : pCubic fMoment_Y = Polynomial.C (34709/100000)*pU-Polynomial.C (22/100) := by
    apply Polynomial.funext
    intro t
    norm_num [pCubic,fMoment_Y,pU]
    ring
  simpa [coe_polyCubic,pU,momentU] using congrArg (fun q : ℚ[X] => (q : ℚ⟦X⟧)) HP

#print axioms firstMoment_f_series
#print axioms fMoment_Y_series

end HTTrees.ForestAnalytic
