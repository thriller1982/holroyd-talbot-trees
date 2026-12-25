module

public import HTTrees.VertexMeanCertificates
public import HTTrees.PivotalMiddleMoment
public import HTTrees.ForestVertexMoments
public import HTTrees.PrefixCapAssemble

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries Polynomial

private noncomputable def pc (W : ℕ → ℚ) : ℚ[X] :=
  Polynomial.C (W 0)+Polynomial.C (W 1)*Polynomial.X+
    Polynomial.C (W 2)*Polynomial.X^2+Polynomial.C (W 3)*Polynomial.X^3

private theorem coe_pc (W : ℕ → ℚ) : (pc W : ℚ⟦X⟧)=momentCubic W := by
  simp [pc,momentCubic]

private noncomputable def pU : ℚ[X] :=
  1+Polynomial.C 5*Polynomial.X-Polynomial.C 7*Polynomial.X^2+Polynomial.X^3

private noncomputable def pX : ℚ[X] := Polynomial.X*(1-Polynomial.X)

def vertexMeanPenalty (v : Bool) : ℚ := if v then 115/1000 else 35/100

def vertexMeanY (v : Bool) : ℕ → ℚ := if v then templateVertex_Y else templateA_Y

noncomputable def vertexMeanShift (v : Bool) : ℚ⟦X⟧ := if v then C 4*momentX else 0

theorem vertexMeanY_series (v : Bool) :
    momentCubic (vertexMeanY v) =
      C (24636/100000)*(momentU-vertexMeanShift v)-C (vertexMeanPenalty v) := by
  have H : pc (vertexMeanY v) = Polynomial.C (24636/100000)*
      (pU-(if v then Polynomial.C 4*pX else 0))-Polynomial.C (vertexMeanPenalty v) := by
    apply Polynomial.funext
    intro i
    cases v <;> norm_num [pc,vertexMeanY,templateA_Y,templateVertex_Y,vertexMeanPenalty,pU,pX] <;> ring
  cases v <;> simpa [coe_pc,pU,pX,momentU,momentX,vertexMeanShift] using
    congrArg (fun q : ℚ[X] => (q : ℚ⟦X⟧)) H

/-- Average the exact cubic tests over the exponent 2r−1 and rank r−1. -/
theorem vertexMean_average (v : Bool) {H : ℚ⟦X⟧} (hH : CoeffNN H) {r : ℕ}
    (hr : if v then 28≤ r else 5≤ r) :
    0≤phi (r-1) (2*r-1) (H*momentCubic (fun i => (r : ℚ)*firstMoment_f i+vertexMeanY v i)) := by
  have hr' : 5≤ r := by cases v <;> simp at hr <;> omega
  rw [phi_mixture (by omega : r-1≤2*r-1)]
  apply Finset.sum_nonneg
  intro i hi
  refine mul_nonneg (hH i) ?_
  have hi' := Finset.mem_range.mp hi
  rw [show 2*r-1-i=(r-1-i)+r by omega]
  cases v
  · exact templateA_phi_test (by omega) hr'
  · exact templateVertex_phi_test (by omega) hr

theorem vertexMean_cap_of_dual (v : Bool) {H : ℚ⟦X⟧} (hH : CoeffNN H) {r : ℕ}
    (hr : if v then 28≤ r else 5≤ r)
    (hDual : phi (r-1) (2*r-1)
      ((C (24636/100000)*(C (r : ℚ)*momentA+momentU-vertexMeanShift v))*H) ≤ 0) :
    phi (r-1) (2*r-1) (X*H) ≤
      (38766/100000-vertexMeanPenalty v/(r : ℚ))*phi (r-1) (2*r-1) H := by
  have hr' : 0<r := by cases v <;> simp at hr <;> omega
  have HA := vertexMean_average v hH hr
  rw [momentCubic_affine,firstMoment_f_series,vertexMeanY_series] at HA
  let Q : ℚ⟦X⟧ := C (24636/100000)*(C (r : ℚ)*momentA+momentU-vertexMeanShift v)
  have he :
      C (r : ℚ)*(C (38766/100000)-X+C (24636/100000)*momentA) +
          (C (24636/100000)*(momentU-vertexMeanShift v)-C (vertexMeanPenalty v)) =
        (C (r : ℚ)*(C (38766/100000)-X)-C (vertexMeanPenalty v))+Q := by
    dsimp [Q]
    ring
  rw [he,mul_add,mul_comm H Q,phi_add,
    mul_comm H (C (r : ℚ)*(C (38766/100000)-X)-C (vertexMeanPenalty v))] at HA
  have hP : 0 ≤ phi (r-1) (2*r-1) ((C (r : ℚ)*(C (38766/100000)-X)-C (vertexMeanPenalty v))*H) := by
    change phi (r-1) (2*r-1) (Q*H)≤0 at hDual
    linarith
  rw [sub_mul,phi_sub,mul_assoc,phi_C_mul,sub_mul,phi_sub,phi_C_mul,phi_C_mul] at hP
  have Hr : (0 : ℚ)<r := by positivity
  apply (mul_le_mul_iff_right₀ Hr).mp
  have E : (r : ℚ)*((38766/100000-vertexMeanPenalty v/(r : ℚ))*phi (r-1) (2*r-1) H) =
      (r : ℚ)*((38766/100000)*phi (r-1) (2*r-1) H)-vertexMeanPenalty v*phi (r-1) (2*r-1) H := by
    field_simp
    <;> ring
  rw [E]
  linarith

theorem vertexMean_A_dual {H : ℚ⟦X⟧} {r : ℕ} (hr : 1≤ r)
    (hE : SmoothNN (differentialE (2*(r : ℚ)) H)) :
    phi (r-1) (2*r-1)
      ((C (24636/100000)*(C (r : ℚ)*momentA+momentU-vertexMeanShift false))*H) ≤ 0 := by
  let b : ℚ := 24636/100000
  have H' := middle_dual_simplified_of_smooth hr hE ((coeffNN_C (c:=b) (by norm_num [b])).mul coeffNN_X)
  have HH : C (r : ℚ)*momentA*(C b*X)+momentX*derivative (differentialPoly*(C b*X)) =
      X*(C b*(C (r : ℚ)*momentA+momentU-vertexMeanShift false)) := by
    rw [show differentialPoly*(C b*X)=(X*differentialPoly)*C b by ring,
      Derivation.leibniz,forest_derivative_C,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,
      show momentX*(C b*derivative (X*differentialPoly)) =
        C b*(momentX*derivative (X*differentialPoly)) by ring,momentX_derivative_XL]
    simp [vertexMeanShift]
    ring
  rw [HH,mul_assoc] at H'
  have Hshift := phi_X_mul (r-1) (2*r-1)
    ((C b*(C (r : ℚ)*momentA+momentU-vertexMeanShift false))*H)
  rw [Nat.sub_add_cancel hr,show 2*r-1+1=2*r by omega] at Hshift
  exact Hshift ▸ H'

private theorem momentU_as_mixed :
    (1-X)*differentialPoly+momentX*derivative differentialPoly=momentU := by
  rw [forest_derivative_L]
  have H : (C (3 : ℚ) : ℚ⟦X⟧) = 3 := by
    rw [show (3 : ℚ)=1+1+1 by norm_num,map_add,map_add,map_one]
    norm_num
  have H' : (C (1/3 : ℚ) : ℚ⟦X⟧)+(C (2/3 : ℚ) : ℚ⟦X⟧)=1 := by rw [← map_add]; norm_num
  have H'' : (C (5 : ℚ) : ℚ⟦X⟧)=5 := by
    rw [show (5 : ℚ)=3+1+1 by norm_num,map_add,map_add,map_one,H]
    norm_num
  have H''' : (C (7 : ℚ) : ℚ⟦X⟧)=7 := by
    rw [show (7 : ℚ)=5+1+1 by norm_num,map_add,map_add,map_one,H'']
    norm_num
  rw [momentX,differentialPoly,momentU,H,H'',H''']
  linear_combination -(X^2-X^3)*H'

theorem vertexMean_vertex_dual {H : ℚ⟦X⟧} {r : ℕ} (hr : 28≤ r)
    (hE : SmoothNN (differentialE (2*(r : ℚ)-4) H)) :
    phi (r-1) (2*r-1)
      ((C (24636/100000)*(C (r : ℚ)*momentA+momentU-vertexMeanShift true))*H) ≤ 0 := by
  let b : ℚ := 24636/100000
  have hr2 : 2≤ r := by omega
  have Hslope : ((r-1-1 : ℕ) : ℚ) ≤ rho*((2*r-1-2 : ℕ) : ℚ) := by
    have hrq : (28 : ℚ)≤ r := by exact_mod_cast hr
    push_cast [Nat.cast_sub (show 1≤ r by omega),Nat.cast_sub (show 1≤ r-1 by omega),
      Nat.cast_sub (show 1≤2*r by omega),Nat.cast_sub (show 2≤2*r-1 by omega)]
    norm_num [rho]
    linarith
  have HH := phi_differential_dual (k:=r-1) (M:=2*r-1) (h:=2*(r : ℚ)-4) (by omega) Hslope hE
    (coeffNN_C (c:=b) (by norm_num [b]))
  have h1 : (((r-1 : ℕ) : ℚ))=(r : ℚ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have h2 : (((2*r-1 : ℕ) : ℚ))=2*(r : ℚ)-1 := by
    push_cast [Nat.cast_sub (show 1≤2*r by omega)]
    rfl
  rw [h1,h2] at HH
  have HE :
    (C (2*(r : ℚ)-4)*momentX-(C ((r : ℚ)-1)-C (2*(r : ℚ)-1)*X)*differentialPoly)*C b+
      momentX*derivative (differentialPoly*C b) =
      C b*(C (r : ℚ)*momentA+momentU-vertexMeanShift true) := by
    rw [← momentU_as_mixed]
    simp only [map_sub,map_mul,map_one,Derivation.leibniz,forest_derivative_C,smul_eq_mul,
      mul_zero,zero_add,momentA,vertexMeanShift,ite_true]
    have H2 : (C (2 : ℚ) : ℚ⟦X⟧)=2 := by rw [show (2 : ℚ)=1+1 by norm_num,map_add,map_one]; norm_num
    rw [H2]
    ring
  rwa [HE] at HH

#print axioms vertexMean_cap_of_dual
#print axioms vertexMean_vertex_dual

end HTTrees.ForestAnalytic
