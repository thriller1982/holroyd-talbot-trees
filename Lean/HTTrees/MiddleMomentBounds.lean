module

public import HTTrees.MiddleMomentAlgebra

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

private theorem middle_main_bound {k : ℕ} (hk : 0 < k) {s t b A : ℚ}
    (h : 0 ≤ (k : ℚ)*(A*s-t)-b*s) :
    t ≤ (A-b/k)*s := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  by_contra! hnot
  have hbad := mul_lt_mul_of_pos_left hnot hk'
  have he : (k : ℚ)*((A-b/k)*s) = (k : ℚ)*(A*s)-b*s := by
    field_simp
  rw [he] at hbad
  nlinarith only [hbad,h]

theorem forest_middle_dual_simplified {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r k : ℕ}
    (hm : IsAdmissible G D (2*r)) (hD : 4*r ≤ D.card)
    (hk : k ≤ r) (hk0 : 1 ≤ k)
    {Ψ : ℚ⟦X⟧} (hΨ : CoeffNN Ψ) :
    phi k (2*k) ((C (k : ℚ)*momentA*Ψ+
      momentX*derivative (differentialPoly*Ψ))*forestH G D (2*r)) ≤ 0 := by
  have H := forest_phi_middle_rank hG D hm hD hk hk0 hΨ
  change phi k (2*k)
    (((C (2*k : ℚ)*momentX-(C (k : ℚ)-C (2*k : ℚ)*X)*differentialPoly)*Ψ +
      momentX*derivative (differentialPoly*Ψ))*forestH G D (2*r)) ≤ 0 at H
  have HH : C (2*k : ℚ)*momentX-(C (k : ℚ)-C (2*k : ℚ)*X)*differentialPoly =
      C (k : ℚ)*momentA := by
    rw [map_mul]
    rw [show (C (2 : ℚ) : ℚ⟦X⟧) = 2 by rw [show (2 : ℚ) = 1+1 by norm_num, map_add,map_one]; norm_num]
    unfold momentA
    ring
  rwa [HH] at H

/-- The first-moment estimate in the finite binomial transform
representation of the coefficients. -/
theorem forest_first_middle_moment {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r : ℕ}
    (hm : IsAdmissible G D (2*r)) (hD : 4*r ≤ D.card) (hr : 1 ≤ r) :
    let H := forestH G D (2*r)
    phi r (2*r) (X*H) ≤ (38766/100000-(25/1000)/(r : ℚ))*phi r (2*r) H := by
  let H := forestH G D (2*r)
  let A : ℚ := 38766/100000
  let b : ℚ := 24636/100000
  let c : ℚ := 25/1000
  let Q : ℚ⟦X⟧ := C (r : ℚ)*momentA*C b+momentX*derivative (differentialPoly*C b)
  have hΨ : CoeffNN (C b) := coeffNN_C (by norm_num [b])
  have hd : phi r (2*r) (Q*H) ≤ 0 := forest_middle_dual_simplified hG D hm hD le_rfl hr hΨ
  have hnn : CoeffNN H := coeffNN_forestH hG hm
  have ht := firstMoment_average_test hr hnn
  rw [momentCubic_affine,firstMoment_f_series,firstMoment_Y_series] at ht
  change 0 ≤ phi r (2*r)
    (H*(C (r : ℚ)*(C A-X+C b*momentA)+(C b*momentX*derivative differentialPoly-C c))) at ht
  have he : C (r : ℚ)*(C A-X+C b*momentA)+(C b*momentX*derivative differentialPoly-C c) =
      (C (r : ℚ)*(C A-X)-C c)+Q := by
    simp only [Q,Derivation.leibniz,smul_eq_mul,forest_derivative_C,mul_zero,zero_add]
    ring
  rw [he,mul_add,mul_comm H Q,phi_add] at ht
  have hmain : 0 ≤ phi r (2*r) ((C (r : ℚ)*(C A-X)-C c)*H) := by
    rw [mul_comm H (C (r : ℚ)*(C A-X)-C c)] at ht
    linarith
  rw [sub_mul,phi_sub,mul_assoc,phi_C_mul,sub_mul,phi_sub,phi_C_mul,phi_C_mul] at hmain
  exact middle_main_bound hr hmain

def secondGamma (useF : Bool) : ℚ := if useF then 81958/100000 else 62503/100000
private def secondB (useF : Bool) : ℚ := if useF then 34709/100000 else 30172/100000
def secondC (useF : Bool) : ℚ := if useF then 22/100 else 28/100
noncomputable def secondTarget (useF : Bool) : ℚ⟦X⟧ := if useF then 1-momentX else 1
private def secondF (useF : Bool) : ℕ → ℚ := if useF then fMoment_f else gMoment_f
private def secondY (useF : Bool) : ℕ → ℚ := if useF then fMoment_Y else gMoment_Y

private theorem secondMoment_f_series (useF : Bool) :
    momentCubic (secondF useF) =
      C (secondGamma useF)*secondTarget useF-(2*X-X^2)+C (secondB useF)*momentA := by
  cases useF <;> simp [secondF,secondGamma,secondTarget,secondB,gMoment_f_series,fMoment_f_series]

private theorem secondMoment_Y_series (useF : Bool) :
    momentCubic (secondY useF) = C (secondB useF)*momentU-C (secondC useF) := by
  cases useF <;> simp [secondY,secondB,secondC,gMoment_Y_series,fMoment_Y_series]

private theorem secondMoment_average_test (useF : Bool) {k : ℕ} (hk : 1 ≤ k)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) :
    0 ≤ phi (k-1) (2*k-1)
      (H*momentCubic (fun i => (k : ℚ)*secondF useF i+secondY useF i)) := by
  cases useF
  · exact gMoment_average_test hk hH
  · exact fMoment_average_test hk hH

theorem forest_second_middle_moment {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r k : ℕ}
    (hm : IsAdmissible G D (2*r)) (hD : 4*r ≤ D.card)
    (hk : k ≤ r) (hk0 : 1 ≤ k) (useF : Bool) :
    let H := forestH G D (2*r)
    phi k (2*k) (momentG*H) ≤
      secondGamma useF * phi k (2*k) (X*secondTarget useF*H) -
      (secondC useF/(k : ℚ))*phi k (2*k) (X*H) := by
  let H := forestH G D (2*r)
  let γ := secondGamma useF
  let b := secondB useF
  let c := secondC useF
  let T := secondTarget useF
  let W := momentCubic (fun i => (k : ℚ)*secondF useF i+secondY useF i)
  let Ψ := C b*X
  let Q := C (k : ℚ)*momentA*Ψ+momentX*derivative (differentialPoly*Ψ)
  have hΨ : CoeffNN Ψ := (coeffNN_C (by cases useF <;> norm_num [b,secondB])).mul coeffNN_X
  have hd : phi k (2*k) (Q*H) ≤ 0 := forest_middle_dual_simplified hG D hm hD hk hk0 hΨ
  have hnn : CoeffNN H := coeffNN_forestH hG hm
  have ht : 0 ≤ phi (k-1) (2*k-1) (H*W) := secondMoment_average_test useF hk0 hnn
  have he : phi k (2*k) (X*(H*W)) = phi (k-1) (2*k-1) (H*W) := by
    have H := phi_X_mul (k-1) (2*k-1) (H*W)
    rwa [show k-1+1=k by omega,show 2*k-1+1=2*k by omega] at H
  rw [← he] at ht
  have hW : X*W = C (k : ℚ)*(C γ*(X*T)-momentG)-C c*X+Q := by
    dsimp only [W,Q,Ψ]
    rw [momentCubic_affine,secondMoment_f_series,secondMoment_Y_series]
    change X*(C (k : ℚ)*(C γ*T-(2*X-X^2)+C b*momentA)+(C b*momentU-C c)) = _
    rw [show differentialPoly*(C b*X) = C b*(X*differentialPoly) by ring]
    have hdC : derivative (C b*(X*differentialPoly)) = C b*derivative (X*differentialPoly) := by
      rw [Derivation.leibniz,forest_derivative_C]
      simp [smul_eq_mul]
    rw [hdC]
    rw [show momentX*(C b*derivative (X*differentialPoly)) =
        C b*(momentX*derivative (X*differentialPoly)) by ring,momentX_derivative_XL]
    unfold momentG
    ring
  rw [show X*(H*W)=(X*W)*H by ring,hW,add_mul,phi_add] at ht
  have hmain : 0 ≤ phi k (2*k) ((C (k : ℚ)*(C γ*(X*T)-momentG)-C c*X)*H) := by linarith
  rw [sub_mul,phi_sub,mul_assoc (C (k : ℚ)),phi_C_mul,sub_mul,phi_sub,
    mul_assoc (C γ),phi_C_mul,mul_assoc (C c),phi_C_mul] at hmain
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk0
  have he : (k : ℚ)*((c/(k : ℚ))*phi k (2*k) (X*H)) = c*phi k (2*k) (X*H) := by
    field_simp
  change phi k (2*k) (momentG*H) ≤ γ*phi k (2*k) ((X*T)*H)-(c/(k : ℚ))*phi k (2*k) (X*H)
  by_contra! Hbad
  have HH := mul_lt_mul_of_pos_left Hbad hk'
  rw [mul_sub,he] at HH
  nlinarith only [HH,hmain]

#print axioms forest_first_middle_moment
#print axioms forest_second_middle_moment

end HTTrees.ForestAnalytic
