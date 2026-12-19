module

public import HTTrees.TemplateSharperTangent
public import HTTrees.ForestTemplateTable

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

/-- Final d=1 affine line once the deletion link has at most three
isolated vertices. The separate tree argument establishing that
cardinality from a large template is not an assumption of this lemma's proof. -/
theorem forest_templateD1_line {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r : ℕ} (hr : 30≤r)
    (hm : IsAdmissible G D (2*r)) (hi : (isolatedOn G (outsideClosed G D v)).card≤3)
    (hP : 0<momentL G D r X) :
    let P := momentL G D r X
    let a := momentL G D r (X*X)/P
    let Y := vertexMomentL G D v r 1/P
    forestTemplateNumerator G D v r 1/P ≤
      126/100*a+(1-Y)*(templateD1C+(16/100)/(r : ℚ))+
      Y*(templateD1C'+templateD1c'/(r : ℚ)) := by
  let P := momentL G D r X
  let a := momentL G D r (X*X)/P
  let Y := vertexMomentL G D v r 1/P
  let b0 := templateD1C+(16/100)/(r : ℚ)
  let b1 := 2*templateR^2+(308/1000)/(r : ℚ)
  let L1 := 3-4*templateR
  let S := vertexDifference G D v (2*r-1)
  let H := forestH G (outsideClosed G D v) (2*r-1 : ℤ)
  have HU0 := phi_mix_affine (k:=r-1) (B:=r-1) (S:=S) (F:=vertexTemplateF 1) (a:=126/100) (b:=b0)
    (vertexDifference_coeffNN hG hv hm) (by intro K _; simpa [b0] using template_sharper_tangent false (K:=K) hr)
  have HU1 := phi_mix_affine (k:=r-1) (B:=r) (S:=H) (F:=vertexTemplateH 1) (a:=L1) (b:=b1)
    (coeffNN_forestH hG (hm.outsideClosed hv)) (by
      intro K _
      simpa [L1,b1,Nat.sub_add_cancel (show 1≤r by omega)] using template_sharper_tangent true (K:=K) hr)
  rw [show r-1+(r-1)=2*r-2 by omega] at HU0
  rw [show r-1+r=2*r-1 by omega] at HU1
  have E (F : ℚ⟦X⟧) : vertexMomentL G D v r F=phi (r-1) (2*r-1) (F*H) := by
    rw [vertexMomentL_eq_phi G D v (by omega),show ((2*r-1 : ℕ) : ℤ)=(2*r-1 : ℤ) by omega]
  rw [← E,← E X,← show (1 : ℚ⟦X⟧)*H=H by simp,← E] at HU1
  have Hlink := forest_vertexMean_link hG D (by omega : 28≤r) hm hv hi
  have HL : 0≤L1-126/100 := by norm_num [L1,templateR]
  have Hmul := mul_le_mul_of_nonneg_left Hlink HL
  change forestTemplateNumerator G D v r 1/P ≤ 126/100*a+(1-Y)*b0+Y*(templateD1C'+templateD1c'/(r : ℚ))
  apply (div_le_iff₀ hP).mpr
  have HP : P≠0 := ne_of_gt hP
  have EP : (126/100*a+(1-Y)*b0+Y*(templateD1C'+templateD1c'/(r : ℚ)))*P =
      126/100*momentL G D r (X*X)+(P-vertexMomentL G D v r 1)*b0+
      vertexMomentL G D v r 1*(templateD1C'+templateD1c'/(r : ℚ)) := by
    dsimp only [a,Y]
    field_simp <;> ring
  have E0 : P-vertexMomentL G D v r 1 = phi (r-1) (2*r-2) S := by
    have Hs := momentL_vertex_decompose (G:=G) hv (by omega : 0<r) (1 : ℚ⟦X⟧)
    simpa [P,S,mul_one,one_mul] using sub_eq_of_eq_add (by simpa only [mul_one,one_mul] using Hs :
      momentL G D r X=phi (r-1) (2*r-2) S+vertexMomentL G D v r 1)
  have E1 : momentL G D r (X*X)=phi (r-1) (2*r-2) (X*S)+vertexMomentL G D v r X :=
    momentL_vertex_decompose hv (by omega : 0<r) X
  rw [EP,E0,E1,forestTemplateNumerator_decompose hv (by omega)]
  change phi (r-1) (2*r-2) (vertexTemplateF 1*S)+_ ≤ _
  dsimp only [L1,b1,templateD1C',templateD1c'] at HU1 Hmul ⊢
  norm_num [templateR] at HU1 Hmul ⊢
  linear_combination HU0+HU1+(2367/12500 : ℚ)*Hmul

theorem forest_template_restrict_with_isolates {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r d : ℕ} (hr : 5≤r)
    (hd : 1≤d) (hm : IsAdmissible G D (2*r)) (hD : 4*r≤D.card)
    (hP : 0<momentL G D r X) (Q : ℚ)
    (hi : d=1 → (isolatedOn G (outsideClosed G D v)).card≤3) :
    let P := momentL G D r X
    let a := momentL G D r (X*X)/P
    let Y := vertexMomentL G D v r 1/P
    Y≤Q → templateQ0 a+(53/100)/(r : ℚ)≤Q →
    Q<forestTemplateNumerator G D v r d/P →
    362/1000<a ∧ Q<82/100 ∧ 62≤r ∧ (2≤d → 372/1000<a ∧ 71≤r) := by
  let P := momentL G D r X
  let a := momentL G D r (X*X)/P
  let Y := vertexMomentL G D v r 1/P
  dsimp only
  intro hY hQ hM
  have H := forest_template_restrict_rank hG hv hr hd hm hD hP Q hY hQ hM
  by_cases h : d=1
  · subst d
    have H0 : 362/1000<a ∧ Q<823/1000 ∧ 30≤r ∧ 774/1000<Y := by
      simpa [templateRow,templateAThreshold,a,Y] using H
    have Ha : a≤templateR-(35/100)/(r : ℚ) := by
      apply (div_le_iff₀ hP).mpr
      simpa [templateR,pow_two] using forest_vertexMean_A hG D hr hm hD
    have HL := hM.trans_le (forest_templateD1_line hG hv H0.2.2.1 hm (hi rfl) hP)
    have HF := template_D1_final H0.2.2.1 hY Ha hQ HL
    exact ⟨H0.1,HF.1,HF.2,by omega⟩
  · have H0 : templateRow d≠0 := by
      intro he
      have hh := congrArg Fin.val he
      change min (d-1) 4=0 at hh
      omega
    have HH : 372/1000<a ∧ Q<82/100 ∧ 71≤r := by
      simpa [templateAThreshold,H0,a,Y] using H
    exact ⟨by linarith only [HH.1],HH.2.1,by omega,fun _ => ⟨HH.1,HH.2.2⟩⟩

#print axioms forest_templateD1_line
#print axioms forest_template_restrict_with_isolates

end HTTrees.ForestAnalytic
