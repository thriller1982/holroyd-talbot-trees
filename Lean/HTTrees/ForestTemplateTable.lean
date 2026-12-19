module

public import HTTrees.TemplateAffineComplete
public import HTTrees.ForestVertexMeanBound

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

/-- The complete table in §4, now on the actual forest functional. -/
theorem forest_template_table {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r d : ℕ} (hr : 5≤r)
    (hd : 1≤d) (hm : IsAdmissible G D (2*r)) (hP : 0<momentL G D r X) :
    let row := templateRow d
    let P := momentL G D r X
    let a := momentL G D r (X*X)/P
    let Y := vertexMomentL G D v r 1/P
    forestTemplateNumerator G D v r d/P ≤
      templateLambda row*a+templateC0 row+(templateC1 row-templateC0 row)*Y+
      templateC row (decide (r≤8))/(r : ℚ) := by
  let row := templateRow d
  let P := momentL G D r X
  let a := momentL G D r (X*X)/P
  let Y := vertexMomentL G D v r 1/P
  let E := templateC row (decide (r≤8))/(r : ℚ)
  have H := forestTemplateNumerator_le_of_affine hG hv (by omega) hm
    (a:=templateLambda row) (b0:=templateC0 row+E) (b1:=templateC1 row+E)
    (d:=d)
    (fun K hK => by simpa [row,E] using vertex_template_table false hr hK hd)
    (fun K hK => by simpa [row,E,Nat.sub_add_cancel (show 1≤r by omega)] using
      vertex_template_table true hr hK hd)
  change forestTemplateNumerator G D v r d/P ≤
    templateLambda row*a+templateC0 row+(templateC1 row-templateC0 row)*Y+E
  apply (div_le_iff₀ hP).mpr
  have Hn : P≠0 := ne_of_gt hP
  have EH : (templateLambda row*a+templateC0 row+(templateC1 row-templateC0 row)*Y+E)*P =
      templateLambda row*momentL G D r (X*X)+(templateC0 row+E)*P+
      ((templateC1 row+E)-(templateC0 row+E))*vertexMomentL G D v r 1 := by
    dsimp only [a,Y]
    field_simp
    ring
  rw [EH]
  exact H

theorem forest_template_restrict_rank {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r d : ℕ} (hr : 5≤r)
    (hd : 1≤d) (hm : IsAdmissible G D (2*r)) (hD : 4*r≤D.card)
    (hP : 0<momentL G D r X) (Q : ℚ) :
    let row := templateRow d
    let P := momentL G D r X
    let a := momentL G D r (X*X)/P
    let Y := vertexMomentL G D v r 1/P
    Y≤Q → templateQ0 a+(53/100)/(r : ℚ)≤Q →
    Q<forestTemplateNumerator G D v r d/P →
    templateAThreshold row<a ∧
      (if row=0 then Q<823/1000 ∧ 30≤r ∧ 774/1000<Y
       else Q<82/100 ∧ 71≤r) := by
  let row := templateRow d
  let P := momentL G D r X
  let a := momentL G D r (X*X)/P
  let Y := vertexMomentL G D v r 1/P
  dsimp only
  intro hY hQ hM
  have Ha : a≤templateR-(35/100)/(r : ℚ) := by
    apply (div_le_iff₀ hP).mpr
    simpa [templateR,pow_two] using forest_vertexMean_A hG D hr hm hD
  have HT := forest_template_table hG hv hr hd hm hP
  have Hline := hM.trans_le HT
  have hi := template_line_rank_ge_nine row hr hY Ha hQ Hline
  have E : decide (r≤8)=false := decide_eq_false (by omega)
  rw [E] at Hline
  exact template_line_large_consequences row hi hY Ha hQ Hline

#print axioms forest_template_table
#print axioms forest_template_restrict_rank

end HTTrees.ForestAnalytic
