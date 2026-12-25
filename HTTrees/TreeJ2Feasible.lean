module

public import HTTrees.TreeJ2BracketFunctional

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation PowerSeries
open scoped BigOperators PowerSeries

set_option allowUnsafeReducibility true
attribute [local reducible] System.nvar System.groups System.ncut

def j2CutVector (c s h : ℚ) (j : Fin 3) : ℚ := if j=0 then c else if j=1 then s else h

structure J2BoxBounds (B : GridBox (Fin 3)) (b : Weight→ℕ→ℚ)
    (x : Fin 4→ℚ) (massThreshold : ℚ) : Prop where
  ay : (489/1000:ℚ)≤x 0+b j2f₁ (B 0).2+b j2f₂ (B 0).2+2/1000000
  y : x 0≤b j2f₀ (B 0).2
  u : x 1≤b j2f₁ (B 1).2
  w : x 2≤b j2f₂ (B 1).2
  z : x 3≤b j2f₁ (4096-(B 1).1)
  cap : x 1+x 3≤b j2f₁ (min (B 0).2 (B 2).2)+b j2f₁ (4096-(B 2).1)+2/1000000
  last : (489/1000:ℚ)≤x 0+x 2+b j2f₁ (min (B 0).2 (B 2).2)+2/1000000
  total : massThreshold≤x 0+x 1+x 2+x 3+b j2f₃ (4096-(B 0).1)+2/1000000

set_option maxHeartbeats 650000 in
/-- A J2 rank profile satisfying the graph box capacities gives a feasible
packed assignment. The analytic normalization and row translation are exact. -/
theorem j2_forest_relaxed_feasible {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {v : V} (hv : v∈D)
    {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G D (2*r:ℤ))
    {c s h : ℚ} (horder : h≤c)
    (x : Fin 4→ℚ) (hx : ∀ i, 0≤x i) (hx' : ∀ i, x i≤1)
    (hP : 0<momentL G D r X)
    (a Y : ℚ) (ha : a=momentL G D r (X^2)/momentL G D r X)
    (hY : Y=vertexMomentL G D v r 1/momentL G D r X)
    (A0 : 362/1000≤a) (A1 : a≤templateR-(35/100)/(r:ℚ))
    (A2 : momentL G D r (X^3)/momentL G D r X≤(38766/100000)*a)
    (AY : Y≤82/100)
    (hbc : x 0+x 1+x 2≤43/100) (hnew : 489/1000≤x 0+x 1+x 2+x 3)
    (deg : x 0+x 3≤41/100)
    (hbox : ∀ B : GridBox (Fin 3), (B.asBox 4096).Contains (j2CutVector c s h) →
      J2BoxBounds B (j2BracketMass G D v r) x (max (templateQ0 a+(53/100)/(r:ℚ)) Y)) :
    relaxedFeasible .j2 0 atomColumns (j2CutVector c s h) := by
  obtain ⟨m,hm0,hm1,hmM,hmD⟩ := j2_vertex_atom_mixture hG hv hr hm hP
  let L : GroupMoments := fun g j => ∑ a, m (g,a)*normalizedEntry a j
  have E (g : Fin 2) (j : Fin 16) (hj : j.val≤14) :
      L g j = j2MomentLinear G D v r g (X^j.val) := hmM g j hj
  have Tot (j : Fin 16) (hj : j.val≤14) :
      momentTotal L j=momentL G D r (X*X^j.val)/momentL G D r X := by
    rw [momentTotal,E 0 j hj,E 1 j hj]
    simp only [j2MomentLinear_apply,← add_div]
    have T := j2Measure_total (G:=G) hv (by omega : 0<r) (X^j.val)
    rw [Fin.sum_univ_two] at T
    rw [T]
  have L0 : momentTotal L 0=1 := by rw [Tot 0 (by decide),Fin.val_zero,pow_zero,mul_one,div_self hP.ne']
  have L1 : momentTotal L 1=a := by
    rw [Tot 1 (by decide),Fin.val_one,pow_one,← pow_two,← ha]
  have L2 : momentTotal L 2≤(38766/100000)*momentTotal L 1 := by
    rw [Tot 2 (by decide),show (2:Fin 16).val=2 by rfl,← pow_succ',L1]
    exact A2
  have LY : L 1 0=Y := by
    rw [E 1 0 (by decide),j2MomentLinear_apply,Fin.val_zero,pow_zero,
      j2Measure_one G D v (by omega),← hY]
  have LD : momentTotal L 15≤1/((r:ℚ)-1) := by
    rw [Fintype.sum_prod_type,Fin.sum_univ_two] at hmD
    exact hmD
  have J8 := Exterior.j8_relaxation hr LD (L1.symm ▸ A1)
  have ER (f : Weight) (k : ℕ) :
      rowLinear .j2 (bracket .j2 f k) x L=(scale:ℚ)*j2BracketMass G D v r f k :=
    rowLinear_bracket_functionals .j2 f k x L (j2MomentLinear G D v r)
      (fun g j => E g j.castSucc (by have := j.isLt; simpa using (show j.val≤14 by omega)))
  refine ⟨?_,x,m,hx,hx',hm0,hm1,?_⟩
  · intro j k H
    have hj : j=0 := Fin.eq_of_val_eq H.2.1
    have hk : k=2 := Fin.eq_of_val_eq H.2.2
    simpa [hj,hk,j2CutVector] using horder
  · intro B hB w i hi
    have C := hbox B hB
    let B0 := B 0
    let B1 := B 1
    let B2 := B 2
    have QQ : templateQ0 (momentTotal L 1)+(52/100)*momentTotal L 15≤
        x 0+x 1+x 2+x 3+j2BracketMass G D v r j2f₃ (4096-B0.1)+2/1000000 := by
      exact J8.2.trans ((by rw [L1]; exact le_max_left _ _ : templateQ0 (momentTotal L 1)+(53/100)/(r:ℚ)≤_).trans C.total)
    have YY : L 1 0 ≤
        x 0+x 1+x 2+x 3+j2BracketMass G D v r j2f₃ (4096-B0.1)+2/1000000 :=
      LY.symm ▸ (le_max_right _ _).trans C.total
    have RS : ∀ R ∈ (rowsJ2 #[(B0.1,B0.2),(B1.1,B1.2),(B2.1,B2.2)]).toList,
        rowLinear .j2 R x L≤0 :=
      j2_rows_nonpos _ _ _ _ _ _ x L L0 (L1.symm ▸ A0) J8.1 L2 (LY.symm ▸ AY)
        _ ER hbc hnew deg C.ay C.y C.u C.w C.z C.cap C.last QQ YY
    let R := (gridRows .j2 0 B)[w[i].1]'hi
    rw [leafRow_eq_rowLinear .j2 _ w i R (Array.getElem?_eq_getElem hi) x m L (fun _ _ => rfl)]
    apply RS
    have Ebox : Array.ofFn B = #[(B0.1,B0.2),(B1.1,B1.2),(B2.1,B2.2)] := by rfl
    have HR : R ∈ (gridRows .j2 0 B).toList := Array.getElem_mem_toList _
    simpa only [gridRows,buildRows,Ebox] using HR

#print axioms j2_forest_relaxed_feasible

end HTTrees.Exterior
