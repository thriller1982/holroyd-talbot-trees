module

public import HTTrees.TreeJ7BracketFunctional

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation PowerSeries
open scoped BigOperators PowerSeries

set_option allowUnsafeReducibility true
attribute [local reducible] System.nvar System.groups System.ncut

structure J7BoxBounds (B : GridBox (Fin 4)) (b : Weight→ℕ→ℚ)
    (x : Fin 4→ℚ) (a g₁ Y Θ : ℚ) : Prop where
  x₀ : x 0≤b j7f₀ (B 0).2+2/1000000
  x₁ : x 1≤b j7f₁ (B 1).2
  x₂ : x 2≤b j7f₂ (B 2).2
  x₃ : x 3≤b j7f₃ (B 3).2
  newRank : g₁*a≤b wtT (B 0).2+2/1000000
  total : max Θ Y≤x 0+x 1+x 2+x 3+2/1000000+
    b (crossWeight j7f₃) (4096-(B 0).1)+b (crossWeight j7f₂) (4096-(B 1).1)+
    b (crossWeight j7f₁) (4096-(B 2).1)+b (crossWeight j7f₀) (4096-(B 3).1)
  degreeTotal : Θ≤x 0+x 1+x 2+x 3+2/1000000+
    b (crossWeight j7f₃) (4096-(B 0).1)+b (crossWeight j7f₂) (4096-(B 1).1)+41/100-x 0-x 1

set_option maxHeartbeats 650000 in
/-- The mathematical J7 profile reduces to a feasible packed rational
system. This applies both to ordinary and corrected atom laws. -/
theorem j7_forest_relaxed_feasible {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Finset V} {v : V} (hv : v∈D)
    {r : ℕ} (hr : 62≤r) (i : Fin 6)
    (R : ℚ⟦X⟧) (c : Fin 4→ℚ)
    (x : Fin 4→ℚ) (hx : ∀ i, 0≤x i) (hx' : ∀ i, x i≤1)
    (hP : 0<momentL G D r X)
    (a Y : ℚ) (ha : a=momentL G D r (X^2)/momentL G D r X)
    (hY : Y=j7Measure G D v r R 1 1/momentL G D r X)
    (A0 : 362/1000≤a) (A1 : a≤templateR-(35/100)/(r:ℚ))
    (A2 : momentL G D r (X^3)/momentL G D r X≤(38766/100000)*a)
    (AY : Y≤82/100)
    (hl : ((j4[i.val]?.getD (0,0,0,0)).1:ℚ)/1000≤x 0+x 1+x 2+x 3)
    (hu : x 0+x 1+x 2+x 3≤((j4[i.val]?.getD (0,0,0,0)).2.1:ℚ)/1000)
    (hOld : x 0+x 2≤(((j4[i.val]?.getD (0,0,0,0)).2.2.1:ℚ)/1000)*a)
    (hNew : (((j4[i.val]?.getD (0,0,0,0)).2.2.2:ℚ)/1000)*a≤x 0+x 1+x 2)
    (hD : x 0+x 1≤41/100)
    (hAtoms : ∃ m : Fin 2 × AtomIndex→ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      (∀ j (h : Fin 16), h.val≤14 →
        (∑ a, m (j,a)*normalizedEntry a h)=j7Measure G D v r R j (X^h.val)/momentL G D r X) ∧
      (∑ a : Fin 2 × AtomIndex, m a*normalizedEntry a.2 15)≤1/((r:ℚ)-1))
    (hbox : ∀ B : GridBox (Fin 4), (B.asBox 4096).Contains c →
      J7BoxBounds B (j7BracketMass G D v r R) x a
        (((j4[i.val]?.getD (0,0,0,0)).2.2.2:ℚ)/1000) Y (templateQ0 a+(53/100)/(r:ℚ))) :
    relaxedFeasible .j7 i.val atomColumns c := by
  obtain ⟨m,hm0,hm1,hmM,hmD⟩ := hAtoms
  let L : GroupMoments := fun g j => ∑ a, m (g,a)*normalizedEntry a j
  have E (g : Fin 2) (j : Fin 16) (hj : j.val≤14) :
      L g j = j7MomentLinear G D v r R g (X^j.val) := hmM g j hj
  have Tot (j : Fin 16) (hj : j.val≤14) :
      momentTotal L j=momentL G D r (X*X^j.val)/momentL G D r X := by
    rw [momentTotal,E 0 j hj,E 1 j hj]
    simp only [j7MomentLinear_apply,← add_div]
    have T := j7_measure_total (G:=G) hv (by omega : 0<r) R (X^j.val)
    rw [Fin.sum_univ_two] at T
    rw [T]
  have L0 : momentTotal L 0=1 := by rw [Tot 0 (by decide),Fin.val_zero,pow_zero,mul_one,div_self hP.ne']
  have L1 : momentTotal L 1=a := by
    rw [Tot 1 (by decide),Fin.val_one,pow_one,← pow_two,← ha]
  have L2 : momentTotal L 2≤(38766/100000)*momentTotal L 1 := by
    rw [Tot 2 (by decide),show (2:Fin 16).val=2 by rfl,← pow_succ',L1]
    exact A2
  have LY : L 1 0=Y := by
    rw [E 1 0 (by decide),j7MomentLinear_apply,Fin.val_zero,pow_zero,
      ← hY]
  have LD : momentTotal L 15≤1/((r:ℚ)-1) := by
    rw [Fintype.sum_prod_type,Fin.sum_univ_two] at hmD
    exact hmD
  have J8 := Exterior.j8_relaxation hr LD (L1.symm ▸ A1)
  have ER (f : Weight) (k : ℕ) :
      rowLinear .j7 (bracket .j7 f k) x L=(scale:ℚ)*j7BracketMass G D v r R f k :=
    rowLinear_bracket_functionals .j7 f k x L (j7MomentLinear G D v r R)
      (fun g j => E g j.castSucc (by have := j.isLt; simpa using (show j.val≤14 by omega)))
  refine ⟨?_,x,m,hx,hx',hm0,hm1,?_⟩
  · intro j k H
    cases H.1
  · intro B hB w u hu'
    have C := hbox B hB
    let B0 := B 0
    let B1 := B 1
    let B2 := B 2
    let B3 := B 3
    let b := j7BracketMass G D v r R
    let Q := templateQ0 (momentTotal L 1)+(52/100)*momentTotal L 15
    have HΘ : Q≤templateQ0 a+(53/100)/(r:ℚ) := by
      simpa only [Q,L1] using J8.2
    have Qt := HΘ.trans ((le_max_left _ _).trans C.total)
    have Yt := LY.symm ▸ (le_max_right _ _).trans C.total
    have Qd := HΘ.trans C.degreeTotal
    have Old : x 0+x 2≤(((j4[i.val]?.getD (0,0,0,0)).2.2.1:ℚ)/1000)*momentTotal L 1 :=
      L1.symm ▸ hOld
    have New : (((j4[i.val]?.getD (0,0,0,0)).2.2.2:ℚ)/1000)*momentTotal L 1≤x 0+x 1+x 2 :=
      L1.symm ▸ hNew
    have NR := L1.symm ▸ C.newRank
    have RS : ∀ row ∈ (rowsJ7 i.val #[(B0.1,B0.2),(B1.1,B1.2),(B2.1,B2.2),(B3.1,B3.2)]).toList,
        rowLinear .j7 row x L≤0 :=
      j7_rows_nonpos _ _ _ _ _ _ _ _ _ x L L0 (L1.symm ▸ A0) J8.1 L2 (LY.symm ▸ AY)
        b ER hl hu Old New C.x₀ C.x₁ C.x₂ C.x₃ NR hD Qt Yt Qd
    let row := (gridRows .j7 i.val B)[w[u].1]'hu'
    rw [leafRow_eq_rowLinear .j7 _ w u row (Array.getElem?_eq_getElem hu') x m L (fun _ _ => rfl)]
    apply RS
    have Ebox : Array.ofFn B = #[(B0.1,B0.2),(B1.1,B1.2),(B2.1,B2.2),(B3.1,B3.2)] := by rfl
    have HR : row ∈ (gridRows .j7 i.val B).toList := Array.getElem_mem_toList _
    simpa only [gridRows,buildRows,Ebox] using HR

#print axioms j7_forest_relaxed_feasible

end HTTrees.Exterior
