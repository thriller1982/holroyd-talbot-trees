module

public import HTTrees.TreeJ7JumpExclusion
public import HTTrees.TreeJ7NormalizedCuts
public import HTTrees.Section8J4Intervals

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 Separation ExactCover PowerSeries
open scoped PowerSeries BigOperators

/-- An actual second-covector jump on the exterior family contradicts
the J7 certificate. The ambient data cover both ordinary and exceptional
branches, and dimension accounting supplies the full J6 bounds. -/
theorem j7_graph_jump_excluded {n r : ℕ} (hr : 62≤r) (hn : 2*r-3≤n)
    (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) {v : Fin n} (hv : v∈D)
    (α β β' : Fin n→ℚ) {U : Submodule ℚ (E ℚ (Fin n))}
    (hU : U≤degreeSpace G D r) (hUU : WedgeZero U U)
    (hEq : ∀ w, coordinate ℚ v w=0 → contraction β' w=contraction β w)
    (ex : ExactOn (contraction α) (forestSpan G D))
    (hP : 0<momentL G D r X) (hLaurent : momentL G D r 1≤5*momentL G D r X)
    (i : Fin 6) (Q : ℤ⟦X⟧) (a Y : ℚ) (ha : a=momentL G D r (X^2)/momentL G D r X)
    (a0 : 362/1000≤a) (a1 : a≤templateR-(35/100)/(r:ℚ))
    (a2 : momentL G D r (X^3)/momentL G D r X≤(38766/100000)*a) (y1 : Y≤82/100)
    (T : GridCover (Fin (.j7 : System).ncut) Witness)
    (hT : T.valid (certificateCheck .j7 i.val atomColumns) (orderRequired .j7) (unitGrid .j7)) :
    let P := momentL G D r X
    let R := dimensionNormalize (2*r-1) Q
    let S := U.map (contraction α)
    let A := (ExteriorAmbient.forestImage G (outsideClosed G D v) α).kernelAgain β
    let B := (ExteriorAmbient.forestKernel G (D.erase v) α).kernelAgain β
    let C := (ExteriorAmbient.forestKernel G D α).kernelAgain β'
    let row := j4[i.val]?.getD (0,0,0,0)
    A.HasDepth (2*r-3) → B.HasDepth (2*r-3) → C.HasDepth (2*r-3) →
    A.normalization (2*r-3)=forestH G (outsideClosed G D v) (2*r-1:ℤ)-R →
    B.normalization (2*r-3)=forestH G (D.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q) →
    C.normalization (2*r-3)=forestH G D (2*r-1:ℤ) →
    B.cutError r (r-3)≤(2/1000000)*P →
    C.cutError (r-2) (r-1)≤(2/1000000)*P →
    (row.1:ℚ)/1000≤(Module.finrank ℚ S:ℚ)/P →
    (Module.finrank ℚ S:ℚ)/P≤(row.2.1:ℚ)/1000 →
    (Module.finrank ℚ (S.map (contraction β)):ℚ)/P≤((row.2.2.1:ℚ)/1000)*a →
    ((row.2.2.2:ℚ)/1000)*a≤(Module.finrank ℚ (S.map (contraction β')):ℚ)/P →
    (Module.finrank ℚ (U.map (coordinate ℚ v)):ℚ)/P≤41/100 →
    max (templateQ0 a+(53/100)/(r:ℚ)) Y≤(Module.finrank ℚ U:ℚ)/P →
    Y=j7Measure G D v r R 1 1/P →
    (∃ m : Fin 2 × AtomIndex→ℚ, (∀ a,0≤m a) ∧ (∑ a,m a=1) ∧
      (∀ j (h : Fin 16), h.val≤14 →
        (∑ a, m (j,a)*normalizedEntry a h)=j7Measure G D v r R j (X^h.val)/P) ∧
      (∑ a : Fin 2 × AtomIndex, m a*normalizedEntry a.2 15)≤1/((r:ℚ)-1)) →
    False := by
  intro P R S A B C row hA hB hC nA nB nC eB eC hL hU' hOld hNew hDeg hMass hY hAtoms
  let W := CycleSpace (contraction α) U
  let x : Fin 4→ℚ := fun j=>(j7Dim S v β j:ℚ)/P
  let w : Fin 4→ℚ := fun j=>(j7Dim W v β j.rev:ℚ)/P
  obtain ⟨c,hc,x0,x1,x2,x3,w0,w1,w2,w3,nw⟩ :=
    j7_normalized_graph_cuts hr hn G D v α β β' hU hUU hEq ex hP hA hB hC eB eC
  obtain ⟨hs,ht,ho,hN,hd⟩ := j7_rank_accounting U v α β β' hEq
  have E {l u : ℕ} (h : l≤u) : (l:ℚ)/P≤(u:ℚ)/P :=
    div_le_div_of_nonneg_right (by exact_mod_cast h) hP.le
  have sq := congrArg (fun z : ℕ => (z:ℚ)/P) hs
  have tq := congrArg (fun z : ℕ => (z:ℚ)/P) ht
  have oq := E ho
  have nq := E hN
  have dq := E hd
  simp only [Nat.cast_add,add_div] at sq tq oq nq dq
  change x 0+x 1+x 2+x 3=(Module.finrank ℚ S:ℚ)/P at sq
  change x 0+x 1+x 2+x 3+w 0+w 1+w 2+w 3=(Module.finrank ℚ U:ℚ)/P at tq
  change x 0+x 2≤_ at oq
  change _≤x 0+x 1+x 2 at nq
  change x 0+x 1+w 2+w 3≤_ at dq
  have hx (j : Fin 4) : 0≤x j := div_nonneg (by positivity) hP.le
  have hw (j : Fin 4) : 0≤w j := div_nonneg (by positivity) hP.le
  have hx1 (j : Fin 4) : x j≤1 := by
    have H := sq.trans_le hU'
    have hb : (row.2.1:ℚ)/1000≤1 := by
      change ((j4[i.val]?.getD (0,0,0,0)).2.1:ℚ)/1000≤1
      fin_cases i <;> decide +kernel
    fin_cases j
    · change x 0≤1
      linarith only [H,hb,hx 0,hx 1,hx 2,hx 3]
    · change x 1≤1
      linarith only [H,hb,hx 0,hx 1,hx 2,hx 3]
    · change x 2≤1
      linarith only [H,hb,hx 0,hx 1,hx 2,hx 3]
    · change x 3≤1
      linarith only [H,hb,hx 0,hx 1,hx 2,hx 3]
  have NL := sq.symm ▸ hL
  have NU := sq.symm ▸ hU'
  exact j7_jump_excluded_of_cover hv hr hn i A B C Q hA hB hC nA nB nC hP hLaurent
    c x w hc hw hx hx1 a Y ha a0 a1 a2 y1 NL NU (oq.trans hOld) (hNew.trans nq) T hT
    hY hAtoms x0 x1 x2 x3 w0 w1 w2 w3 (hNew.trans nw) (tq.symm ▸ hMass) (dq.trans hDeg)

#print axioms j7_graph_jump_excluded

end HTTrees.Exterior
