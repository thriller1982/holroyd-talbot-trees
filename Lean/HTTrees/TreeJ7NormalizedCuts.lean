module

public import HTTrees.TreeJ7GraphCross
public import HTTrees.TreeJ7Capacities

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

/-- Apply the four cross cuts to the actual exterior rank pieces,
then normalize their dimensions and errors by the same P. -/
theorem j7_normalized_graph_cuts {n r : ℕ} (hr : 62≤r) (hn : 2*r-3≤n)
    (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (v : Fin n)
    (a b b' : Fin n→ℚ) {U : Submodule ℚ (E ℚ (Fin n))}
    (hU : U≤degreeSpace G D r) (hUU : WedgeZero U U)
    (hEq : ∀ w, coordinate ℚ v w=0 → contraction b' w=contraction b w)
    (ex : ExactOn (contraction a) (forestSpan G D)) {P : ℚ} (hP : 0<P) :
    let A := (ExteriorAmbient.forestImage G (outsideClosed G D v) a).kernelAgain b
    let B := (ExteriorAmbient.forestKernel G (D.erase v) a).kernelAgain b
    let C := (ExteriorAmbient.forestKernel G D a).kernelAgain b'
    let X := U.map (contraction a)
    let W := CycleSpace (contraction a) U
    let x : Fin 4→ℚ := fun j=>(j7Dim X v b j:ℚ)/P
    let w : Fin 4→ℚ := fun j=>(j7Dim W v b j.rev:ℚ)/P
    let N := (Module.finrank ℚ (X.map (contraction b')):ℚ)/P
    A.HasDepth (2*r-3) → B.HasDepth (2*r-3) → C.HasDepth (2*r-3) →
    B.cutError r (r-3)≤(2/1000000)*P →
    C.cutError (r-2) (r-1)≤(2/1000000)*P →
    ∃ c : Fin 4→ℚ, (∀ j, 0≤c j ∧ c j≤1) ∧
      x 0≤j7XCap A B r P 0 (c 0)+2/1000000 ∧
      x 1≤j7XCap A B r P 1 (c 1) ∧
      x 2≤j7XCap A B r P 2 (c 2) ∧
      x 3≤j7XCap A B r P 3 (c 3) ∧
      w 0≤j7WCap A B r P 0 (1-c 0)+2/1000000 ∧
      w 1≤j7WCap A B r P 1 (1-c 1) ∧
      w 2≤j7WCap A B r P 2 (1-c 2) ∧
      w 3≤j7WCap A B r P 3 (1-c 3) ∧
      N≤j7NCap C r P (c 0)+2/1000000 := by
  intro A B C X W x w N hA hB hC eB eC
  let k := r-2
  have K1 : k-1=r-3 := by dsimp [k]; omega
  have K2 : k+1=r-1 := by dsimp [k]; omega
  have K3 : k+2=r := by dsimp [k]; omega
  have K4 : 2*k+1=2*r-3 := by dsimp [k]; omega
  have hUk : U≤degreeSpace G D (k+2) := K3.symm ▸ hU
  obtain ⟨p0,p1,p2,p3,q0,q1,q2,q3,pN⟩ :=
    j7_graph_piece_memberships G D v a b b' hUk (by dsimp [k]; omega) ex
  obtain ⟨h0,h1,h2,h3,hN⟩ := j7_graph_cross_products G D v a b b' hUk hUU hEq
  obtain ⟨c0,c1,c2,c3,H0,H1,H2,H3,X0,X1,X2,X3,W0,W1,W2,W3,NN⟩ :=
    j7_four_cross_cuts (k:=k) (by dsimp [k]; omega) (K4.symm ▸ hn) A B C
      (K4.symm ▸ hA) (K4.symm ▸ hB) (K4.symm ▸ hC) _ _ _ _ _ _ _ _ _
      p0 p1 p2 p3 q0 q1 q2 q3 pN h0 h1 h2 h3 hN
  simp only [K1,K2,K3] at X0 X1 X2 X3 W0 W1 W2 W3 NN
  let c : Fin 4→ℚ := ![c0,c1,c2,c3]
  have C0 : c 0=c0 := rfl
  have C1 : c 1=c1 := rfl
  have C2 : c 2=c2 := rfl
  have C3 : c 3=c3 := rfl
  have pad {y u e : ℚ} (h : y≤u+e) (he : e≤(2/1000000)*P) :
      y/P≤u/P+2/1000000 := by
    have H := div_le_div_of_nonneg_right (h.trans (add_le_add_right he u)) hP.le
    rwa [add_div,mul_div_cancel_right₀ _ hP.ne'] at H
  refine ⟨c,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    fin_cases j
    · exact H0
    · exact H1
    · exact H2
    · exact H3
  · rw [C0]
    exact (div_le_div_of_nonneg_right X0 hP.le).trans (le_add_of_nonneg_right (by norm_num))
  · rw [C1]
    exact div_le_div_of_nonneg_right X1 hP.le
  · rw [C2]
    exact div_le_div_of_nonneg_right X2 hP.le
  · rw [C3]
    exact div_le_div_of_nonneg_right X3 hP.le
  · rw [C0]
    exact pad W0 eB
  · rw [C1]
    exact div_le_div_of_nonneg_right W1 hP.le
  · rw [C2]
    exact div_le_div_of_nonneg_right W2 hP.le
  · rw [C3]
    exact div_le_div_of_nonneg_right W3 hP.le
  · rw [C0]
    exact pad NN eC

#print axioms j7_normalized_graph_cuts

end HTTrees.Exterior
