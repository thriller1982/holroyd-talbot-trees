module

public import HTTrees.RootedTreeLevels

@[expose] public section

namespace HTTrees.Exterior

open SimpleGraph

variable {V : Type} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

noncomputable def matchingParent (hG : G.IsTree) (root v : V) : V :=
  if h : v=root then root else Classical.choose (existsUnique_lowerNeighbor hG h).exists

theorem matching_parent_spec (hG : G.IsTree) {root v : V} (h : v≠root) :
    G.Adj (matchingParent hG root v) v ∧ G.dist root (matchingParent hG root v)+1=G.dist root v := by
  unfold matchingParent
  rw [dite_eq_right h]
  exact Classical.choose_spec (existsUnique_lowerNeighbor hG h).exists

theorem matching_parent_unique (hG : G.IsTree) {root v w : V} (h : v≠root)
    (hw : G.Adj w v) (hd : G.dist root w+1=G.dist root v) : matchingParent hG root v=w :=
  (existsUnique_lowerNeighbor hG h).unique (matching_parent_spec hG h) ⟨hw,hd⟩

noncomputable def matchingInternalChildren (hG : G.IsTree) (root : V) (D : Finset V) : Finset V :=
  D.filter fun v => v≠root ∧ matchingParent hG root v∈D

/-- Each induced edge corresponds to exactly its farther endpoint
with respect to the ambient tree root. -/
theorem matching_internal_children_card (hG : G.IsTree) (root : V) (D : Finset V) :
    (matchingInternalChildren hG root D).card=(G.induce (↑D : Set V)).edgeSet.ncard := by
  classical
  let J := G.induce (↑D : Set V)
  let C := matchingInternalChildren hG root D
  have E (v : V) (hv : v∈C) : v∈D ∧ v≠root ∧ matchingParent hG root v∈D := Finset.mem_filter.mp hv
  let edge (v : V) (hv : v∈C) : Sym2 (↑D : Set V) :=
    s(⟨v,(E v hv).1⟩,⟨matchingParent hG root v,(E v hv).2.2⟩)
  have card : C.card=J.edgeFinset.card := by
    refine Finset.card_bij edge ?_ ?_ ?_
    · intro v hv
      apply SimpleGraph.mem_edgeFinset.mpr
      exact (J.mem_edgeSet).mpr (matching_parent_spec hG (E v hv).2.1).1.symm
    · intro u hu v hv e
      rcases Sym2.eq_iff.mp e with ⟨a,_⟩|⟨a,b⟩
      · exact congrArg Subtype.val a
      · have au : u=matchingParent hG root v := congrArg Subtype.val a
        have bv : matchingParent hG root u=v := congrArg Subtype.val b
        have h₁ := (matching_parent_spec hG (E u hu).2.1).2
        have h₂ := (matching_parent_spec hG (E v hv).2.1).2
        rw [← au] at h₂
        rw [bv] at h₁
        omega
    · intro q hq
      induction q using Sym2.ind with
      | mk u v =>
        have a : G.Adj (u:V) (v:V) := (J.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp hq)
        have mkEdge {u v : (↑D : Set V)} (a : G.Adj (u:V) (v:V))
            (hd : G.dist root (u:V)+1=G.dist root (v:V)) :
            ∃ w, ∃ hw : w∈C, edge w hw=s(v,u) := by
          have hr : (v:V)≠root := by
            intro eq
            rw [eq,SimpleGraph.dist_self] at hd
            omega
          have eq := matching_parent_unique hG hr a hd
          have hv : (v:V)∈C := Finset.mem_filter.mpr ⟨v.property,hr,eq ▸ u.property⟩
          refine ⟨v,hv,?_⟩
          apply Sym2.eq_iff.mpr
          exact Or.inl ⟨rfl,Subtype.ext eq⟩
        rcases hG.dist_eq_dist_add_one_of_adj root a with hd|hd
        · exact mkEdge a.symm hd.symm
        · obtain ⟨w,hw,eq⟩ := mkEdge a hd.symm
          exact ⟨w,hw,eq.trans (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩))⟩
  rw [card,SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  
theorem matching_core_cross_card (hG : G.IsTree) {root : V} {D : Finset V} (hr : root∈D) :
    ((D.filter fun v => v≠root ∧ matchingParent hG root v∉D).card)+1=
      Nat.card (G.induce (↑D : Set V)).ConnectedComponent := by
  classical
  let C := D.filter fun v => v≠root ∧ matchingParent hG root v∉D
  have X : D.filter (fun v => ¬(v≠root ∧ matchingParent hG root v∈D))=insert root C := by
    ext v
    by_cases h : v=root
    · simp [C,h,hr]
    · simp [C,h,Ne.symm h]
  have F := Finset.card_filter_add_card_filter_not (s:=D) (fun v => v≠root ∧ matchingParent hG root v∈D)
  rw [X,Finset.card_insert_of_notMem (by simp [C])] at F
  have W := matching_internal_children_card hG root D
  have E := (hG.isAcyclic.induce (↑D : Set V)).ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_coe_set_eq,Set.ncard_coe_finset] at E
  change (matchingInternalChildren hG root D).card+(C.card+1)=D.card at F
  rw [← W] at E
  change C.card+1=Nat.card (G.induce (↑D : Set V)).ConnectedComponent
  omega

#print axioms matching_internal_children_card
#print axioms matching_core_cross_card

end HTTrees.Exterior
