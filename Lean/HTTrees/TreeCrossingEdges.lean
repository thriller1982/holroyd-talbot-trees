module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def crossingEdges (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => ¬e.toFinset⊆S ∧ ¬e.toFinset⊆Sᶜ)

private theorem edge_card_eq {W : Type*} [Fintype W] (H : SimpleGraph W) :
    (by classical exact H.edgeFinset.card)=H.edgeSet.ncard := by
  classical
  rw [SimpleGraph.edgeFinset,← Set.ncard_eq_toFinset_card']

/-- Partition the edge set into edges internal to either side and crossing edges. -/
theorem crossingEdges_card_partition (G : SimpleGraph V) (S : Finset V) :
    (crossingEdges G S).card+
      (G.induce (↑S : Set V)).edgeSet.ncard+
      (G.induce (↑(Sᶜ : Finset V) : Set V)).edgeSet.ncard=
      G.edgeSet.ncard := by
  classical
  let A := G.edgeFinset.filter (fun e => e.toFinset⊆S)
  let B := G.edgeFinset.filter (fun e => e.toFinset⊆Sᶜ)
  let C := crossingEdges G S
  have E1 : A.card=(G.induce (↑S : Set V)).edgeSet.ncard := by
    rw [← edge_card_eq (G.induce (↑S : Set V))]
    exact G.card_filter_edgeFinset_toFinset_subset S
  have E2 : B.card=(G.induce (↑(Sᶜ : Finset V) : Set V)).edgeSet.ncard := by
    rw [← edge_card_eq (G.induce (↑(Sᶜ : Finset V) : Set V))]
    exact G.card_filter_edgeFinset_toFinset_subset Sᶜ
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e ha hb
    obtain ⟨x,hx⟩ := e.toFinset_nonempty
    exact (Finset.mem_compl.mp ((Finset.mem_filter.mp hb).2 hx)) ((Finset.mem_filter.mp ha).2 hx)
  have hc : Disjoint (A∪B) C := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    have H := (Finset.mem_filter.mp hf).2
    exact (Finset.mem_union.mp he).elim (fun ha => H.1 (Finset.mem_filter.mp ha).2)
      (fun hb => H.2 (Finset.mem_filter.mp hb).2)
  have hE : A∪B∪C=G.edgeFinset := by
    ext e
    by_cases h1 : e.toFinset⊆S <;> by_cases h2 : e.toFinset⊆Sᶜ <;>
      simp [A,B,C,crossingEdges,h1,h2]
  rw [← E1,← E2,← edge_card_eq G,← hE,
    Finset.card_union_of_disjoint hc,Finset.card_union_of_disjoint hAB]
  change C.card+A.card+B.card=A.card+B.card+C.card
  omega

/-- Additive form of the edge-count identity in the tree vanishing argument. -/
theorem crossingEdges_card_add_one_eq_components {G : SimpleGraph V} (hG : G.IsTree) (S : Finset V) :
    (crossingEdges G S).card+1 =
      Nat.card (G.induce (↑S : Set V)).ConnectedComponent+
      Nat.card (G.induce (↑(Sᶜ : Finset V) : Set V)).ConnectedComponent := by
  have HA := (hG.isAcyclic.induce (↑S : Set V)).ncard_edgeSet_add_card_connectedComponent
  have HB := (hG.isAcyclic.induce (↑(Sᶜ : Finset V) : Set V)).ncard_edgeSet_add_card_connectedComponent
  have HT := hG.ncard_edgeSet_add_one
  have HC := crossingEdges_card_partition G S
  have Hcard (T : Finset V) : Nat.card (↑T : Set V)=T.card := by
    change Nat.card ↥T=T.card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [Hcard] at HA HB
  have E : S.card+(Sᶜ : Finset V).card=Nat.card V := by
    rw [Finset.card_compl,Nat.card_eq_fintype_card]
    have H := Finset.card_le_univ S
    omega
  omega

/-- Each component meeting a specified anchor set consumes at most
one anchor in the component count. -/
theorem induced_components_le_anchor_card (G : SimpleGraph V) {S B : Finset V}
    (hB : B⊆S) (hmeet : ∀ x∈S, x∈B ∨ ∃ b∈B, G.Adj b x) :
    Nat.card (G.induce (↑S : Set V)).ConnectedComponent≤B.card := by
  let f (b : B) : (G.induce (↑S : Set V)).ConnectedComponent :=
    (G.induce (↑S : Set V)).connectedComponentMk ⟨b.val,hB b.property⟩
  have Hf : Function.Surjective f := by
    intro c
    obtain ⟨x,rfl⟩ := SimpleGraph.ConnectedComponent.exists.mp (show ∃ z, z=c from ⟨c,rfl⟩)
    rcases hmeet x.val x.property with h | ⟨b,hb,hbx⟩
    · exact ⟨⟨x.val,h⟩,rfl⟩
    · exact ⟨⟨b,hb⟩,SimpleGraph.ConnectedComponent.sound (show (G.induce (↑S : Set V)).Adj ⟨b,hB hb⟩ x from hbx).reachable⟩
  exact (Nat.card_le_card_of_surjective f Hf).trans_eq (by rw [Nat.card_eq_fintype_card,Fintype.card_coe])

#print axioms crossingEdges_card_add_one_eq_components
#print axioms induced_components_le_anchor_card

end HTTrees
