module

public import HTTrees.TreeMatchingComplete
public import HTTrees.ExteriorPairCover

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem matching_edge_has_chosen_leaves (hG : G.IsTree) (hn : 3≤Fintype.card V)
    (leaf : V → V) (hl : ∀ s∈supportVertices G,LeafAt G (leaf s) s)
    {p q : V} (hp : p∈supportVertices G) (hq : q∈supportVertices G) (a : G.Adj p q) :
    SupportEdge G Finset.univ p q (leaf p) (leaf q) := by
  refine ⟨a,?_,?_,?_,?_⟩
  · exact ⟨Finset.mem_erase.mpr ⟨(hl p hp).1.ne,Finset.mem_univ _⟩,
      fun z hz H => (Finset.mem_erase.mp hz).1 ((hl p hp).2 z H)⟩
  · exact ⟨Finset.mem_erase.mpr ⟨(hl q hq).1.ne,Finset.mem_univ _⟩,
      fun z hz H => (Finset.mem_erase.mp hz).1 ((hl q hq).2 z H)⟩
  · intro E
    exact c1_support_not_leaf hG hn hq (E ▸ hl p hp)
  · intro E
    exact c1_support_not_leaf hG hn hp (E ▸ hl q hq)

theorem matching_expand_chosen_edges (hG : G.IsTree) (hn : 3≤Fintype.card V)
    (leaf : V → V) (hl : ∀ s∈supportVertices G,LeafAt G (leaf s) s)
    {M : Finset (Finset V)} (hm : MatchingOn G (supportVertices G) M) :
    (∀ E∈M,∃ p q,E={p,q} ∧ SupportEdge G Finset.univ p q (leaf p) (leaf q)) ∧
    (↑M : Set (Finset V)).PairwiseDisjoint (fun E=>E∪E.image leaf) := by
  classical
  refine ⟨?_,?_⟩
  · intro E hE
    obtain ⟨p,hp,q,hq,a,e⟩ := hm.1 E hE
    exact ⟨p,q,e,matching_edge_has_chosen_leaves hG hn leaf hl hp hq a⟩
  · intro E hE F hF neq
    have D := hm.2 hE hF neq
    have S {U : Finset V} (hu : U∈M) : U⊆supportVertices G := by
      obtain ⟨p,hp,q,hq,_,rfl⟩ := hm.1 U hu
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact hp
      · exact (Finset.mem_singleton.mp hw).symm ▸ hq
    apply Finset.disjoint_left.mpr
    intro w wE wF
    rcases Finset.mem_union.mp wE with wE|wE <;> rcases Finset.mem_union.mp wF with wF|wF
    · exact Finset.disjoint_left.mp D wE wF
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp wF
      exact c1_support_not_leaf hG hn (S hE wE) (hl q (S hF hq))
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp wE
      exact c1_support_not_leaf hG hn (S hF wF) (hl p (S hE hp))
    · obtain ⟨p,hp,H⟩ := Finset.mem_image.mp wE
      obtain ⟨q,hq,E⟩ := Finset.mem_image.mp wF
      have A : G.Adj (leaf p) q := (H.trans E.symm).symm ▸ (hl q (S hF hq)).1
      have pq := (hl p (S hE hp)).2 q A
      exact Finset.disjoint_left.mp D hp (pq ▸ hq)

#print axioms matching_expand_chosen_edges

end HTTrees.Exterior
