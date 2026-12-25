module

public import HTTrees.TreeTerminalSupportCounting

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem matching_leaf_card_eq_support_add_double (hL : ∀ v,(leavesAt G Finset.univ v).card≤2) :
    (c1TreeLeaves G).card=(supportVertices G).card+(c1DoubleSupports G).card := by
  classical
  rw [c1TreeLeaves_card]
  have E (v : V) (hv : v∈supportVertices G) :
      (leavesAt G Finset.univ v).card=1+(if (leavesAt G Finset.univ v).card=2 then 1 else 0) := by
    have B := c1_mem_support_iff_card_pos.mp hv
    have C := hL v
    split <;> omega
  rw [Finset.sum_congr rfl E,Finset.sum_add_distrib,Finset.sum_const, nsmul_eq_mul, mul_one,← Finset.card_filter]
  rfl

theorem matching_support_leaf_disjoint (hG : G.IsTree) (hn : 3≤Fintype.card V) :
    Disjoint (supportVertices G) (c1TreeLeaves G) := by
  apply Finset.disjoint_left.mpr
  intro v hv hL
  obtain ⟨w,hw⟩ := matching_leaves_mem.mp hL
  exact c1_support_not_leaf hG hn hv hw

/-- At high order a tree with at most nine edges on supports and at
most two leaves at each support must have a core vertex. -/
theorem matching_core_nonempty_of_sparse (hG : G.IsTree) (hn : 31≤Fintype.card V)
    (hL : ∀ v,(leavesAt G Finset.univ v).card≤2)
    (hSparse : (subsetEdges G (supportVertices G)).card≤9) : (matchingCore G).Nonempty := by
  classical
  by_contra h
  have E : matchingCore G=∅ := Finset.not_nonempty_iff_eq_empty.mp h
  let S := supportVertices G
  let L := c1TreeLeaves G
  have U : (Finset.univ : Finset V)=S∪L := by
    apply Finset.Subset.antisymm _ (Finset.subset_univ _)
    intro w _
    by_contra H
    exact h ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,H⟩⟩
  have hS : S.Nonempty := by
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x⟩ := ‹Nonempty V›
    rcases Finset.mem_union.mp (show x∈S∪L from U ▸ Finset.mem_univ x) with hx|hx
    · exact ⟨x,hx⟩
    · obtain ⟨y,hy⟩ := matching_leaves_mem.mp hx
      exact ⟨y,mem_supportVertices.mpr ⟨x,hy⟩⟩
  obtain ⟨root,hr⟩ := hS
  have hrL : root∉L := fun H => (Finset.disjoint_left.mp (matching_support_leaf_disjoint hG (by omega))) hr H
  have P : S.erase root⊆matchingInternalChildren hG root S := by
    intro w hw
    obtain ⟨hwr,hwS⟩ := Finset.mem_erase.mp hw
    have hp : matchingParent hG root w∈S := by
      have K : matchingParent hG root w∈S∪L := U ▸ Finset.mem_univ _
      exact (Finset.mem_union.mp K).resolve_right (matching_nonleaf_parent hG hrL hwr)
    exact Finset.mem_filter.mpr ⟨hwS,hwr,hp⟩
  have M := (Finset.card_le_card P).trans (matching_internal_children_le_subsetEdges hG root S)
  rw [Finset.card_erase_of_mem hr] at M
  have H := matching_leaf_card_eq_support_add_double hL
  have D : (c1DoubleSupports G).card≤S.card := Finset.card_le_card (Finset.filter_subset _ _)
  have NC := Finset.card_union_le S L
  rw [← U,Finset.card_univ] at NC
  change L.card=S.card+(c1DoubleSupports G).card at H
  change (subsetEdges G S).card≤9 at hSparse
  omega

/-- M3 on the actual finite tree: terminal one-leaf supports plus
three halves of the two-leaf supports are bounded from below. -/
theorem matching_terminal_support_bound (hG : G.IsTree) {r : ℕ}
    (hm : MinRankOn G Finset.univ (2*r))
    (hL : ∀ v,(leavesAt G Finset.univ v).card≤2)
    (hN : 31≤Fintype.card V) (hSparse : (subsetEdges G (supportVertices G)).card≤9) :
    2*(r:ℚ)-2*((Fintype.card V:ℚ)-4*r)+1-2*(subsetEdges G (supportVertices G)).card≤
      (matchingTerminalSupports G).card+(3/2)*(c1DoubleSupports G).card := by
  classical
  obtain ⟨root,hr⟩ := matching_core_nonempty_of_sparse hG hN hL hSparse
  let A := supportVertices G ∪ c1TreeLeaves G
  let B : Set V := {v | v∉A}
  let J := G.induce B
  let m := ∑ c : J.ConnectedComponent, matchingCoreMass c.supp.ncard
  have hA (v : V) (hv : v∈A) : ∃ w∈A,G.Adj v w := by
    rcases Finset.mem_union.mp hv with h|h
    · obtain ⟨w,hw⟩ := mem_supportVertices.mp h
      exact ⟨w,Finset.mem_union_right _ (matching_leaves_mem.mpr ⟨v,hw⟩),hw.1.symm⟩
    · obtain ⟨w,hw⟩ := matching_leaves_mem.mp h
      exact ⟨w,Finset.mem_union_left _ (mem_supportVertices.mpr ⟨v,hw⟩),hw.1⟩
  have hC (v : V) (hv : v∉A) : ∃ u w, u≠w ∧ G.Adj v u ∧ G.Adj v w := by
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u,hu⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
    have H : ¬ LeafAt G v u := by
      intro J
      exact hv (Finset.mem_union_right _ (matching_leaves_mem.mpr ⟨u,J⟩))
    have R : ¬ ∀ w, G.Adj v w → w=u := fun J => H ⟨hu,J⟩
    push Not at R
    obtain ⟨w,hw,hne⟩ := R
    exact ⟨u,w,hne.symm,hu,hw⟩
  obtain ⟨P,Q⟩ := matching_component_budget hG root hm A hA hC
  change (2*r:ℚ)≤(A.card:ℚ)/2+m at P
  change (Nat.card J.ConnectedComponent:ℚ)+m≤2*((Fintype.card V:ℚ)-4*r) at Q
  have T := matching_terminal_incidence hG hr hL
  have EC : (↑(matchingCore G):Set V)=B := by
    ext v
    simp [matchingCore,B,A]
  rw [EC] at T
  have T' : ((supportVertices G).card:ℚ)+1≤(matchingTerminalSupports G).card+(c1DoubleSupports G).card+
      Nat.card J.ConnectedComponent+2*(subsetEdges G (supportVertices G)).card := by exact_mod_cast T
  have aCard : A.card=2*(supportVertices G).card+(c1DoubleSupports G).card := by
    have E := Finset.card_union_of_disjoint (matching_support_leaf_disjoint hG (by omega))
    change A.card=(supportVertices G).card+(c1TreeLeaves G).card at E
    rw [matching_leaf_card_eq_support_add_double hL] at E
    omega
  have aQ : (A.card:ℚ)=2*(supportVertices G).card+(c1DoubleSupports G).card := by exact_mod_cast aCard
  linarith only [P,Q,T',aQ]

#print axioms matching_terminal_support_bound

end HTTrees.Exterior
