module

public import HTTrees.TreeRootedComponentCount
public import HTTrees.TreeSupportMatchingReduction
public import HTTrees.TreeSupportComponentBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

noncomputable def matchingCore (G : SimpleGraph V) : Finset V :=
  Finset.univ \ (supportVertices G ∪ c1TreeLeaves G)

noncomputable def matchingTerminalSupports (G : SimpleGraph V) : Finset V := by
  classical
  exact (supportVertices G).filter fun v =>
    (leavesAt G Finset.univ v).card=1 ∧
      ∃ c∈matchingCore G, (fractionalNeighbors G v \ c1TreeLeaves G)={c}

theorem matching_core_mem {v : V} :
    v∈matchingCore G ↔ v∉supportVertices G ∧ v∉c1TreeLeaves G := by
  simp [matchingCore]

theorem matching_leaves_mem {v : V} : v∈c1TreeLeaves G ↔ ∃ w, LeafAt G v w := by
  constructor
  · intro h
    obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_,ha,hu⟩ := mem_leavesAt.mp hw
    exact ⟨w,ha,fun z hz => hu z (Finset.mem_univ _) hz⟩
  · rintro ⟨w,hw⟩
    exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,
      mem_leavesAt.mpr ⟨Finset.mem_univ _,hw.1,fun z _ => hw.2 z⟩⟩

theorem matching_nonleaf_parent (hG : G.IsTree) {root v : V}
    (hroot : root∉c1TreeLeaves G) (hv : v≠root) : matchingParent hG root v∉c1TreeLeaves G := by
  intro H
  obtain ⟨w,hw⟩ := matching_leaves_mem.mp H
  have P := matching_parent_spec hG hv
  have eq := hw.2 v P.1
  subst w
  have hn : matchingParent hG root v≠root := fun h => hroot (h ▸ H)
  have Q := matching_parent_spec hG hn
  have K := hw.2 _ Q.1.symm
  rw [K] at Q
  omega

theorem matching_internal_children_le_subsetEdges (hG : G.IsTree) (root : V) (D : Finset V) :
    (matchingInternalChildren hG root D).card≤(subsetEdges G D).card := by
  classical
  let f (v : V) : Finset V := {v,matchingParent hG root v}
  apply Finset.card_le_card_of_injOn f
  · intro v hv
    obtain ⟨vD,vr,pD⟩ := Finset.mem_filter.mp hv
    have H := matching_parent_spec hG vr
    exact Finset.mem_biUnion.mpr ⟨v,vD,Finset.mem_image.mpr
      ⟨_,Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr H.1.symm,pD⟩,rfl⟩⟩
  · intro v hv w hw eq
    obtain ⟨vD,vr,pD⟩ := Finset.mem_filter.mp hv
    obtain ⟨wD,wr,qD⟩ := Finset.mem_filter.mp hw
    have hp := matching_parent_spec hG vr
    have hq := matching_parent_spec hG wr
    have vw : v∈f w := by rw [← eq]; simp [f]
    have wv : w∈f v := by rw [eq]; simp [f]
    simp only [f,Finset.mem_insert,Finset.mem_singleton] at vw wv
    rcases vw with h|h
    · exact h
    · rcases wv with e|e
      · exact e.symm
      · rw [← h] at hq
        rw [← e] at hp
        omega

/-- Root the tree in the core. Nonterminal one-leaf supports are
charged either to an outgoing internal child or to a support parent. -/
theorem matching_terminal_incidence (hG : G.IsTree) {root : V}
    (hr : root∈matchingCore G) (hL : ∀ v,(leavesAt G Finset.univ v).card≤2) :
    (supportVertices G).card+1≤
      (matchingTerminalSupports G).card+(c1DoubleSupports G).card+
      Nat.card (G.induce (↑(matchingCore G) : Set V)).ConnectedComponent+
      2*(subsetEdges G (supportVertices G)).card := by
  classical
  let S := supportVertices G
  let C := matchingCore G
  let L := c1TreeLeaves G
  let parent := matchingParent hG root
  let CS := matchingInternalChildren hG root S
  let CC := C.filter fun v => v≠root ∧ parent v∉C
  let X := (S∪C).filter fun v => v≠root ∧ parent v∈S
  have hrL : root∉L := (matching_core_mem.mp hr).2
  have hrS : root∉S := (matching_core_mem.mp hr).1
  have coverNonleaf (v : V) (hv : v∉L) : v∈S∪C := by
    by_cases h : v∈S
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (matching_core_mem.mpr ⟨h,hv⟩)
  have CX : X⊆CS∪CC := by
    intro v hv
    obtain ⟨hU,hvr,hP⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_union.mp hU with hS|hC
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS,hvr,hP⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hC,hvr,fun p => (matching_core_mem.mp p).1 hP⟩)
  have CX' : X.card≤CS.card+CC.card := (Finset.card_le_card CX).trans (Finset.card_union_le _ _)
  have Z : CC.card+1=Nat.card (G.induce (↑C : Set V)).ConnectedComponent := matching_core_cross_card hG hr
  have Sbound : CS.card≤(subsetEdges G S).card := matching_internal_children_le_subsetEdges hG root S
  let T := matchingTerminalSupports G
  let D := c1DoubleSupports G
  have Cov : S⊆((T∪D)∪(X.image parent))∪CS := by
    intro v hv
    by_cases hd : v∈D
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hd))
    by_cases hc : v∈X.image parent
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hc)
    by_cases hs : v∈CS
    · exact Finset.mem_union_right _ hs
    have vr : v≠root := fun e => hrS (e ▸ hv)
    have hpar := matching_parent_spec hG vr
    have vL : (leavesAt G Finset.univ v).card=1 := by
      have P := c1_mem_support_iff_card_pos.mp hv
      have Q := hL v
      have R : (leavesAt G Finset.univ v).card≠2 := fun E => hd (Finset.mem_filter.mpr ⟨hv,E⟩)
      omega
    have pc : parent v∈C := by
      refine matching_core_mem.mpr ⟨?_,matching_nonleaf_parent hG hrL vr⟩
      intro hp
      exact hs (Finset.mem_filter.mpr ⟨hv,vr,hp⟩)
    have J : (fractionalNeighbors G v \ L)={parent v} := by
      ext w
      constructor
      · intro wN
        obtain ⟨hN,hL⟩ := Finset.mem_sdiff.mp wN
        have a := mem_fractionalNeighbors.mp hN
        rcases hG.dist_eq_dist_add_one_of_adj root a with E|E
        · exact Finset.mem_singleton.mpr (matching_parent_unique hG vr a.symm E.symm).symm
        · have wr : w≠root := by
            intro eq
            rw [eq,SimpleGraph.dist_self] at E
            omega
          have pe := matching_parent_unique hG wr a E.symm
          have wX : w∈X := Finset.mem_filter.mpr ⟨coverNonleaf w hL,wr,by change matchingParent hG root w∈S; rwa [pe]⟩
          exact (hc (Finset.mem_image.mpr ⟨w,wX,pe⟩)).elim
      · intro wP
        obtain rfl := Finset.mem_singleton.mp wP
        exact Finset.mem_sdiff.mpr ⟨mem_fractionalNeighbors.mpr hpar.1.symm,(matching_core_mem.mp pc).2⟩
    have ht : v∈T := Finset.mem_filter.mpr ⟨hv,vL,parent v,pc,J⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
  have A := Finset.card_le_card Cov
  have U₁ : (T∪D).card≤T.card+D.card := Finset.card_union_le _ _
  have U₂ : ((T∪D)∪X.image parent).card≤(T∪D).card+(X.image parent).card := Finset.card_union_le _ _
  have U₃ : (((T∪D)∪X.image parent)∪CS).card≤((T∪D)∪X.image parent).card+CS.card := Finset.card_union_le _ _
  have Xcard : (X.image parent).card≤X.card := Finset.card_image_le
  change S.card+1≤T.card+D.card+Nat.card (G.induce (↑C : Set V)).ConnectedComponent+2*(subsetEdges G S).card
  omega

#print axioms matching_terminal_incidence

end HTTrees.Exterior
