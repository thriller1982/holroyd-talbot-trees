module

public import HTTrees.TreeBranchDomains

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable abbrev rootedComponent (G : SimpleGraph V) (v : V) (c : BranchIndex G v) : Finset V :=
  componentDomain G (Finset.univ.erase v) c

theorem rootedComponent_no_cross {v : V} {c d : BranchIndex G v} (hcd : c≠d)
    {x y : V} (hx : x∈rootedComponent G v c) (hy : y∈rootedComponent G v d) : ¬ G.Adj x y := by
  intro h
  exact Finset.disjoint_left.mp (componentDomain_disjoint hcd) hx
    (componentDomain_closed hy (mem_componentDomain.mp hx).choose h.symm)

noncomputable def rootedTransitionComponent (hG : G.IsTree) (v w : V) (E : Finset V)
    (c : BranchIndex G v) : Finset V := by
  classical
  exact if branchCenter hG v c=w then outsideClosed G (rootedComponent G v c) w
    else if branchCenter hG v c∈E then (rootedComponent G v c).erase (branchCenter hG v c)
      else rootedComponent G v c

theorem rootedTransitionComponent_subset (hG : G.IsTree) (v w : V) (E : Finset V)
    (c : BranchIndex G v) : rootedTransitionComponent hG v w E c⊆rootedComponent G v c := by
  classical
  rw [rootedTransitionComponent]
  split
  · exact fun x hx => (mem_outsideClosed.mp hx).1
  · split
    · exact Finset.erase_subset _ _
    · exact le_rfl

theorem rootedTransitionComponent_eq_inter (hG : G.IsTree) {v w : V} (hvw : G.Adj v w)
    {E : Finset V} (hwE : w∉E) (hE : ∀ x∈E, G.Adj v x) (c : BranchIndex G v) :
    rootedTransitionComponent hG v w E c =
      rootedComponent G v c ∩ (outsideClosed G Finset.univ w \ E) := by
  classical
  ext x
  rw [rootedTransitionComponent,Finset.mem_inter,Finset.mem_sdiff,mem_outsideClosed]
  by_cases hc : branchCenter hG v c=w
  · rw [if_pos hc,mem_outsideClosed]
    have hw : w∈rootedComponent G v c := hc ▸ (branchCenter_mem hG v c).1
    have hd := branch_neighbor_subset_erase hG hvw hw hE hwE
    exact ⟨fun ⟨hx,hne,hn⟩ => ⟨hx,⟨⟨Finset.mem_univ _,hne,hn⟩,
      (fun he => Finset.disjoint_left.mp hd hx he)⟩⟩,fun ⟨hx,⟨⟨_,hne,hn⟩,_⟩⟩ => ⟨hx,hne,hn⟩⟩
  · rw [if_neg hc]
    have hW : w∈(Finset.univ : Finset V).erase v :=
      Finset.mem_erase.mpr ⟨hvw.ne.symm,Finset.mem_univ _⟩
    let d : BranchIndex G v := (G.induce (↑((Finset.univ : Finset V).erase v) : Set V)).connectedComponentMk ⟨w,hW⟩
    have hwD : w∈rootedComponent G v d := mem_componentDomain.mpr ⟨hW,rfl⟩
    have hcd : c≠d := fun e => hc (e.symm ▸ (branch_neighbor_eq_center hG v hwD hvw).symm)
    have H (hx : x∈rootedComponent G v c) : x≠w ∧ ¬ G.Adj w x :=
      ⟨fun e => Finset.disjoint_left.mp (componentDomain_disjoint hcd) hx (e.symm ▸ hwD),
        fun e => rootedComponent_no_cross hcd hx hwD e.symm⟩
    have H' (hx : x∈rootedComponent G v c) (hxe : x∈E) : x=branchCenter hG v c :=
      branch_neighbor_eq_center hG v hx (hE x hxe)
    by_cases he : branchCenter hG v c∈E
    · rw [if_pos he,Finset.mem_erase]
      exact ⟨fun ⟨hneq,hx⟩ => ⟨hx,⟨⟨Finset.mem_univ _,(H hx).1,(H hx).2⟩,
        fun hxe => hneq (H' hx hxe)⟩⟩,
        fun ⟨hx,_,hnE⟩ => ⟨fun e => hnE (e.symm ▸ he),hx⟩⟩
    · rw [if_neg he]
      exact ⟨fun hx => ⟨hx,⟨⟨Finset.mem_univ _,(H hx).1,(H hx).2⟩,
        fun hxe => he ((H' hx hxe) ▸ hxe)⟩⟩,And.left⟩

theorem rootedTransitionComponent_partition (hG : G.IsTree) {v w : V} (hvw : G.Adj v w)
    {E : Finset V} (hwE : w∉E) (hE : ∀ x∈E, G.Adj v x) [Fintype (BranchIndex G v)] :
    outsideClosed G Finset.univ w \ E =
      (Finset.univ : Finset (BranchIndex G v)).biUnion (rootedTransitionComponent hG v w E) := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · intro hx
    have E' := mem_outsideClosed.mp (Finset.mem_sdiff.mp hx).1
    have hxH : x∈(Finset.univ : Finset V).erase v :=
      Finset.mem_erase.mpr ⟨fun e => E'.2.2 (e.symm ▸ hvw.symm),Finset.mem_univ _⟩
    let c : BranchIndex G v := (G.induce (↑((Finset.univ : Finset V).erase v) : Set V)).connectedComponentMk ⟨x,hxH⟩
    refine ⟨c,Finset.mem_univ _,?_⟩
    rw [rootedTransitionComponent_eq_inter hG hvw hwE hE]
    exact Finset.mem_inter.mpr ⟨mem_componentDomain.mpr ⟨hxH,rfl⟩,hx⟩
  · rintro ⟨c,_,hx⟩
    rw [rootedTransitionComponent_eq_inter hG hvw hwE hE] at hx
    exact (Finset.mem_inter.mp hx).2

#print axioms rootedTransitionComponent_partition

end HTTrees
