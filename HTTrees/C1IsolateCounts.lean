module

public import HTTrees.C1NormalizedMoments
public import HTTrees.RootedTreeLevels

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem leavesAt_pairwise_disjoint (G : SimpleGraph V) (D : Finset V) :
    (↑D : Set V).PairwiseDisjoint (leavesAt G D) := by
  intro u hu w hw h
  apply Finset.disjoint_left.mpr
  intro y hyv hyw
  exact h ((mem_leavesAt.mp hyv).2.2 w hw (mem_leavesAt.mp hyw).2.1).symm

theorem tree_isolated_link_leaves {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 2≤Fintype.card V) (v : V) :
    isolatedOn G (outsideClosed G Finset.univ v) =
      ((fractionalNeighbors G v).biUnion (leavesAt G Finset.univ)).erase v := by
  classical
  let inst : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,hvu,hxU⟩ := isolated_link_mem_supportLeaves hG.isAcyclic hx
      (fun z _ => by
        obtain ⟨u,hu⟩ := hG.connected.preconnected.exists_adj_of_nontrivial z
        exact ⟨u,Finset.mem_univ _,hu⟩)
    exact Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp (mem_isolatedOn.mp hx).1).2.1,
      Finset.mem_biUnion.mpr ⟨u,mem_fractionalNeighbors.mpr hvu,hxU⟩⟩
  · intro hx
    obtain ⟨hxv,hxu⟩ := Finset.mem_erase.mp hx
    obtain ⟨u,hu,hxU⟩ := Finset.mem_biUnion.mp hxu
    have H := mem_fractionalNeighbors.mp hu
    obtain ⟨hxD,hxu,Uni⟩ := mem_leavesAt.mp hxU
    refine mem_isolatedOn.mpr ⟨mem_outsideClosed.mpr ⟨hxD,hxv,fun h => H.ne (Uni v (Finset.mem_univ _) h.symm)⟩,?_⟩
    intro w hw hadj
    have E := Uni w (Finset.mem_univ _) hadj
    exact (mem_outsideClosed.mp hw).2.2 (by simpa only [E] using H)

theorem c1_isolated_link_card_bound {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 2≤Fintype.card V) (v : V) :
    (isolatedOn G (outsideClosed G Finset.univ v)).card ≤
      ∑ w∈fractionalNeighbors G v,(leavesAt G Finset.univ w).card := by
  rw [tree_isolated_link_leaves hG hn]
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_biUnion_le

theorem c1_isolated_link_card_eq {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 2≤Fintype.card V) {v : V} (hv : ∀ w, ¬ LeafAt G v w) :
    (isolatedOn G (outsideClosed G Finset.univ v)).card =
      ∑ w∈fractionalNeighbors G v,(leavesAt G Finset.univ w).card := by
  rw [tree_isolated_link_leaves hG hn,Finset.erase_eq_of_notMem,Finset.card_biUnion]
  · intro u hu w hw hn
    exact leavesAt_pairwise_disjoint G Finset.univ (Finset.mem_univ u) (Finset.mem_univ w) hn
  · intro h
    obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_,ha,hu⟩ := mem_leavesAt.mp hw
    exact hv w ⟨ha,fun z hz => hu z (Finset.mem_univ _) hz⟩

theorem c1_isolated_link_le_support_neighbors {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 2≤Fintype.card V) (v : V) {b : ℕ}
    (hB : ∀ w∈fractionalNeighbors G v,(leavesAt G Finset.univ w).card≤b) :
    (isolatedOn G (outsideClosed G Finset.univ v)).card ≤
      b*((fractionalNeighbors G v)∩supportVertices G).card := by
  apply (c1_isolated_link_card_bound hG hn v).trans
  have E : ∑ w∈fractionalNeighbors G v,(leavesAt G Finset.univ w).card =
      ∑ w∈(fractionalNeighbors G v)∩supportVertices G,(leavesAt G Finset.univ w).card := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro w hw h
    have hS : w∉supportVertices G := fun hS => h (Finset.mem_inter.mpr ⟨hw,hS⟩)
    have hEmpty : leavesAt G Finset.univ w=∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨y,hy⟩
      obtain ⟨_,ha,hU⟩ := mem_leavesAt.mp hy
      exact hS (mem_supportVertices.mpr ⟨y,ha,fun z hz => hU z (Finset.mem_univ _) hz⟩)
    simp [hEmpty]
  rw [E]
  have F := Finset.sum_le_sum (s:=(fractionalNeighbors G v)∩supportVertices G)
    (f:=fun w => (leavesAt G Finset.univ w).card) (g:=fun _ => b)
    (fun w hw => hB w (Finset.mem_inter.mp hw).1)
  simpa [mul_comm] using F

theorem tree_neighbor_incidence_excess {G : SimpleGraph V} (hG : G.IsTree)
    (root : V) (A B : Finset V) :
    ∑ v∈A,((fractionalNeighbors G v∩B).card-1)≤B.card := by
  classical
  let C (v : V) := (fractionalNeighbors G v∩B).filter (fun w => G.dist root w=G.dist root v+1)
  let L (v : V) := (fractionalNeighbors G v∩B).filter (fun w => ¬ G.dist root w=G.dist root v+1)
  have lower (v w : V) (hw : w∈L v) :
      G.Adj w v ∧ G.dist root w+1=G.dist root v := by
    obtain ⟨hw,hn⟩ := Finset.mem_filter.mp hw
    have hadj := mem_fractionalNeighbors.mp (Finset.mem_inter.mp hw).1
    rcases hG.dist_eq_dist_add_one_of_adj root hadj with E|E
    · exact ⟨hadj.symm,E.symm⟩
    · exact (hn E).elim
  have Lcard (v : V) : (L v).card≤1 := by
    by_cases h : v=root
    · have E : L v=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        have E := (lower v w hw).2
        simp [h] at E
      simp [E]
    · obtain ⟨u,hu,hUni⟩ := existsUnique_lowerNeighbor hG h
      have E : L v⊆{u} := fun w hw => Finset.mem_singleton.mpr (hUni w (lower v w hw))
      simpa using Finset.card_le_card E
  have each (v : V) : (fractionalNeighbors G v∩B).card-1≤(C v).card := by
    have E := Finset.card_filter_add_card_filter_not (s:=fractionalNeighbors G v∩B)
      (fun w => G.dist root w=G.dist root v+1)
    change (C v).card+(L v).card=(fractionalNeighbors G v∩B).card at E
    have F := Lcard v
    omega
  have disjoint : (↑A : Set V).PairwiseDisjoint C := by
    intro v _ w _ hne
    apply Finset.disjoint_left.mpr
    intro x hV hW
    obtain ⟨hV,hLv⟩ := Finset.mem_filter.mp hV
    obtain ⟨hW,hLw⟩ := Finset.mem_filter.mp hW
    have H : x≠root := by intro h; simp [h] at hLv
    obtain ⟨u,hu,hUni⟩ := existsUnique_lowerNeighbor hG H
    exact hne ((hUni v ⟨mem_fractionalNeighbors.mp (Finset.mem_inter.mp hV).1,hLv.symm⟩).trans
      (hUni w ⟨mem_fractionalNeighbors.mp (Finset.mem_inter.mp hW).1,hLw.symm⟩).symm)
  calc
    _ ≤∑ v∈A,(C v).card := Finset.sum_le_sum fun v _ => each v
    _ = (A.biUnion C).card := (Finset.card_biUnion disjoint).symm
    _ ≤ B.card := Finset.card_le_card (by
      intro x hx
      obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2)

#print axioms tree_isolated_link_leaves
#print axioms c1_isolated_link_card_eq
#print axioms tree_neighbor_incidence_excess

end HTTrees.Exterior
