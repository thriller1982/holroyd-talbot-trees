module

public import HTTrees.TreeBranchRankBound
public import HTTrees.ExteriorBranchMeasureSeries

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}

open Exterior

noncomputable def branchOrderedComponents (hG : G.IsTree) (v : V)
    [Fintype (BranchIndex G v)] : List (BranchIndex G v) := by
  classical
  let good := fun c => branchOriginalRank G v c≤branchDeletedRank hG v c
  exact ((Finset.univ : Finset (BranchIndex G v)).filter good).toList ++
    ((Finset.univ : Finset (BranchIndex G v)).filter (fun c => ¬ good c)).toList

theorem mem_branchOrderedComponents (hG : G.IsTree) (v : V) [Fintype (BranchIndex G v)]
    (c : BranchIndex G v) : c∈branchOrderedComponents hG v := by
  classical
  simp [branchOrderedComponents]
  omega

theorem branchOrderedComponents_nodup (hG : G.IsTree) (v : V) [Fintype (BranchIndex G v)] :
    (branchOrderedComponents hG v).Nodup := by
  classical
  rw [branchOrderedComponents,List.nodup_append]
  exact ⟨Finset.nodup_toList _,Finset.nodup_toList _,by
    intro x hx y hy e
    subst y
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
      ((Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2)⟩

theorem branchOrderedComponents_pairwise (hG : G.IsTree) (v : V) [Fintype (BranchIndex G v)] :
    (branchOrderedComponents hG v).Pairwise (fun i j =>
      branchOriginalRank G v j≤branchDeletedRank hG v j →
      branchOriginalRank G v i≤branchDeletedRank hG v i) := by
  classical
  rw [branchOrderedComponents,List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_of_forall_mem_list
    intro i hi j hj _
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
  · apply List.pairwise_of_forall_mem_list
    intro i hi j hj H
    exact ((Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2 H).elim
  · intro i hi j hj _
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2

private theorem branchComponents_deletingDomains {D E : Finset V} (hG : G.IsTree) {v : V} [DecidableEq (BranchIndex G v)]
    {l : List (BranchIndex G v)}
    (hE : E∈branchDeletingDomains G D (l.map (branchCenter hG v))) :
    ∃ (p : List (BranchIndex G v)) (c : BranchIndex G v) (s : List (BranchIndex G v)),
      l=p++c::s ∧ E=outsideClosed G (D \ p.toFinset.image (branchCenter hG v)) (branchCenter hG v c) := by
  classical
  induction l generalizing D with
  | nil => simp [branchDeletingDomains] at hE
  | cons u l ih =>
    rw [List.map_cons,branchDeletingDomains,List.mem_cons] at hE
    rcases hE with rfl | hE
    · refine ⟨[],u,l,rfl,?_⟩
      rw [show D \ (([] : List (BranchIndex G v)).toFinset.image (branchCenter hG v))=D by simp [Finset.sdiff_empty]]
    · obtain ⟨p,w,s,hp,he⟩ := ih hE
      have HE : D.erase (branchCenter hG v u) \ p.toFinset.image (branchCenter hG v) =
          D \ (u::p).toFinset.image (branchCenter hG v) := by
        ext t
        simp [Finset.mem_erase,and_assoc,and_left_comm]
      exact ⟨u::p,w,s,by rw [hp,List.cons_append],he.trans (congrArg _ HE)⟩

theorem branchOrderedDomains_minRank (hG : G.IsTree) (v : V) [Fintype (BranchIndex G v)] [DecidableEq (BranchIndex G v)]
    {m : ℕ} (hm : MinRankOn G Finset.univ m)
    {E : Finset V} (hE : E∈branchDeletingDomains G (Finset.univ.erase v)
      ((branchOrderedComponents hG v).map (branchCenter hG v))) : MinRankOn G E (m-1) := by
  classical
  obtain ⟨p,c,s,he,he'⟩ := branchComponents_deletingDomains hG hE
  have hn := branchOrderedComponents_nodup hG v
  rw [he,List.nodup_append] at hn
  have hc : c∉p := fun h => hn.2.2 c h c List.mem_cons_self rfl
  have hC := branchCenter_mem hG v c
  have Hd : outsideClosed G (Finset.univ.erase v \ p.toFinset.image (branchCenter hG v))
      (branchCenter hG v c) =
      outsideClosed G Finset.univ (branchCenter hG v c) \ p.toFinset.image (branchCenter hG v) := by
    ext x
    simp only [mem_outsideClosed,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
    constructor
    · tauto
    · rintro ⟨⟨hne,hno⟩,hp⟩
      exact ⟨⟨fun e => hno (e.symm ▸ hC.2.symm),hp⟩,hne,hno⟩
  rw [he',Hd]
  apply transition_branch_minRank_at_prefix hG hC.2 rfl p (c::s) hc List.mem_cons_self
    (fun u => he ▸ mem_branchOrderedComponents hG v u) (he ▸ branchOrderedComponents_pairwise hG v) hm

noncomputable def branchOrderedNeighbors (hG : G.IsTree) (v : V) [Fintype (BranchIndex G v)] : List V :=
  (branchOrderedComponents hG v).map (branchCenter hG v)

theorem mem_branchOrderedNeighbors_iff (hG : G.IsTree) (v : V) [Fintype (BranchIndex G v)] {x : V} :
    x∈branchOrderedNeighbors hG v ↔ G.Adj v x := by
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (branchCenter_mem hG v i).2
  · intro hx
    have H : x∈(Finset.univ : Finset V).erase v :=
      Finset.mem_erase.mpr ⟨hx.ne.symm,Finset.mem_univ _⟩
    let i : BranchIndex G v := (G.induce (↑((Finset.univ : Finset V).erase v) : Set V)).connectedComponentMk ⟨x,H⟩
    have hi : x∈componentDomain G (Finset.univ.erase v) i := mem_componentDomain.mpr ⟨H,rfl⟩
    exact List.mem_map.mpr ⟨i,mem_branchOrderedComponents hG v i,
      (branch_neighbor_eq_center hG v hi hx).symm⟩

theorem branchOrderedNeighbors_nodup (hG : G.IsTree) (v : V) [Fintype (BranchIndex G v)] :
    (branchOrderedNeighbors hG v).Nodup :=
  (branchOrderedComponents_nodup hG v).map (branchCenter_injective hG v)

theorem erase_sdiff_branchOrderedNeighbors (hG : G.IsTree) (v : V) [Fintype (BranchIndex G v)] :
    Finset.univ.erase v \ (branchOrderedNeighbors hG v).toFinset = outsideClosed G Finset.univ v := by
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_univ,and_true,true_and,
    List.mem_toFinset,mem_branchOrderedNeighbors_iff hG v,mem_outsideClosed]

#print axioms branchOrderedDomains_minRank
#print axioms erase_sdiff_branchOrderedNeighbors

end HTTrees
