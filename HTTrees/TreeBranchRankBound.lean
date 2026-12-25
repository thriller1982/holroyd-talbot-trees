module

public import HTTrees.TreeBranchPartition
public import HTTrees.TreeBranchOrderBudget
public import HTTrees.TightForestRank

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem branchCenter_injective (hG : G.IsTree) (v : V) :
    Function.Injective (branchCenter hG v) := by
  intro c d h
  by_contra e
  exact Finset.disjoint_left.mp (componentDomain_disjoint e) (branchCenter_mem hG v c).1
    (h.symm ▸ (branchCenter_mem hG v d).1)

noncomputable def branchOriginalRank (G : SimpleGraph V) (v : V) (c : BranchIndex G v) : ℕ :=
  tightForestRank G (rootedComponent G v c)

noncomputable def branchDeletedRank (hG : G.IsTree) (v : V) (c : BranchIndex G v) : ℕ :=
  tightForestRank G ((rootedComponent G v c).erase (branchCenter hG v c))

theorem tightForestRank_outsideClosed_branch {v : V} (hG : G.IsTree) [Fintype (BranchIndex G v)] [DecidableEq (BranchIndex G v)] :
    tightForestRank G (outsideClosed G Finset.univ v) = ∑ c,branchDeletedRank hG v c := by
  rw [outsideClosed_branch_partition hG v]
  exact tightForestRank_biUnion G _ _ (fun i _ j _ e => (componentDomain_disjoint e).mono
    (Finset.erase_subset _ _) (Finset.erase_subset _ _))
    (fun i _ j _ e x hx y hy => rootedComponent_no_cross e
      (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy))

theorem tightForestRank_transition_branch {v w : V} (hG : G.IsTree) [Fintype (BranchIndex G v)] [DecidableEq (BranchIndex G v)]
    (hvw : G.Adj v w) {E : Finset V} (hwE : w∉E) (hE : ∀ x∈E, G.Adj v x)
    {c : BranchIndex G v} (hc : branchCenter hG v c=w) :
    tightForestRank G (outsideClosed G Finset.univ w \ E) =
      tightForestRank G (outsideClosed G (rootedComponent G v c) w) +
      ∑ u∈Finset.univ.erase c, if branchCenter hG v u∈E then branchDeletedRank hG v u
        else branchOriginalRank G v u := by
  classical
  rw [rootedTransitionComponent_partition hG hvw hwE hE,tightForestRank_biUnion]
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ c),add_comm]
    have Hc : rootedTransitionComponent hG v w E c=outsideClosed G (rootedComponent G v c) w := by
      simp only [rootedTransitionComponent,if_pos hc]
    rw [Hc]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    have Hne : branchCenter hG v u≠w := fun e => (Finset.mem_erase.mp hu).1
      (branchCenter_injective hG v (e.trans hc.symm))
    simp only [rootedTransitionComponent,if_neg Hne]
    split <;> simp_all only [if_pos,if_neg,branchDeletedRank,branchOriginalRank]
  · exact fun i _ j _ e => (componentDomain_disjoint e).mono
      (rootedTransitionComponent_subset hG v w E i) (rootedTransitionComponent_subset hG v w E j)
  · exact fun i _ j _ e x hx y hy => rootedComponent_no_cross e
      (rootedTransitionComponent_subset hG v w E i hx) (rootedTransitionComponent_subset hG v w E j hy)

/-- The C5 lower bound on every branch domain, including intermediate prefixes
of the good-then-bad order. The explicit two cases describe exactly the
comparison with an endpoint of the branch deletion. -/
theorem transition_branch_minRank_of_order {v w : V} (hG : G.IsTree) [Fintype (BranchIndex G v)] [DecidableEq (BranchIndex G v)]
    (hvw : G.Adj v w) {E : Finset V} (hwE : w∉E) (hE : ∀ x∈E, G.Adj v x)
    {c : BranchIndex G v} (hc : branchCenter hG v c=w) {m : ℕ}
    (hm : MinRankOn G Finset.univ m)
    (horder : (∀ u≠c, branchCenter hG v u∈E →
      branchOriginalRank G v u≤branchDeletedRank hG v u) ∨
      (branchDeletedRank hG v c<branchOriginalRank G v c ∧
        ∀ u≠c, branchCenter hG v u∉E → branchDeletedRank hG v u≤branchOriginalRank G v u)) :
    MinRankOn G (outsideClosed G Finset.univ w \ E) (m-1) := by
  classical
  let A := branchOriginalRank G v
  let B := branchDeletedRank hG v
  let C := tightForestRank G (outsideClosed G (rootedComponent G v c) w)
  let S : Finset (BranchIndex G v) := Finset.univ
  let F := S.filter (fun u => branchCenter hG v u∈E)
  have Hw : w∈rootedComponent G v c := hc ▸ (branchCenter_mem hG v c).1
  have Hstep : A c≤B c+1 := tightForestRank_erase_le_loss G _ _
  have HC : A c≤C+1 := tightForestRank_closed_le_loss G _ Hw
  have H₁ := le_tightForestRank (hm.outsideClosed (Finset.mem_univ w))
  rw [← Finset.sdiff_empty (s:=outsideClosed G Finset.univ w),
    tightForestRank_transition_branch hG hvw (Finset.notMem_empty w)
      (fun x hx => (Finset.notMem_empty x hx).elim) hc] at H₁
  simp only [Finset.notMem_empty,if_false] at H₁
  have H₂ := le_tightForestRank (hm.outsideClosed (Finset.mem_univ v))
  rw [tightForestRank_outsideClosed_branch hG] at H₂
  have Horder : (∀ u∈S.erase c, u∈F → A u≤B u) ∨ (B c<A c ∧
      ∀ u∈S.erase c, u∉F → B u≤A u) := by
    rcases horder with H | ⟨HC',H⟩
    · exact Or.inl (fun u hu hf => H u (Finset.mem_erase.mp hu).1 (Finset.mem_filter.mp hf).2)
    · exact Or.inr ⟨HC',fun u hu hf => H u (Finset.mem_erase.mp hu).1
        (fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))⟩
  have H := first_branch_prefix_budget S F c A B Hstep HC H₁ H₂ (Finset.mem_univ c) Horder
  intro T hT
  refine H.trans ?_
  have Hr := tightForestRank_isMin G _ T hT
  rw [tightForestRank_transition_branch hG hvw hwE hE hc] at Hr
  simpa only [A,B,C,S,F,Finset.mem_filter,Finset.mem_univ,true_and] using Hr

/-- Actual list prefixes of the good-before-bad ordering meet the two
endpoint alternatives, including intermediate deletions before a later slot. -/
theorem transition_branch_minRank_at_prefix {v w : V} (hG : G.IsTree)
    [Fintype (BranchIndex G v)] [DecidableEq (BranchIndex G v)]
    (hvw : G.Adj v w) {c : BranchIndex G v} (hc : branchCenter hG v c=w)
    (earlier later : List (BranchIndex G v)) (hcE : c∉earlier) (hcL : c∈later)
    (hcover : ∀ u, u∈earlier++later)
    (horder : (earlier++later).Pairwise (fun i j =>
      branchOriginalRank G v j≤branchDeletedRank hG v j →
      branchOriginalRank G v i≤branchDeletedRank hG v i))
    {m : ℕ} (hm : MinRankOn G Finset.univ m) :
    MinRankOn G (outsideClosed G Finset.univ w \
      (earlier.toFinset.image (branchCenter hG v))) (m-1) := by
  classical
  let E := earlier.toFinset.image (branchCenter hG v)
  have he (u : BranchIndex G v) : branchCenter hG v u∈E ↔ u∈earlier := by
    change branchCenter hG v u∈earlier.toFinset.image (branchCenter hG v) ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨d,hd,hdu⟩
      exact (branchCenter_injective hG v hdu) ▸ List.mem_toFinset.mp hd
    · intro h
      exact ⟨u,List.mem_toFinset.mpr h,rfl⟩
  have hwE : w∉E := fun h => hcE ((he c).mp (hc.symm ▸ h))
  have hE (x : V) (hx : x∈E) : G.Adj v x := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
    exact (branchCenter_mem hG v u).2
  apply transition_branch_minRank_of_order hG hvw hwE hE hc hm
  by_cases H : ∀ u∈earlier, branchOriginalRank G v u≤branchDeletedRank hG v u
  · exact Or.inl (fun u _ hu => H u ((he u).mp hu))
  · push Not at H
    obtain ⟨u,hu,hu'⟩ := H
    have H' (z : BranchIndex G v) (hz : z∈later) :
        branchDeletedRank hG v z<branchOriginalRank G v z := by
      by_contra hn
      exact (not_le_of_gt hu') ((List.pairwise_append.mp horder).2.2 _ hu _ hz (by omega))
    exact Or.inr ⟨H' c hcL,fun z _ hz =>
      (H' z ((List.mem_append.mp (hcover z)).resolve_left (fun h => hz ((he z).mpr h)))).le⟩

#print axioms transition_branch_minRank_of_order
#print axioms transition_branch_minRank_at_prefix

end HTTrees
