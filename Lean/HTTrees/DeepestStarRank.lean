module

public import HTTrees.DeepestStarBranches
public import HTTrees.ForestComponentRanks

@[expose] public section

namespace HTTrees.ForestAnalytic

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

/-- Selecting every star center (including direct singleton leaves) is
maximal in their union, and dominates the removed attachment vertex. -/
theorem deepest_star_parent_admissible (hG : G.IsTree) {r x z : V}
    (hz : G.Adj z x) (hd : G.dist r z + 1 = G.dist r x)
    (hmax : ∀ w, G.dist r w ≤ G.dist r x + 2) {m : ℤ}
    (hm : IsAdmissible G Finset.univ m)
    (hn : (upperNeighbors G r x).Nonempty) :
    let S := upperNeighbors G r x
    let A := S ∪ S.biUnion (upperNeighbors G r)
    let J := Finset.univ \ insert x A
    IsAdmissible G J (m - S.card) := by
  classical
  let S := upperNeighbors G r x
  let A := S ∪ S.biUnion (upperNeighbors G r)
  let J := Finset.univ \ insert x A
  change IsAdmissible G J (m - S.card)
  have hdata := deepest_star_attachment hG hz hd hmax
  change z ∈ J ∧ Finset.univ.erase x = A ∪ J ∧ _ ∧ Disjoint A J ∧
    (∀ a ∈ A, ∀ b ∈ J, ¬ G.Adj a b) at hdata
  obtain ⟨_,hErase,_,hAJ,hNo⟩ := hdata
  have hSA : S ⊆ A := Finset.subset_union_left
  have hS : MaximalIn G A S := by
    refine ⟨hSA,?_,?_⟩
    · intro a ha b hb _ hab
      exact hG.dist_ne_of_adj r hab
        ((mem_upperNeighbors.mp ha).2.symm.trans (mem_upperNeighbors.mp hb).2)
    · intro a ha hna
      have ha' := (Finset.mem_union.mp ha).resolve_left hna
      obtain ⟨v,hv,hav⟩ := Finset.mem_biUnion.mp ha'
      exact ⟨v,hv,(mem_upperNeighbors.mp hav).1.symm⟩
  intro t ht
  have hs := hS.union_of_disconnected ht hNo
  rw [← hErase] at hs
  have hs' : MaximalIn G Finset.univ (S∪t) := by
    refine ⟨Finset.subset_univ _,hs.2.1,?_⟩
    intro w _ hw
    by_cases h : w = x
    · obtain ⟨v,hv⟩ := hn
      subst w
      exact ⟨v,Finset.mem_union_left _ hv,(mem_upperNeighbors.mp hv).1⟩
    · exact hs.2.2 w (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩) hw
  have H := hm (S∪t) hs'
  rw [Finset.card_union_of_disjoint (hAJ.mono hSA ht.1)] at H
  omega

#print axioms deepest_star_parent_admissible

end HTTrees.ForestAnalytic
