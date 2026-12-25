module

public import HTTrees.DeepestStarFactors
public import HTTrees.DeepestStarRank
public import HTTrees.ForestAttachmentAnalytic

@[expose] public section

namespace HTTrees.ForestAnalytic

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

/-- The forest differential inequality at the deepest-leaf case
when all outward branches are nontrivial stars. The comparison
lemma and the two strictly smaller domains are explicit premises. -/
theorem deepest_star_differential (hG : G.IsTree)
    (hc : ForestCoefficientComparison G) {r x z : V}
    (hz : G.Adj z x) (hd : G.dist r z + 1 = G.dist r x)
    (hmax : ∀ w, G.dist r w ≤ G.dist r x + 2)
    (hs : (upperNeighbors G r x).Nonempty)
    (hpos : ∀ i ∈ upperNeighbors G r x, (upperNeighbors G r i).Nonempty)
    {m : ℤ} (hm : IsAdmissible G Finset.univ m)
    (IH : ∀ D : Finset V, D ⊂ Finset.univ → ∀ n : ℤ, IsAdmissible G D n →
      SmoothNN (differentialE ((D.card : ℚ)-n) (forestH G D n))) :
    SmoothNN (differentialE (((Finset.univ : Finset V).card : ℚ)-m) (forestH G Finset.univ m)) := by
  classical
  let s := upperNeighbors G r x
  let B := s.biUnion (upperNeighbors G r)
  let A := s ∪ B
  let J := Finset.univ \ insert x A
  let a : ℤ := s.card
  let n : ℤ := m-a
  let k := fun i => ArmKind.star ((upperNeighbors G r i).card-1)
  have hdata := deepest_star_attachment hG hz hd hmax
  change z ∈ J ∧ Finset.univ.erase x = A ∪ J ∧
    outsideClosed G Finset.univ x = B ∪ J.erase z ∧ Disjoint A J ∧ _ at hdata
  obtain ⟨hzJ,hErase,hClosed,hAJ,hAdj⟩ := hdata
  have hn : IsAdmissible G J n := deepest_star_parent_admissible hG hz hd hmax hm hs
  have hxJ : x ∉ J := by simp [J]
  have hJ : J ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun e => hxJ (e.symm ▸ Finset.mem_univ _)⟩
  have hJz : J.erase z ⊂ Finset.univ := (Finset.erase_subset _ _).trans_ssubset hJ
  have hfac := deepest_star_factors hG hmax s (Finset.Subset.rfl) hpos
  have he : a+n = m := by dsimp [n]; omega
  have hEP := IH J hJ n hn
  have hhcard : ((J.erase z).card : ℚ) + 1 = J.card := by
    exact_mod_cast Finset.card_erase_add_one hzJ
  have hEQ := IH (J.erase z) hJz (n-1) (hn.erase z)
  rw [Int.cast_sub,Int.cast_one,
    show ((J.erase z).card : ℚ)-((n : ℚ)-1) = (J.card : ℚ)-n by linarith] at hEQ
  have H := mixed_attached_forest hG.isAcyclic hc Finset.univ A B J
    (Finset.mem_univ x) hzJ hErase hClosed Finset.subset_union_right hAJ hAdj
    s k hs a n hn hfac.1 hfac.2.1 hfac.2.2 hEP hEQ
  simpa only [he] using H

#print axioms deepest_star_differential

end HTTrees.ForestAnalytic
