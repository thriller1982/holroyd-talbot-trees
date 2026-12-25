module

public import HTTrees.ForestInducedTransfer
public import HTTrees.ShortDiameterDifferential

@[expose] public section

namespace HTTrees.ForestAnalytic

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- The Section 2 forest differential inequality, conditional on
the general induced-subforest coefficient comparison E3. -/
theorem conditional_forest_differential (hG : G.IsAcyclic)
    (hc : ForestCoefficientComparison G) (D : Finset V) {M : ℤ}
    (hm : IsAdmissible G D M) :
    SmoothNN (differentialE ((D.card : ℚ)-M) (forestH G D M)) := by
  classical
  induction D using Finset.strongInductionOn generalizing M
  rename_i D ih
  by_cases hD : D.Nonempty
  · let K := G.induce (D : Set V)
    let f : K ↪g G := ⟨⟨Subtype.val,Subtype.val_injective⟩,by intros; rfl⟩
    have hFull : (Finset.univ : Finset (D : Set V)).map f.toEmbedding = D := by
      ext u
      constructor
      · intro hu
        obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hu
        exact v.2
      · intro hu
        exact Finset.mem_map.mpr ⟨⟨u,hu⟩,Finset.mem_univ _,rfl⟩
    have hcard : (Finset.univ : Finset (D : Set V)).card = D.card := by
      simpa only [Finset.card_map] using congrArg Finset.card hFull
    have hK : K.IsAcyclic := hG.induce _
    by_cases hConn : K.Connected
    · have hk := conditional_tree_differential (⟨hConn,hK⟩ : K.IsTree)
        (forestComparison_pullback f hc)
        ((admissible_map_embedding f Finset.univ M).mp (hFull.symm ▸ hm))
        (fun E hE t ht => ?_)
      · rw [← hFull,Finset.card_map,forestH_map_embedding f]
        exact hk
      · have hlt : (E.map f.toEmbedding).card < D.card := by
          rw [Finset.card_map,← hcard]
          exact Finset.card_lt_card hE
        have hSub : E.map f.toEmbedding ⊆ D := by
          intro u hu
          obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hu
          exact v.2
        have H := ih (E.map f.toEmbedding)
          (Finset.ssubset_iff_subset_ne.mpr ⟨hSub,fun e => by rw [e] at hlt; omega⟩)
          ((admissible_map_embedding f E t).mpr ht)
        rwa [Finset.card_map,forestH_map_embedding f] at H
    · obtain ⟨u,hu⟩ := hD
      let a : (D : Set V) := ⟨u,hu⟩
      have hBreak : ∃ b, ¬ K.Reachable a b := by
        by_contra! hAll
        letI : Nonempty (D : Set V) := ⟨a⟩
        exact hConn (SimpleGraph.Connected.mk (fun x y => (hAll x).symm.trans (hAll y)))
      obtain ⟨b,hb⟩ := hBreak
      let A : Finset (D : Set V) := Finset.univ.filter (K.Reachable a)
      let B : Finset (D : Set V) := Finset.univ \ A
      let A' := A.map f.toEmbedding
      let B' := B.map f.toEmbedding
      have hAB : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hAB' : A' ∪ B' = D := by
        change A.map f.toEmbedding ∪ B.map f.toEmbedding = D
        rw [← Finset.map_union,hAB,hFull]
      have hABd : Disjoint A' B' := by
        rw [Finset.disjoint_map]
        exact Finset.disjoint_sdiff
      have hAn : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,SimpleGraph.Reachable.refl _⟩
      have hBn : b ∈ B := by simp [B,A,hb]
      have hA'b : f b ∉ A' := by simp [A',A,hb]
      have hB'a : f a ∉ B' := by simp [B',B,hAn]
      have hA's : A' ⊂ D := Finset.ssubset_iff_subset_ne.mpr
        ⟨by rw [← hAB']; exact Finset.subset_union_left,fun e => hA'b (e.symm ▸ b.2)⟩
      have hB's : B' ⊂ D := Finset.ssubset_iff_subset_ne.mpr
        ⟨by rw [← hAB']; exact Finset.subset_union_right,fun e => hB'a (e.symm ▸ a.2)⟩
      have hNo : ∀ a' ∈ A', ∀ b' ∈ B', ¬ G.Adj a' b' := by
        intro a' ha b' hb' he
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb'
        have hax := (Finset.mem_filter.mp hx).2
        have hxy := f.map_rel_iff.mp he
        exact (Finset.mem_sdiff.mp hy).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hax.trans hxy.reachable⟩)
      rw [← hAB'] at hm ⊢
      exact differential_of_disconnected hABd hNo hm hG
        (fun _ ht => ih A' hA's ht) (fun _ ht => ih B' hB's ht)
  · have hE := Finset.not_nonempty_iff_eq_empty.mp hD
    subst D
    have hhs : MaximalIn G ∅ ∅ := by simp [MaximalIn,Independent]
    have H := hm _ hhs
    simp only [Finset.card_empty] at H
    simpa using differential_forest_empty G hG (show M ≤ 0 by omega)

#print axioms conditional_forest_differential

end HTTrees.ForestAnalytic
