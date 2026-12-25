module

public import HTTrees.TreeLocalCrossing
public import HTTrees.ForestComponentRanks
public import HTTrees.ForestIsolatedRank

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem forest_external_adj_unique_on_connected (hG : G.IsAcyclic)
    {C : Finset V} (hC : (G.induce (↑C : Set V)).Connected)
    {w u v : V} (hw : w∉C) (hu : u∈C) (hv : v∈C)
    (huv : G.Adj w u) (hvv : G.Adj w v) : u=v := by
  let e := SimpleGraph.Embedding.induce (G:=G) (↑C : Set V)
  obtain ⟨p,hp⟩ := hC.exists_isPath ⟨u,hu⟩ ⟨v,hv⟩
  let q := p.map e.toHom
  have Hq : q.IsPath := hp.map e.injective
  have Hw : w∉q.support := by
    intro h
    rw [SimpleGraph.Walk.support_map,List.mem_map] at h
    obtain ⟨t,_,ht⟩ := h
    change t.val=w at ht
    exact hw (ht ▸ t.property)
  exact forest_external_adj_unique_on_path hG Hq Hw huv hvv

/-- Componentwise graph inequality used for the §5.1 vanishing argument.
The only uncovered vertices of L may be adjacent to a common vertex w in W. -/
theorem residual_component_crossing_budget (hG : G.IsAcyclic)
    {W C L : Finset V} {w : V} (hw : w∈W)
    (hCW : Disjoint C W) (hC : (G.induce (↑C : Set V)).Connected)
    (hclose : ∀ x∈C, ∀ y, y∉W → G.Adj x y → y∈C)
    (hL : MaximalIndependent G L)
    (hmiss : ∀ x∈L, x∉W → G.Adj w x)
    (hdegree : ∀ x∈C, ∃ y z, y≠z ∧ G.Adj x y ∧ G.Adj x z) :
    ∃ B, MaximalIn G C B ∧ B.card+1≤(crossingBetween G W C).card := by
  classical
  have hCne : C.Nonempty := by
    obtain ⟨x⟩ := hC.nonempty
    exact ⟨x.val,x.property⟩
  have hW (x : V) (hx : x∈C) : x∉W := fun h => Finset.disjoint_left.mp hCW hx h
  obtain ⟨m,hm,B,hB,hBm⟩ := exists_tight_rank G C
  have hdom (x : V) (hx : x∉L) : ∃ z∈L, G.Adj x z := by
    by_contra hn
    have H : Independent G (insert x L) := independent_insert_iff.mpr ⟨hL.1,by
      intro z hz h
      exact hn ⟨z,hz,h⟩⟩
    exact hx (hL.2 (insert x L) H (Finset.subset_insert ..) (Finset.mem_insert_self _ _))
  have hExt : ∀ x∈C, (¬ ∃ y∈W, G.Adj x y) → ∃ z∈C, z∈L ∧ G.Adj x z ∧ G.Adj w z := by
    intro x hx hbad
    have hxL : x∉L := fun h => hbad ⟨w,hw,(hmiss x h (hW x hx)).symm⟩
    obtain ⟨z,hzL,hxz⟩ := hdom x hxL
    have hzW : z∉W := fun h => hbad ⟨z,h,hxz⟩
    exact ⟨z,hclose x hx z hzW hxz,hzL,hxz,hmiss z hzL hzW⟩
  by_cases hcard : 2≤C.card
  · have Hcross : C.card/2+1≤(crossingBetween G W C).card := by
      apply crossingBetween_component_budget hG hCW hcard
      intro I hI
      obtain ⟨x,hx⟩ := hI
      have hx' := mem_interiorVertices.mp hx
      obtain ⟨z,hz,hzL,hxz,hwz⟩ := hExt x hx'.1 hx'.2
      have hzI : z∉I := fun hy => (mem_interiorVertices.mp hy).2 ⟨w,hw,hwz.symm⟩
      have HI (u : V) (hu : u∈I) : G.Adj z u := by
        have hu' := mem_interiorVertices.mp hu
        obtain ⟨y,hy,hyL,huy,hwy⟩ := hExt u hu'.1 hu'.2
        have E := forest_external_adj_unique_on_connected hG hC (fun h => hW w h hw) hz hy hwz hwy
        exact E.symm ▸ huy.symm
      refine ⟨z,hz,hzI,HI,?_⟩
      intro u hu
      have hu' := mem_interiorVertices.mp hu
      obtain ⟨y₁,y₂,hyy,huy₁,huy₂⟩ := hdegree u hu'.1
      by_cases h : y₁=z
      · have hy₂ : y₂≠z := fun he => hyy (h.trans he.symm)
        exact ⟨y₂,hclose u hu'.1 y₂ (fun hyW => hu'.2 ⟨y₂,hyW,huy₂⟩) huy₂,hy₂,huy₂⟩
      · exact ⟨y₁,hclose u hu'.1 y₁ (fun hyW => hu'.2 ⟨y₁,hyW,huy₁⟩) huy₁,h,huy₁⟩
    have HI : isolatedOn G C=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxC,hxiso⟩ := mem_isolatedOn.mp hx
      letI : Nontrivial (↑C : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by
        change 1<Fintype.card ↥C
        rw [Fintype.card_coe]
        omega)
      obtain ⟨y,hxy⟩ := hC.preconnected.exists_adj_of_nontrivial ⟨x,hxC⟩
      exact hxiso y.val y.property hxy
    have Hm := forest_card_add_isolated_ge hG hm
    rw [HI,Finset.card_empty,add_zero] at Hm
    exact ⟨B,hB,by omega⟩
  · obtain ⟨x,hx⟩ := hCne
    have Hsingle : C={x} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
      have := Finset.card_pos.mpr ⟨x,hx⟩
      simp only [Finset.card_singleton]
      omega
    obtain ⟨u,v,huv,hxu,hxv⟩ := hdegree x hx
    have Hside {z : V} (hz : G.Adj x z) : z∈W := by
      by_contra h
      have H := hclose x hx z h hz
      rw [Hsingle,Finset.mem_singleton] at H
      exact hz.ne H.symm
    have H1 := mem_crossingBetween hx (Hside hxu) hxu
    have H2 := mem_crossingBetween hx (Hside hxv) hxv
    have Hne : s(x,u)≠s(x,v) := by
      intro h
      rcases Sym2.eq_iff.mp h with h | h
      · exact huv h.2
      · exact hxv.ne h.1
    have Hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨H1,Finset.singleton_subset_iff.mpr H2⟩ :
          ({s(x,u),s(x,v)} : Finset (Sym2 V))⊆crossingBetween G W C)
    rw [Finset.card_pair Hne] at Hcard
    have Hbc := Finset.card_le_card hB.1
    exact ⟨B,hB,by omega⟩

#print axioms residual_component_crossing_budget

end HTTrees
