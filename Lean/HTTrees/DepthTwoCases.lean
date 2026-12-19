module

public import HTTrees.RootedLocalDifferential
public import HTTrees.DeepestStarDifferential
public import HTTrees.OneDirectStarGraph

@[expose] public section

namespace HTTrees.ForestAnalytic

open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

theorem depthTwo_cases (hG : G.IsTree) (hc : ForestCoefficientComparison G)
    {r x z : V} (hz : G.Adj z x) (hdz : G.dist r z + 1 = G.dist r x)
    (hmax : ∀ t, G.dist r t ≤ G.dist r x + 2)
    (hn : ∃ v ∈ upperNeighbors G r x, (upperNeighbors G r v).Nonempty)
    {M : ℤ} (hm : IsAdmissible G Finset.univ M)
    (IH : ∀ E : Finset V, E ⊂ Finset.univ → ∀ t : ℤ, IsAdmissible G E t →
      SmoothNN (differentialE ((E.card : ℚ)-t) (forestH G E t))) :
    SmoothNN (differentialE (((Finset.univ : Finset V).card : ℚ)-M)
      (forestH G Finset.univ M)) ∨
    ∃ a c d, a ≠ c ∧ upperNeighbors G r x = {a,c} ∧
      upperNeighbors G r a = ∅ ∧ upperNeighbors G r c = {d} := by
  classical
  let S := upperNeighbors G r x
  let L := upperNeighbors G r
  obtain ⟨v,hv,hvn⟩ := hn
  by_cases hdir : ∃ w ∈ S, L w = ∅
  · obtain ⟨w,hw,hwe⟩ := hdir
    let s := S.erase w
    have hvw : v ≠ w := fun e => by
      change (L v).Nonempty at hvn
      rw [e,hwe] at hvn
      simp at hvn
    have hvs : v ∈ s := Finset.mem_erase.mpr ⟨hvw,hv⟩
    by_cases hdir' : ∃ w' ∈ s, L w' = ∅
    · obtain ⟨w',hw',hwe'⟩ := hdir'
      exact Or.inl (rooted_two_direct_differential hG hc hv hw
        (Finset.mem_of_mem_erase hw') (Finset.mem_erase.mp hw').1.symm hwe hwe'
        hvn hmax hm IH)
    · have hpos (i : V) (hi : i ∈ s) : (L i).Nonempty :=
        Finset.ne_empty_iff_nonempty.mp (fun he => hdir' ⟨i,hi,he⟩)
      let s₁ := s.filter (fun i => (L i).card = 1)
      by_cases hshort : 1 < s₁.card
      · obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hshort
        obtain ⟨hiS,hic⟩ := Finset.mem_filter.mp hi
        obtain ⟨hjS,hjc⟩ := Finset.mem_filter.mp hj
        obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hic
        obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hjc
        exact Or.inl (rooted_two_short_arms_differential hG hc (Finset.mem_of_mem_erase hiS)
          (Finset.mem_of_mem_erase hjS) hij hu hb hw hwe hmax hm IH)
      · by_cases hlarge : ∃ i ∈ s, 1 < (L i).card
        · let ell := fun i => (L i).card-1
          have he : s.filter (fun i => ell i = 0) = s₁ := by
            ext i
            simp only [s₁,Finset.mem_filter]
            refine and_congr_right (fun hi => ?_)
            have H := Finset.card_pos.mpr (hpos i hi)
            change (L i).card-1=0 ↔ (L i).card=1
            omega
          have hD := one_direct_graph_index_bound s ell (by rw [he]; omega)
          exact Or.inl (one_direct_graph_differential hG hc hz hdz hw hwe hmax hpos hlarge hD hm IH)
        · have hs₁ : s = s₁ := by
            apply Finset.Subset.antisymm ?_ (Finset.filter_subset _ _)
            intro i hi
            have H := Finset.card_pos.mpr (hpos i hi)
            have H' : ¬ 1 < (L i).card := fun h => hlarge ⟨i,hi,h⟩
            exact Finset.mem_filter.mpr ⟨hi,by omega⟩
          have hsc : s.card = 1 := by
            have H := Finset.card_pos.mpr (show s.Nonempty from ⟨v,hvs⟩)
            have HH := congrArg Finset.card hs₁
            omega
          obtain ⟨c,he⟩ := Finset.card_eq_one.mp hsc
          have hcS : c ∈ s := by rw [he]; simp
          have hcS' : c ∈ s₁ := by rw [← hs₁]; exact hcS
          have hcc : (L c).card = 1 := (Finset.mem_filter.mp (show c ∈ s.filter (fun i => (L i).card = 1) from hcS')).2
          obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hcc
          have hS : S = {w,c} := by
            have H : insert w s = S := Finset.insert_erase hw
            rwa [he,eq_comm] at H
          exact Or.inr ⟨w,c,d,(Finset.mem_erase.mp hcS).1.symm,hS,hwe,hd⟩
  · have hpos (i : V) (hi : i ∈ S) : (L i).Nonempty :=
      Finset.ne_empty_iff_nonempty.mp (fun e => hdir ⟨i,hi,e⟩)
    exact Or.inl (deepest_star_differential hG hc hz hdz hmax ⟨v,hv⟩ hpos hm IH)

#print axioms depthTwo_cases

end HTTrees.ForestAnalytic
