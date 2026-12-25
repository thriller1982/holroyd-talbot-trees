module

public import HTTrees.DoubleLeafReduction

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

/-- If neither center was selected, exchange all selected leaves of v
for v itself, and restore w. The selected leaves being removed have
no other neighbor, so no previously dominated vertex is lost. -/
theorem AdjacentLeafPair.repair_empty_centers {G : SimpleGraph V}
    {D E s : Finset V} {u v w x a : V} (h : AdjacentLeafPair G D u v w x)
    (hED : E ⊆ D) (hmiss : ∀ y ∈ D, y ∉ E → y = u ∨ y = v ∨ y = w ∨ y = x)
    (haE : a ∈ E) (hav : G.Adj a v) (hax : a ≠ x)
    (hvleaf : ∀ y ∈ D, G.Adj v y → y ≠ x → ∀ z ∈ D, G.Adj y z → z = v)
    (hs : MaximalIn G E s) (hsv : v ∉ s) (hsx : x ∉ s) :
    ∃ t, MaximalIn G D t ∧ t.card ≤ s.card+1 := by
  classical
  let r := s.filter fun y => ¬ G.Adj v y
  let t := insert v (insert w r)
  have hr : r ⊆ s := Finset.filter_subset _ _
  have hsD : s ⊆ D := hs.1.trans hED
  have haD := hED haE
  have haS : a ∈ s := by
    by_contra hn
    obtain ⟨y,hy,hay⟩ := hs.2.2 a haE hn
    exact hsv ((hvleaf a haD hav.symm hax y (hsD hy) hay) ▸ hy)
  have hw : w ∈ insert w r := Finset.mem_insert_self _ _
  have htv : v ∈ t := Finset.mem_insert_self _ _
  have htw : w ∈ t := Finset.mem_insert_of_mem hw
  have hDw : insert w r ⊆ D := Finset.insert_subset_iff.mpr ⟨h.mem_w,hr.trans hsD⟩
  have htD : t ⊆ D := Finset.insert_subset_iff.mpr ⟨h.mem_v,hDw⟩
  have hwr (y : V) (hy : y ∈ r) : ¬ G.Adj w y := by
    intro e
    exact hsx ((h.only_x y (hsD (hr hy)) e) ▸ hr hy)
  have hvr (y : V) (hy : y ∈ insert w r) : ¬ G.Adj v y := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · intro e
      exact h.edge.ne (h.only_x v h.mem_v e.symm)
    · exact (Finset.mem_filter.mp hy).2
  have htI : Independent G t := independent_insert_iff.mpr
    ⟨independent_insert_iff.mpr ⟨hs.2.1.mono hr,hwr⟩,hvr⟩
  refine ⟨t,⟨htD,htI,?_⟩,?_⟩
  · intro y hy hyn
    by_cases hyE : y ∈ E
    · by_cases hyS : y ∈ s
      · have hvy : G.Adj v y := by
          by_contra hn
          exact hyn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS,hn⟩)))
        exact ⟨v,htv,hvy.symm⟩
      · obtain ⟨z,hzs,hyz⟩ := hs.2.2 y hyE hyS
        have hzr : z ∈ r := by
          apply Finset.mem_filter.mpr
          refine ⟨hzs,fun hVz => ?_⟩
          have H := hvleaf z (hsD hzs) hVz (fun e => hsx (e ▸ hzs)) y hy hyz.symm
          exact hyn (H.symm ▸ htv)
        exact ⟨z,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzr),hyz⟩
    · rcases hmiss y hy hyE with e | e | e | e
      · exact ⟨v,htv,e.symm ▸ h.leaf_v⟩
      · exact False.elim (hyn (e.symm ▸ htv))
      · exact False.elim (hyn (e.symm ▸ htw))
      · exact ⟨v,htv,e.symm ▸ h.edge.symm⟩
  · have H := Finset.card_filter_add_card_filter_not (s := s) (fun y => G.Adj v y)
    have Hpos : 0 < (s.filter fun y => G.Adj v y).card :=
      Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨haS,hav.symm⟩⟩
    have Hr : r.card + 1 ≤ s.card := by
      change ((s.filter fun y => ¬ G.Adj v y).card) + 1 ≤ s.card
      omega
    exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans
      (Nat.add_le_add_right Hr 1))

theorem MaximalIn.restore_covered {G : SimpleGraph V} {D s : Finset V} {u : V}
    (hs : MaximalIn G (D.erase u) s) (hcovered : ∃ v ∈ s, G.Adj u v) : MaximalIn G D s := by
  refine ⟨hs.1.trans (Finset.erase_subset _ _),hs.2.1,?_⟩
  intro y hy hyn
  by_cases e : y = u
  · exact e.symm ▸ hcovered
  · exact hs.2.2 y (Finset.mem_erase.mpr ⟨e, hy⟩) hyn

/-- Admissibility after deleting the two designated leaves, with or
without deleting both centers, using an extra retained leaf of v. -/
theorem AdjacentLeafPair.admissible_erasures {G : SimpleGraph V}
    {D : Finset V} {u v w x a : V} (h : AdjacentLeafPair G D u v w x) {m : ℕ}
    (hm : MinRankOn G D m)
    (ha : a ∈ ((((D.erase u).erase w).erase v).erase x)) (hav : G.Adj a v)
    (hvleaf : ∀ y ∈ D, G.Adj v y → y ≠ x → ∀ z ∈ D, G.Adj y z → z = v) :
    MinRankOn G ((D.erase u).erase w) (m-1) ∧
      MinRankOn G ((((D.erase u).erase w).erase v).erase x) (m-1) := by
  let E := (D.erase u).erase w
  let J := (E.erase v).erase x
  have hJE : J ⊆ E := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hED : E ⊆ D := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hJmiss (y : V) (hyD : y ∈ D) (hyJ : y ∉ J) :
      y = u ∨ y = v ∨ y = w ∨ y = x := by
    simp only [J,E,Finset.mem_erase] at hyJ
    tauto
  have haJ : a ∈ J := ha
  have hax := Finset.ne_of_mem_erase haJ
  constructor
  · intro s hs
    by_cases hv : v ∈ s
    · have hE : E = (D.erase w).erase u := by ext y; simp only [E,Finset.mem_erase]; tauto
      change MaximalIn G E s at hs
      rw [hE] at hs
      have hs' := hs.restore_covered ⟨v,hv,h.leaf_v⟩
      obtain ⟨t,ht,_,hc⟩ := extend_maximalIn_erase (x := w) hs'
      have H := hm t ht
      omega
    · by_cases hx : x ∈ s
      · have hs' := hs.restore_covered ⟨x,hx,h.leaf_x⟩
        obtain ⟨t,ht,_,hc⟩ := extend_maximalIn_erase (x := u) hs'
        have H := hm t ht
        omega
      · have hEmiss : ∀ y ∈ D, y ∉ E → y = u ∨ y = v ∨ y = w ∨ y = x :=
          fun y hyD hyE => hJmiss y hyD (fun hyJ => hyE (hJE hyJ))
        obtain ⟨t,ht,hc⟩ := h.repair_empty_centers hED hEmiss (hJE haJ) hav hax hvleaf hs hv hx
        have H := hm t ht
        omega
  · intro s hs
    have hsv : v ∉ s := fun hv => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hs.1 hv))).1 rfl
    have hsx : x ∉ s := fun hx => (Finset.mem_erase.mp (hs.1 hx)).1 rfl
    obtain ⟨t,ht,hc⟩ := h.repair_empty_centers (hJE.trans hED) hJmiss haJ hav hax hvleaf hs hsv hsx
    have H := hm t ht
    omega

#print axioms AdjacentLeafPair.admissible_erasures
#print axioms AdjacentLeafPair.repair_empty_centers

end HTTrees
