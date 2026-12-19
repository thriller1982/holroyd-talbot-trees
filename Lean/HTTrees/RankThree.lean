module

public import HTTrees.TripleStar
public import HTTrees.CrossPairs

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

private def oneSide (F : Finset (Finset V)) (x y : V) : Finset (Finset V) :=
  F.filter fun s => x ∈ s ∧ y ∉ s

private def pairsSide (F : Finset (Finset V)) (x y : V) : Finset (Finset V) :=
  (oneSide F x y).image fun s => s.erase x

omit [Fintype V] in
private theorem card_pairsSide (F : Finset (Finset V)) (x y : V) :
    (pairsSide F x y).card = (oneSide F x y).card := by
  apply Finset.card_image_of_injOn
  intro s hs t ht he
  have hsx := (Finset.mem_filter.mp hs).2.1
  have htx := (Finset.mem_filter.mp ht).2.1
  simpa only [Finset.insert_erase hsx, Finset.insert_erase htx] using
    congrArg (insert x) he

omit [Fintype V] in
private theorem uniform_pairsSide {F : Finset (Finset V)} (hu : Uniform F 3) (x y : V) :
    Uniform (pairsSide F x y) 2 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨htF, htx, _⟩ := Finset.mem_filter.mp ht
  rw [Finset.card_erase_of_mem htx, hu t htF]

private theorem on_pairsSide {F : Finset (Finset V)} (x y : V) :
    On (pairsSide F x y) (Finset.univ \ {x, y}) := by
  intro s hs z hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  have hty := (Finset.mem_filter.mp ht).2.2
  obtain ⟨hzx, hzt⟩ := Finset.mem_erase.mp hz
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    simp [hzx, show z ≠ y from fun e => hty (e ▸ hzt)]⟩

omit [Fintype V] in
private theorem cross_pairsSide {F : Finset (Finset V)}
    (hi : Intersecting F) (hu : Uniform F 3) (x y : V) :
    Cross (pairsSide F x y) (pairsSide F y x) := by
  intro s hs t ht
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hSF, _, hSy⟩ := Finset.mem_filter.mp hS
  obtain ⟨hTF, _, hTx⟩ := Finset.mem_filter.mp hT
  obtain ⟨v, hvS, hvT⟩ :=
    intersecting_meet (r := 3) (by decide) hu hi hSF hTF
  exact ⟨v, Finset.mem_erase.mpr ⟨fun e => hTx (e ▸ hvT), hvS⟩,
    Finset.mem_erase.mpr ⟨fun e => hSy (e ▸ hvS), hvT⟩⟩

theorem rankThree_pair_cover_card {F : Finset (Finset V)} (hu : Uniform F 3)
    (hi : Intersecting F) (hno : ¬∃ v : V, ∀ s ∈ F, v ∈ s)
    (hn : 6 ≤ Fintype.card V) {x y : V} (hne : x ≠ y)
    (hcover : HitsAll F {x,y}) : F.card ≤ 3 * (Fintype.card V - 2) := by
  classical
  have missing (v : V) : ∃ t ∈ F, v ∉ t := by
    by_contra hb
    exact hno ⟨v, fun s hs => Classical.byContradiction fun h => hb ⟨s,hs,h⟩⟩
  have nonemptySide (x y : V) (hh : HitsAll F {x,y}) : (oneSide F x y).Nonempty := by
    obtain ⟨s, hs, hsy⟩ := missing y
    obtain ⟨v, hv, hvs⟩ := hh s hs
    have hsx : x ∈ s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hvs
      · exact False.elim (hsy hvs)
    exact ⟨s, Finset.mem_filter.mpr ⟨hs, hsx, hsy⟩⟩
  have hswap : HitsAll F {y,x} := by
    intro s hs
    obtain ⟨v, hv, hvs⟩ := hcover s hs
    exact ⟨v, by simpa [or_comm] using hv, hvs⟩
  let D : Finset V := Finset.univ \ {x,y}
  have hcard : D.card = Fintype.card V - 2 := by
    change (Finset.univ \ ({x,y} : Finset V)).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    simp [hne]
  have hRD : On (pairsSide F y x) D := by
    intro s hs v hv
    have hh := on_pairsSide y x s hs hv
    simpa [D, or_comm] using hh
  have hcross := crossPairs_card_add_le
    ((nonemptySide x y hcover).image _) ((nonemptySide y x hswap).image _)
    (uniform_pairsSide hu x y) (uniform_pairsSide hu y x)
    (on_pairsSide x y) hRD (cross_pairsSide hi hu x y) (by rw [hcard]; omega)
  change (pairsSide F x y).card + (pairsSide F y x).card ≤ 2 * D.card at hcross
  rw [card_pairsSide, card_pairsSide] at hcross
  have hBoth : (through F {x,y}).card ≤ D.card := by
    apply through_card_le_erase
    · simpa [hne] using hu
    · exact fun _ _ => Finset.subset_univ _
  have hsub : F ⊆ (oneSide F x y ∪ oneSide F y x) ∪ through F {x,y} := by
    intro s hs
    obtain ⟨v, hv, hvs⟩ := hcover s hs
    have hm : x ∈ s ∨ y ∈ s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inl hvs
      · exact Or.inr hvs
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hs, Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hs,hx,hy⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hs,hy,hx⟩))))
    · exact False.elim (hm.elim hx hy)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hh : (oneSide F x y ∪ oneSide F y x).card ≤
      (oneSide F x y).card + (oneSide F y x).card := Finset.card_union_le _ _
  omega

theorem rankThree {G : SimpleGraph V} (hG : G.IsTree) {F : Finset (Finset V)}
    (hr : InRange G 3) (hF : UniformIndependent G 3 F) (hI : Intersecting F) :
    BoundedByStar G 3 F := by
  classical
  have hn := IsTree_four_mul_le_card hG hr
  have hu : Uniform F 3 := fun s hs => (hF s hs).1
  by_cases hcent : ∃ v, ∀ s ∈ F, v ∈ s
  · obtain ⟨v, hv⟩ := hcent
    exact boundedByStar_of_common hF hv
  obtain ⟨v, hv⟩ := rankThree_star_lower hG (by omega)
  refine ⟨v, le_trans ?_ hv⟩
  by_cases hc : ∃ U : Finset V, U.card = 2 ∧ HitsAll F U
  · obtain ⟨U, hU, hcover⟩ := hc
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hU
    exact rankThree_pair_cover_card hu hI hcent (by omega) hxy hcover
  have hnF : F.Nonempty := by
    by_contra h
    obtain ⟨v⟩ := hG.connected.nonempty
    exact hcent ⟨v, fun s hs => False.elim (h ⟨s, hs⟩)⟩
  have hcover (U : Finset V) (hle : U.card ≤ 2) : ¬ HitsAll F U := by
    intro hh
    have hc' : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
    rcases hc' with he | he | he
    · obtain ⟨s, hs⟩ := hnF
      obtain ⟨w, hw, _⟩ := hh s hs
      simp [Finset.card_eq_zero.mp he] at hw
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp he
      apply hcent
      refine ⟨w, fun t ht => ?_⟩
      obtain ⟨u, hu', hut⟩ := hh t ht
      simpa only [Finset.mem_singleton.mp hu'] using hut
    · exact hc ⟨U, he, hh⟩
  have hle := rankThree_no_pair hu hI hcover
  omega

theorem rankLEThree {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} {F : Finset (Finset V)}
    (hr : InRange G r) (ht : r ≤ 3) (hF : UniformIndependent G r F) (hI : Intersecting F) :
    BoundedByStar G r F := by
  let inst : Nonempty V := hG.connected.nonempty
  by_cases h₁ : r ≤ 2
  · exact rankLETwo hr h₁ hF hI
  have he : r = 3 := by omega
  subst r
  exact rankThree hG hr hF hI

#print axioms rankLEThree

end HTTrees
