module

public import HTTrees.TripleFamilies

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

def On (F : Finset (Finset V)) (D : Finset V) : Prop := ∀ s ∈ F, s ⊆ D

def Cross (F H : Finset (Finset V)) : Prop :=
  ∀ s ∈ F, ∀ t ∈ H, ∃ v ∈ s, v ∈ t

omit [DecidableEq V] in
theorem Cross.symm {F H : Finset (Finset V)} (h : Cross F H) : Cross H F := by
  intro t ht s hs
  obtain ⟨v,hv,hw⟩ := h s hs t ht
  exact ⟨v,hw,hv⟩

/-- A fixed k-set leaves only one coordinate free in rank k+1. -/
theorem through_card_le_erase (F : Finset (Finset V)) (D U : Finset V)
    (hu : Uniform F (U.card + 1)) (hD : On F D) :
    (through F U).card ≤ (D \ U).card := by
  have hh : through F U ⊆ (D \ U).image (fun x => insert x U) := by
    intro s hs
    obtain ⟨hsF, hUs⟩ := Finset.mem_filter.mp hs
    obtain ⟨v, hv, hvU, e⟩ := eq_insert_of_card_add_one hUs (hu s hsF)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hD s hsF hv, hvU⟩, e.symm⟩
  exact (Finset.card_le_card hh).trans Finset.card_image_le

private theorem meets_one_pair {F : Finset (Finset V)} {D B : Finset V}
    (hu : Uniform F 2) (hD : On F D) (hBD : B ⊆ D) (hB : B.card = 2)
    (hh : ∀ s ∈ F, ∃ v ∈ B, v ∈ s) : F.card ≤ 2 * (D.card - 1) := by
  have h := card_le_mul_of_test (U := ∅) (B := B) (k := D.card - 1)
    (fun s hs => hh s (Finset.mem_filter.mp hs).1) (fun v hv => by
      have hh := through_card_le_erase F D {v} (by simpa using hu) hD
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hBD hv)),
        Finset.card_singleton] at hh
      simpa using hh)
  simpa [through, hB] using h

private theorem pair_eq_of_mem {S : Finset V} {x y : V}
    (hS : S.card = 2) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : S = {x, y} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
  · simp [hS, hne]

private theorem meets_two_pairs {F : Finset (Finset V)} {D B C : Finset V}
    (hu : Uniform F 2) (hD : On F D) (hm : 4 ≤ D.card)
    (hBD : B ⊆ D) (hB : B.card = 2) (hC : C.card = 2) (hBC : B ≠ C)
    (h₁ : ∀ s ∈ F, ∃ v ∈ B, v ∈ s) (h₂ : ∀ s ∈ F, ∃ v ∈ C, v ∈ s) :
    F.card ≤ D.card := by
  classical
  by_cases hd : Disjoint B C
  · have hs : F ⊆ (B ×ˢ C).image (fun xy => ({xy.1,xy.2} : Finset V)) := by
      intro s hs
      obtain ⟨x, hx, hxs⟩ := h₁ s hs
      obtain ⟨y, hy, hys⟩ := h₂ s hs
      have hn : x ≠ y := fun e => Finset.disjoint_left.mp hd hx (e ▸ hy)
      exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩,
        (pair_eq_of_mem (hu s hs) hxs hys hn).symm⟩
    refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
    simpa [Finset.card_product, hB, hC] using hm
  · obtain ⟨v, hvB, hvC⟩ := Finset.not_disjoint_iff.mp hd
    have huB : ({v} : Finset V) ⊆ B := Finset.singleton_subset_iff.mpr hvB
    have huC : ({v} : Finset V) ⊆ C := Finset.singleton_subset_iff.mpr hvC
    obtain ⟨x, _, hxv, hBe⟩ := eq_insert_of_card_add_one huB (by simp [hB])
    obtain ⟨y, _, hyv, hCe⟩ := eq_insert_of_card_add_one huC (by simp [hC])
    have hn : x ≠ y := fun e => hBC (hBe.trans (e ▸ hCe.symm))
    let P := through F ({v} : Finset V)
    have hP : P.card ≤ D.card - 1 := by
      have hh := through_card_le_erase F D {v} (by simpa using hu) hD
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hBD hvB)),
        Finset.card_singleton] at hh
      exact hh
    have hsub : F ⊆ insert ({x,y} : Finset V) P := by
      intro s hs
      by_cases hv : v ∈ s
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨hs, Finset.singleton_subset_iff.mpr hv⟩))
      · obtain ⟨u, huB, hus⟩ := h₁ s hs
        obtain ⟨w, hw, hws⟩ := h₂ s hs
        rw [hBe] at huB
        rw [hCe] at hw
        have hxs : x ∈ s := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at huB
          rcases huB with rfl | rfl
          · exact hus
          · exact False.elim (hv hus)
        have hys : y ∈ s := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hws
          · exact False.elim (hv hws)
        exact Finset.mem_insert.mpr (Or.inl (pair_eq_of_mem (hu s hs) hxs hys hn))
    have hh := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega

/-- Two nonempty cross-intersecting pair families contain at most 2m
sets altogether, for an ambient domain of size m≥4. -/
theorem crossPairs_card_add_le {L R : Finset (Finset V)} {D : Finset V}
    (hLm : L.Nonempty) (hRm : R.Nonempty) (huL : Uniform L 2) (huR : Uniform R 2)
    (hLD : On L D) (hRD : On R D) (hc : Cross L R) (hD : 4 ≤ D.card) :
    L.card + R.card ≤ 2 * D.card := by
  by_cases hl : L.card ≤ 1
  · obtain ⟨s, hs⟩ := hLm
    have hle := meets_one_pair huR hRD (hLD s hs) (huL s hs)
      (fun t ht => hc s hs t ht)
    omega
  by_cases hr : R.card ≤ 1
  · obtain ⟨t, ht⟩ := hRm
    have hle := meets_one_pair huL hLD (hRD t ht) (huR t ht)
      (fun s hs => hc.symm t ht s hs)
    omega
  obtain ⟨S, hS, T, hT, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
  obtain ⟨U, hU, W, hW, hn⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  have h₁ := meets_two_pairs huR hRD hD (hLD S hS) (huL S hS) (huL T hT) hne
    (fun s hs => hc S hS s hs) (fun s hs => hc T hT s hs)
  have h₂ := meets_two_pairs huL hLD hD (hRD U hU) (huR U hU) (huR W hW) hn
    (fun s hs => hc.symm U hU s hs) (fun s hs => hc.symm W hW s hs)
  omega

#print axioms crossPairs_card_add_le

end HTTrees
