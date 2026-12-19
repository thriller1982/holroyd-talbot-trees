module

public import HTTrees.GraphFacts
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

def Uniform (F : Finset (Finset V)) (r : ℕ) : Prop := ∀ s ∈ F, s.card = r

def through (F : Finset (Finset V)) (U : Finset V) : Finset (Finset V) :=
  F.filter (U ⊆ ·)

def HitsAll (F : Finset (Finset V)) (U : Finset V) : Prop :=
  ∀ s ∈ F, ∃ x ∈ U, x ∈ s

theorem eq_insert_of_card_add_one {U S : Finset V} (hsub : U ⊆ S)
    (hc : S.card = U.card + 1) : ∃ v ∈ S, v ∉ U ∧ S = insert v U := by
  have hd : (S \ U).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, hc]; omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hd
  have hmem : v ∈ S \ U := by simp [hv]
  obtain ⟨hvS, hvU⟩ := Finset.mem_sdiff.mp hmem
  have hh := Finset.sdiff_union_of_subset hsub
  rw [hv, Finset.singleton_union] at hh
  exact ⟨v, hvS, hvU, hh.symm⟩

private theorem through_card_le_of_avoided {F : Finset (Finset V)} {r : ℕ}
    (hu : Uniform F r) (hi : Intersecting F) (hr : 0 < r)
    {U B : Finset V} (hc : U.card + 1 = r) (hB : B ∈ F) (hdisj : Disjoint U B) :
    (through F U).card ≤ r := by
  let f : V → Finset V := fun x => insert x U
  have hsub : through F U ⊆ B.image f := by
    intro S hS
    obtain ⟨hSF, hUS⟩ := Finset.mem_filter.mp hS
    obtain ⟨v, hvS, hvU, he⟩ := eq_insert_of_card_add_one hUS ((hu S hSF).trans hc.symm)
    obtain ⟨w, hwS, hwB⟩ := intersecting_meet hr hu hi hSF hB
    rw [he, Finset.mem_insert] at hwS
    have ew : w = v := hwS.resolve_right (fun hwU => Finset.disjoint_left.mp hdisj hwU hwB)
    exact Finset.mem_image.mpr ⟨v, ew ▸ hwB, he.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (hu B hB))

theorem card_le_mul_of_test {F : Finset (Finset V)} {U B : Finset V}
    {k : ℕ} (hm : ∀ s ∈ through F U, ∃ x ∈ B, x ∈ s)
    (hbound : ∀ x ∈ B, (through F (insert x U)).card ≤ k) :
    (through F U).card ≤ B.card * k := by
  have hsub : through F U ⊆ B.biUnion (fun x => through F (insert x U)) := by
    intro s hs
    obtain ⟨x, hx, hxs⟩ := hm s hs
    obtain ⟨hsF, hUs⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr
      ⟨hsF, Finset.insert_subset_iff.mpr ⟨hxs, hUs⟩⟩⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ hbound)

private theorem exists_disjoint_of_not_hitsAll {F : Finset (Finset V)} {U : Finset V}
    (h : ¬ HitsAll F U) : ∃ B ∈ F, Disjoint U B := by
  classical
  by_contra hn
  apply h
  intro s hs
  have hnd : ¬ Disjoint U s := fun hd => hn ⟨s, hs, hd⟩
  by_contra hem
  exact hnd (Finset.disjoint_left.mpr fun _ hx hy => hem ⟨_, hx, hy⟩)

/-- The first branch of the rank-three argument: if no one or two points
hit all members, the family has at most 27 triples. -/
theorem rankThree_no_pair {F : Finset (Finset V)} (hu : Uniform F 3)
    (hi : Intersecting F) (hcover : ∀ U : Finset V, U.card ≤ 2 → ¬ HitsAll F U) :
    F.card ≤ 27 := by
  classical
  have pairBound (U : Finset V) (hc : U.card = 2) : (through F U).card ≤ 3 := by
    obtain ⟨B, hB, hd⟩ := exists_disjoint_of_not_hitsAll (hcover U (by omega))
    exact through_card_le_of_avoided hu hi (by decide) (by omega) hB hd
  have pointBound (v : V) : (through F {v}).card ≤ 9 := by
    obtain ⟨B, hB, hd⟩ := exists_disjoint_of_not_hitsAll (hcover {v} (by simp))
    have hb := card_le_mul_of_test (F := F) (U := {v}) (B := B) (k := 3)
        (fun s hs => by
          obtain ⟨x, hxs, hxB⟩ :=
            intersecting_meet (r := 3) (by decide) hu hi (Finset.mem_filter.mp hs).1 hB
          exact ⟨x, hxB, hxs⟩)
        (fun x hxB => by
          have hx : x ∉ ({v} : Finset V) :=
            fun hxv => Finset.disjoint_left.mp hd hxv hxB
          exact pairBound _ (by rw [Finset.card_insert_of_notMem hx, Finset.card_singleton]))
    simpa [hu B hB] using hb
  by_cases hn : F.Nonempty
  · obtain ⟨B, hB⟩ := hn
    have hb := card_le_mul_of_test (F := F) (U := ∅) (B := B) (k := 9)
        (fun s hs => by
          obtain ⟨x, hxs, hxB⟩ :=
            intersecting_meet (r := 3) (by decide) hu hi (Finset.mem_filter.mp hs).1 hB
          exact ⟨x, hxB, hxs⟩)
        (fun x _ => pointBound x)
    simpa [through, hu B hB] using hb
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

#print axioms rankThree_no_pair

end HTTrees
