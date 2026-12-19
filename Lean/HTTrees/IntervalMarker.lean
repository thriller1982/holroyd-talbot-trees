module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace HTTrees

/-- The marker of a face of size at most m is its tail after the unique
initial-coordinate interval to which it belongs. Coordinates are zero-based. -/
def CanonicalMarker (m : ℕ) (s : Finset ℕ) (k : ℕ) (B : Finset ℕ) : Prop :=
  k + B.card = m ∧ B = s \ Finset.range k ∧ Disjoint B (Finset.range (k+1))

private theorem exists_eq_of_increments_at_most_one (f : ℕ → ℕ) (m n : ℕ)
    (hstep : ∀ i, f (i+1) ≤ f i + 1) (h0 : f 0 ≤ m) (hn : m ≤ f n) :
    ∃ k ≤ n, f k = m := by
  induction n with
  | zero => exact ⟨0,le_rfl,le_antisymm h0 hn⟩
  | succ n ih =>
    by_cases h : m ≤ f n
    · obtain ⟨k,hk,hf⟩ := ih h
      exact ⟨k,hk.trans (Nat.le_succ n),hf⟩
    · exact ⟨n+1,le_rfl,by have := hstep n; omega⟩

private theorem prefix_union_card_step (s : Finset ℕ) (i : ℕ) :
    (s ∪ Finset.range (i+1)).card ≤ (s ∪ Finset.range i).card + 1 := by
  rw [Finset.range_add_one,Finset.union_insert]
  exact Finset.card_insert_le _ _

private theorem prefix_union_card (s : Finset ℕ) (i : ℕ) :
    (s ∪ Finset.range i).card = i + (s \ Finset.range i).card := by
  rw [Finset.union_comm s (Finset.range i), ← Finset.union_sdiff_self_eq_union,
    Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.card_range]

/-- Every bounded-size face has its canonical marker. By choosing the
last exact cut we ensure that the next position is missing from the tail. -/
theorem exists_canonicalMarker (m : ℕ) (s : Finset ℕ) (hs : s.card ≤ m) :
    ∃ k : ℕ, CanonicalMarker m s k (s \ Finset.range k) := by
  let f (i : ℕ) := (s ∪ Finset.range i).card
  have hn : m ≤ f m := by
    simpa [f] using Finset.card_le_card (Finset.subset_union_right (s₁ := s) (s₂ := Finset.range m))
  obtain ⟨k,hk,hek⟩ := exists_eq_of_increments_at_most_one f m m (prefix_union_card_step s)
    (by simpa [f] using hs) hn
  let I := (Finset.range (m+1)).filter (fun j => f j = m)
  have hi : I.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hek⟩⟩
  let j := I.max' hi
  obtain ⟨hj,hfj⟩ := Finset.mem_filter.mp (I.max'_mem hi)
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine ⟨j,?_,rfl,?_⟩
  · rw [← prefix_union_card]
    exact hfj
  · apply Finset.disjoint_left.mpr
    intro x hx hxe
    obtain ⟨hxs,hxr⟩ := Finset.mem_sdiff.mp hx
    have e : x = j := by
      have h₁ := Finset.mem_range.mp hxe
      have h₂ : ¬ x < j := fun h => hxr (Finset.mem_range.mpr h)
      omega
    subst x
    have hx : j ∈ s := hxs
    have heq : s ∪ Finset.range (j+1) = s ∪ Finset.range j := by
      rw [Finset.range_add_one,Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union.mpr (Or.inl hx))]
    have hlt : j < m := by
      by_contra ht
      have he : j = m := by omega
      have hh := prefix_union_card s j
      change f j = j + (s \ Finset.range j).card at hh
      rw [hfj,he] at hh
      have H := Finset.card_pos.mpr (show (s \ Finset.range j).Nonempty from
        ⟨j,Finset.mem_sdiff.mpr ⟨hx,by simp⟩⟩)
      simp only [he] at H
      omega
    have H : j+1 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by
      change (s ∪ Finset.range (j+1)).card = m
      rw [heq]
      exact hfj⟩
    have := I.le_max' (j+1) H
    exact Nat.not_succ_le_self _ this

theorem canonicalMarker_tail_union {m s k B}
    (h : CanonicalMarker m s k B) :
    B ∪ (s ∩ Finset.range k) = s := by
  rw [h.2.1,Finset.sdiff_union_inter]

theorem canonicalMarker_unique {m s k l B C}
    (hk : CanonicalMarker m s k B) (hl : CanonicalMarker m s l C) :
    k = l ∧ B = C := by
  have hc (i : ℕ) {D : Finset ℕ} (h : CanonicalMarker m s i D) :
      (s ∪ Finset.range i).card = m := by
    rw [prefix_union_card,← h.2.1]
    exact h.1
  have no_lt (i j : ℕ) {D E : Finset ℕ} (hi : CanonicalMarker m s i D)
      (hj : CanonicalMarker m s j E) : ¬ i < j := by
    intro hlt
    have hni : i ∉ s := by
      intro hx
      have hh : i ∈ D := hi.2.1 ▸ Finset.mem_sdiff.mpr ⟨hx,by simp⟩
      exact Finset.disjoint_left.mp hi.2.2 hh (Finset.mem_range.mpr (by omega))
    have hsub : s ∪ Finset.range i ⊆ s ∪ Finset.range j :=
      Finset.union_subset_union (by rfl) (Finset.range_subset_range.mpr hlt.le)
    have hproper : s ∪ Finset.range i ⊂ s ∪ Finset.range j := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsub,fun h => ?_⟩
      have hx : i ∈ s ∪ Finset.range j := Finset.mem_union.mpr (Or.inr (Finset.mem_range.mpr hlt))
      simp [← h,hni] at hx
    have H := Finset.card_lt_card hproper
    rw [hc _ hi,hc _ hj] at H
    exact (Nat.lt_irrefl _) H
  have e : k = l := le_antisymm (le_of_not_gt (no_lt l k hl hk)) (le_of_not_gt (no_lt k l hk hl))
  exact ⟨e,by rw [hk.2.1,hl.2.1,e]⟩

#print axioms canonicalMarker_unique

#print axioms exists_canonicalMarker

end HTTrees
