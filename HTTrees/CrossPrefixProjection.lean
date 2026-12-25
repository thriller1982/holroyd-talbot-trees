module

public import HTTrees.CrossPrefix

@[expose] public section

namespace HTTrees

private theorem prefixCount_inter_bound (S T : Finset ℕ) (n : ℕ) :
    prefixCount S n + prefixCount T n ≤ n + (S ∩ T).card := by
  let R := Finset.range n
  have H := Finset.card_union_add_card_inter (S ∩ R) (T ∩ R)
  have hc : ((S ∩ R) ∪ (T ∩ R)).card ≤ n := by
    simpa [R] using Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (S ∩ R) ∪ (T ∩ R) ⊆ R)
  have hi : ((S ∩ R) ∩ (T ∩ R)).card ≤ (S ∩ T).card :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left)
  change (S ∩ R).card + (T ∩ R).card ≤ n + (S ∩ T).card
  omega

private theorem prefixCount_union_le (S B : Finset ℕ) (n : ℕ) :
    prefixCount (S∪B) n ≤ prefixCount S n + prefixCount B n := by
  unfold prefixCount
  rw [Finset.union_inter_distrib_right]
  exact Finset.card_union_le _ _

private theorem prefixCount_tail_bound {B : Finset ℕ} {m n j : ℕ}
    (hB : B.card ≤ j) (hmin : ∀ b ∈ B, m ≤ b) (hmn : m ≤ n) :
    prefixCount B n ≤ min j (n-m) := by
  refine le_min ((Finset.card_le_card Finset.inter_subset_left).trans hB) ?_
  have hsub : B ∩ Finset.range n ⊆ Finset.range n \ Finset.range m := by
    intro b hb
    obtain ⟨hbB,hbR⟩ := Finset.mem_inter.mp hb
    exact Finset.mem_sdiff.mpr ⟨hbR,fun hb' => (not_lt_of_ge (hmin b hbB)) (Finset.mem_range.mp hb')⟩
  have H := Finset.card_le_card hsub
  rwa [Finset.card_sdiff_of_subset (Finset.range_subset_range.mpr hmn),Finset.card_range,Finset.card_range] at H

/-- A common tail beyond m can be dropped from a cross-intersection
condition when it is too short to create a new prefix witness on its own.
This is used for all projected uniform families in Section 9. -/
theorem projected_cross_of_shifted {P Q : Finset (Finset ℕ)} (hQ : ShiftedFaces Q) (e : ℕ)
    (hcross : ∀ S ∈ P, ∀ T ∈ Q, e ≤ (S ∩ T).card)
    {S T B : Finset ℕ} {m j : ℕ}
    (hs : S ∪ B ∈ P) (ht : T ∪ B ∈ Q)
    (hB : B.card ≤ j) (hmin : ∀ b ∈ B, m ≤ b)
    (hrank : S.card + T.card + j < m + e) :
    e ≤ (S ∩ T).card := by
  obtain ⟨n,hn⟩ := cross_prefix_witness hQ e hcross hs ht
  have hnm : n < m := by
    by_contra! hmn
    have hu := prefixCount_union_le S B n
    have hu' := prefixCount_union_le T B n
    have hS : prefixCount S n ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    have hT : prefixCount T n ≤ T.card := Finset.card_le_card Finset.inter_subset_left
    have hcap := prefixCount_tail_bound hB hmin hmn
    have hcap₁ := hcap.trans (min_le_left _ _)
    have hcap₂ := hcap.trans (min_le_right _ _)
    omega
  have he (A : Finset ℕ) : prefixCount (A ∪ B) n = prefixCount A n := by
    unfold prefixCount
    congr 1
    ext x
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_range]
    constructor
    · rintro ⟨hx | hx,hnx⟩
      · exact ⟨hx,hnx⟩
      · exact False.elim (not_lt_of_ge (hmin x hx) (hnx.trans hnm))
    · rintro ⟨ha,hb⟩
      exact ⟨Or.inl ha,hb⟩
  rw [he S,he T] at hn
  have H := prefixCount_inter_bound S T n
  omega

#print axioms projected_cross_of_shifted

end HTTrees
