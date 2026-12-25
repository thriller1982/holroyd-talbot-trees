module

public import HTTrees.ShiftPrefix

@[expose] public section

namespace HTTrees

theorem prefixCount_mono (S : Finset ℕ) {m n : ℕ} (hmn : m ≤ n) :
    prefixCount S m ≤ prefixCount S n :=
  Finset.card_le_card (Finset.inter_subset_inter (by rfl) (Finset.range_subset_range.mpr hmn))

theorem prefixCount_le_prefix_length (S : Finset ℕ) (n : ℕ) : prefixCount S n ≤ n := by
  simpa [prefixCount] using
    Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := Finset.range n))

theorem prefixCount_full {S : Finset ℕ} {n : ℕ} (hs : S ⊆ Finset.range n) :
    prefixCount S n = S.card := by rw [prefixCount,Finset.inter_eq_left.mpr hs]

private theorem prefixCount_step (S : Finset ℕ) (n : ℕ) :
    prefixCount S (n+1) ≤ prefixCount S n + 1 := by
  rw [prefixCount,prefixCount,Finset.range_add_one]
  by_cases hn : n ∈ S
  · have H : S ∩ insert n (Finset.range n) = insert n (S ∩ Finset.range n) := by
      ext i
      simp only [Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨hi,rfl | hr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hi,hr⟩
      · rintro (rfl | ⟨hi,hr⟩)
        · exact ⟨hn,Or.inl rfl⟩
        · exact ⟨hi,Or.inr hr⟩
    rw [H]
    exact Finset.card_insert_le _ _
  · have H : S ∩ insert n (Finset.range n) = S ∩ Finset.range n := by
      ext i
      simp only [Finset.mem_inter,Finset.mem_insert]
      constructor
      · rintro ⟨hi,rfl | hr⟩
        · exact False.elim (hn hi)
        · exact ⟨hi,hr⟩
      · rintro ⟨hi,hr⟩
        exact ⟨hi,Or.inr hr⟩
    rw [H]
    omega

private theorem prefixCount_large (S : Finset ℕ) : S ⊆ Finset.range (S.sup id+1) := by
  intro x hx
  have H := Finset.le_sup (f := id) hx
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le H)

/-- The first k elements of a finite ordered set satisfy the expected
truncation identity on every prefix. -/
theorem exists_truncatedPrefix (S : Finset ℕ) {k : ℕ} (hk : k ≤ S.card) :
    ∃ B ⊆ S, B.card = k ∧ ∀ n, prefixCount B n = min (prefixCount S n) k := by
  have he : ∃ n, k ≤ prefixCount S n :=
    ⟨S.sup id+1,by simpa [prefixCount_full (prefixCount_large S)] using hk⟩
  let n₀ := Nat.find he
  have h₀ : k ≤ prefixCount S n₀ := Nat.find_spec he
  have hh : prefixCount S n₀ = k := by
    refine le_antisymm ?_ h₀
    cases hn : n₀ with
    | zero => simp [prefixCount,hn]
    | succ m =>
      have hm : ¬ k ≤ prefixCount S m := by
        intro hp
        have H' : n₀ ≤ m := Nat.find_min' he hp
        omega
      have H := prefixCount_step S m
      omega
  let B := S ∩ Finset.range n₀
  refine ⟨B,Finset.inter_subset_left,hh,?_⟩
  intro n
  by_cases hn : n ≤ n₀
  · have hM := prefixCount_mono S hn
    rw [hh] at hM
    rw [min_eq_left hM]
    change ((S ∩ Finset.range n₀) ∩ Finset.range n).card = (S ∩ Finset.range n).card
    rw [Finset.inter_assoc,Finset.inter_eq_right.mpr (Finset.range_subset_range.mpr hn)]
  · have hn' : n₀ ≤ n := by omega
    rw [prefixCount_full ((Finset.inter_subset_right (s₁ := S)).trans (Finset.range_subset_range.mpr hn')),
      show B.card = k from hh,min_eq_right (h₀.trans (prefixCount_mono S hn'))]

/-- Every pair from cross-e-intersecting shifted families has a prefix
with combined occupancy at least its length plus e. Only the second
family needs to be shifted for this conclusion. -/
theorem cross_prefix_witness {P Q : Finset (Finset ℕ)} (hQ : ShiftedFaces Q) (e : ℕ)
    (hcross : ∀ S ∈ P, ∀ T ∈ Q, e ≤ (S ∩ T).card)
    {S T : Finset ℕ} (hs : S ∈ P) (ht : T ∈ Q) :
    ∃ n : ℕ, n + e ≤ prefixCount S n + prefixCount T n := by
  by_cases h0 : e = 0
  · exact ⟨0,by simp [prefixCount,h0]⟩
  by_contra! h
  let N := max (S.sup id+1) (T.sup id+1)
  have hSN : S ⊆ Finset.range N := (prefixCount_large S).trans (Finset.range_subset_range.mpr (le_max_left _ _))
  have hTN : T ⊆ Finset.range N := (prefixCount_large T).trans (Finset.range_subset_range.mpr (le_max_right _ _))
  let a := min S.card (e-1)
  obtain ⟨K,hKS,hKcard,hK⟩ := exists_truncatedPrefix S (k := a) (min_le_left _ _)
  let A := (Finset.range N \ S) ∪ K
  have hAN : A ⊆ Finset.range N := Finset.union_subset
    Finset.sdiff_subset (hKS.trans hSN)
  have hAK : S ∩ A ⊆ K := by
    intro x hx
    obtain ⟨hxS,hxA⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_union.mp hxA).resolve_left (fun hn => (Finset.mem_sdiff.mp hn).2 hxS)
  have hprefix (n : ℕ) (hn : n ≤ N) : prefixCount T n ≤ prefixCount A n := by
    have H₁ : (Finset.range N \ S) ∩ Finset.range n = Finset.range n \ S := by
      ext x
      simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_range]
      exact ⟨fun ⟨⟨_,hsx⟩,hx⟩ => ⟨hx,hsx⟩,
        fun ⟨hx,hsx⟩ => ⟨⟨hx.trans_le hn,hsx⟩,hx⟩⟩
    have H₂ : Disjoint ((Finset.range N \ S) ∩ Finset.range n) (K ∩ Finset.range n) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 (hKS (Finset.mem_inter.mp hx').1)
    have H₃ : (Finset.range n \ S).card = n - prefixCount S n := by
      have hh := Finset.card_sdiff_add_card_inter (s := Finset.range n) (t := S)
      rw [Finset.inter_comm,Finset.card_range] at hh
      unfold prefixCount
      omega
    have H₄ : prefixCount A n = n - prefixCount S n + min (prefixCount S n) (e-1) := by
      change ((Finset.range N \ S ∪ K) ∩ Finset.range n).card = _
      rw [Finset.union_inter_distrib_right,Finset.card_union_of_disjoint H₂,H₁,H₃]
      change _ + prefixCount K n = _
      rw [hK]
      dsimp [a]
      have hS : prefixCount S n ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      rw [← min_assoc,min_eq_left hS]
    rw [H₄]
    have hn' := h n
    have hS := prefixCount_le_prefix_length S n
    have hT := prefixCount_le_prefix_length T n
    omega
  have hc : T.card ≤ A.card := by
    simpa [prefixCount_full hTN,prefixCount_full hAN] using hprefix N le_rfl
  obtain ⟨B,hBA,hBcard,hB⟩ := exists_truncatedPrefix A hc
  have hdom : PrefixDominates B T := by
    intro n
    rw [hB]
    apply le_min
    · by_cases hn : n ≤ N
      · exact hprefix n hn
      · rw [prefixCount_full (hAN.trans (Finset.range_subset_range.mpr (by omega)))]
        exact (Finset.card_le_card Finset.inter_subset_left).trans hc
    · exact Finset.card_le_card Finset.inter_subset_left
  have hBT := mem_of_prefixDominates hQ ht hBcard hdom
  have H := hcross S hs B hBT
  have H' := Finset.card_le_card (show S ∩ B ⊆ K from
    (Finset.inter_subset_inter (by rfl) hBA).trans hAK)
  rw [hKcard] at H'
  dsimp [a] at H'
  omega

#print axioms cross_prefix_witness

end HTTrees
