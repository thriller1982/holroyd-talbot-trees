module

public import HTTrees.IntervalFaces

@[expose] public section

namespace HTTrees

def prefixCount (S : Finset ℕ) (n : ℕ) : ℕ := (S ∩ Finset.range n).card

def PrefixDominates (S T : Finset ℕ) : Prop :=
  ∀ n : ℕ, prefixCount T n ≤ prefixCount S n

private theorem prefixCount_difference (S T : Finset ℕ) (n : ℕ) :
    prefixCount T n + prefixCount (S \ T) n =
      prefixCount S n + prefixCount (T \ S) n := by
  let R := Finset.range n
  have E₁ : (S \ T) ∩ R = (S ∩ R) \ (T ∩ R) := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have E₂ : (T \ S) ∩ R = (T ∩ R) \ (S ∩ R) := by
    ext x
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    tauto
  change (T ∩ R).card + ((S \ T) ∩ R).card =
    (S ∩ R).card + ((T \ S) ∩ R).card
  rw [E₁,E₂]
  have H := Finset.card_sdiff_add_card_inter (s := S ∩ R) (t := T ∩ R)
  have H' := Finset.card_sdiff_add_card_inter (s := T ∩ R) (t := S ∩ R)
  rw [Finset.inter_comm (T ∩ R) (S ∩ R)] at H'
  omega

private theorem prefixCount_eq_zero_of_min_ge {T : Finset ℕ} (hT : T.Nonempty)
    {n : ℕ} (hn : n ≤ T.min' hT) : prefixCount T n = 0 := by
  have hh : T ∩ Finset.range n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxT,hxR⟩ := Finset.mem_inter.mp hx
    exact (not_lt_of_ge ((Finset.min'_le _ _ hxT).trans' hn)) (Finset.mem_range.mp hxR)
  simp [prefixCount,hh]

private theorem prefixCount_erase {T : Finset ℕ} {y n : ℕ} (hy : y ∈ T) :
    prefixCount (T.erase y) n = prefixCount T n - if y < n then 1 else 0 := by
  have H : T.erase y ∩ Finset.range n = (T ∩ Finset.range n).erase y := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_inter]
    tauto
  rw [prefixCount,H]
  by_cases h : y < n
  · rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hy,Finset.mem_range.mpr h⟩),ite_eq_left h]
    rfl
  · have hh : y ∉ T ∩ Finset.range n := fun hy' => h (Finset.mem_range.mp (Finset.mem_inter.mp hy').2)
    rw [Finset.erase_eq_of_notMem hh,ite_eq_right h,Nat.sub_zero]
    rfl

private theorem prefixCount_insert {T : Finset ℕ} {x n : ℕ} (hx : x ∉ T) :
    prefixCount (insert x T) n = prefixCount T n + if x < n then 1 else 0 := by
  by_cases h : x < n
  · have H : insert x T ∩ Finset.range n = insert x (T ∩ Finset.range n) := by
      ext y
      simp only [Finset.mem_insert,Finset.mem_inter]
      constructor
      · rintro ⟨rfl | hy,hr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy,hr⟩
      · rintro (rfl | ⟨hy,hr⟩)
        · exact ⟨Or.inl rfl,Finset.mem_range.mpr h⟩
        · exact ⟨Or.inr hy,hr⟩
    rw [prefixCount,H,Finset.card_insert_of_notMem (fun hy => hx (Finset.mem_inter.mp hy).1),
      ite_eq_left h]
    rfl
  · have H : insert x T ∩ Finset.range n = T ∩ Finset.range n := by
      ext y
      simp only [Finset.mem_insert,Finset.mem_inter]
      constructor
      · rintro ⟨rfl | hy,hr⟩
        · exact False.elim (h (Finset.mem_range.mp hr))
        · exact ⟨hy,hr⟩
      · rintro ⟨hy,hr⟩
        exact ⟨Or.inr hy,hr⟩
    rw [prefixCount,H,ite_eq_right h,Nat.add_zero]
    rfl

/-- A shifted family is closed under the coordinatewise (prefix-count)
partial order, on each rank. -/
theorem mem_of_prefixDominates {P : Finset (Finset ℕ)} (hP : ShiftedFaces P)
    {S T : Finset ℕ} (ht : T ∈ P) (hcard : S.card = T.card)
    (hdom : PrefixDominates S T) : S ∈ P := by
  classical
  by_cases he : S = T
  · exact he.symm ▸ ht
  · have hs : (S \ T).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h
      exact he (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp h) hcard.ge)
    have hts : (T \ S).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h
      exact he (Finset.eq_of_subset_of_card_le (Finset.sdiff_eq_empty_iff_subset.mp h) hcard.le).symm
    let x := (S \ T).min' hs
    let y := (T \ S).min' hts
    have hx := Finset.mem_sdiff.mp ((S \ T).min'_mem hs)
    have hy := Finset.mem_sdiff.mp ((T \ S).min'_mem hts)
    have hnx : x ∈ S ∧ x ∉ T := hx
    have hny : y ∈ T ∧ y ∉ S := hy
    have hlyx : x < y := by
      by_contra hn
      have hne : x ≠ y := fun e => hny.2 (e ▸ hnx.1)
      have hxy : y+1 ≤ x := by omega
      have h₁ := prefixCount_eq_zero_of_min_ge hs hxy
      have h₂ : 0 < prefixCount (T \ S) (y+1) :=
        Finset.card_pos.mpr ⟨y,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr hny,
          Finset.mem_range.mpr (Nat.lt_succ_self _)⟩⟩
      have h₃ := prefixCount_difference S T (y+1)
      have h₄ := hdom (y+1)
      omega
    let T' := insert x (T.erase y)
    have hT' := hP T ht hlyx hny.1 hnx.2
    have hCardT' : T'.card = T.card := by
      rw [Finset.card_insert_of_notMem (fun h => hnx.2 (Finset.mem_of_mem_erase h))]
      exact Finset.card_erase_add_one hny.1
    have hdom' : PrefixDominates S T' := by
      intro n
      change prefixCount (insert x (T.erase y)) n ≤ prefixCount S n
      rw [prefixCount_insert (fun h => hnx.2 (Finset.mem_of_mem_erase h)),prefixCount_erase hny.1]
      by_cases h₁ : x < n
      · by_cases h₂ : y < n
        · have hypos : 0 < prefixCount T n :=
            Finset.card_pos.mpr ⟨y,Finset.mem_inter.mpr ⟨hny.1,Finset.mem_range.mpr h₂⟩⟩
          simp only [h₁,h₂,ite_true]
          have := hdom n
          omega
        · have hϕ := prefixCount_difference S T n
          have hz := prefixCount_eq_zero_of_min_ge hts (show n ≤ y by omega)
          have hp : 0 < prefixCount (S \ T) n :=
            Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr hnx,Finset.mem_range.mpr h₁⟩⟩
          simp only [h₁,h₂,ite_true,ite_false]
          omega
      · have : ¬ y < n := by omega
        simpa [h₁,this] using hdom n
    exact mem_of_prefixDominates hP (T := T') hT' (hcard.trans hCardT'.symm) hdom'
termination_by (S \ T).card
decreasing_by
  have H : S \ T' = (S \ T).erase x := by
    ext i
    change i ∈ S \ insert x (T.erase y) ↔ _
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
    constructor
    · rintro ⟨hi,hb⟩
      refine ⟨fun h => hb (Or.inl h),hi,?_⟩
      intro hT
      exact hb (Or.inr ⟨fun h' => hny.2 (h' ▸ hi),hT⟩)
    · rintro ⟨hne,hi,hT⟩
      exact ⟨hi,fun hh => hh.elim hne (fun hy => hT hy.2)⟩
  rw [H]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr hnx)

#print axioms mem_of_prefixDominates

end HTTrees
