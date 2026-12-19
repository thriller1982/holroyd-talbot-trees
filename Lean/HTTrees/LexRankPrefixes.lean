module

public import HTTrees.LexInitialLayers

@[expose] public section

namespace HTTrees

variable {α : Type*} [LinearOrder α]

/-- The j smallest elements of a finite set, expressed without a choice function. -/
def IsRankPrefix (S A : Finset α) (j : ℕ) : Prop :=
  S ⊆ A ∧ S.card=j ∧ ∀ x∈S,∀ y∈A,y<x → y∈S

theorem exists_rankPrefix (A : Finset α) {j : ℕ} (hj : j≤A.card) :
    ∃ S : Finset α, IsRankPrefix S A j := finite_segment_exists A hj

private theorem eq_of_rankPrefix {S T A : Finset α} {j : ℕ}
    (hS : IsRankPrefix S A j) (hT : IsRankPrefix T A j) : S=T := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [hS.2.1,hT.2.1])
  intro x hx
  by_contra hn
  have H : ¬ T ⊆ S := by
    intro h
    exact hn ((Finset.eq_of_subset_of_card_le h (by rw [hS.2.1,hT.2.1])).symm ▸ hx)
  change ¬ (∀ a, a∈T → a∈S) at H
  push_neg at H
  obtain ⟨y,hy,hny⟩ := H
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · exact hny (hS.2.2 x hx y (hT.1 hy) hlt)
  · exact hn hy
  · exact hn (hT.2.2 y hy x (hS.1 hx) hgt)

theorem eq_on_early_of_lexEarlier {n : ℕ}
    {A B : Finset (Fin n)} (h : lexEarlier B A) :
    ∃ x∈B, x∉A ∧ ∀ y<x, (y∈A ↔ y∈B) := by
  classical
  have hD : (B\A).Nonempty := by
    obtain ⟨x,hx,hn,_⟩ := h
    exact ⟨x,Finset.mem_sdiff.mpr ⟨hx,hn⟩⟩
  let x := (B\A).min' hD
  have hX := Finset.mem_sdiff.mp ((B\A).min'_mem hD)
  refine ⟨x,hX.1,hX.2,?_⟩
  intro y hy
  constructor
  · intro hA
    by_contra hn
    obtain ⟨z,hz,hzn,H⟩ := h
    have Hxz : x≤z := (B\A).min'_le _ (Finset.mem_sdiff.mpr ⟨hz,hzn⟩)
    exact (not_lt_of_ge ((H y hA hn).le.trans' Hxz)) hy
  · intro hB
    by_contra hn
    exact (not_lt_of_ge ((B\A).min'_le _ (Finset.mem_sdiff.mpr ⟨hB,hn⟩))) hy

/-- Truncating both sets to their smallest j entries cannot reverse lex order. -/
theorem rankPrefix_lexEarlier_or_eq {n j : ℕ}
    {A B AP BP : Finset (Fin n)} (hA : IsRankPrefix AP A j) (hB : IsRankPrefix BP B j)
    (h : lexEarlier B A) : BP=AP ∨ lexEarlier BP AP := by
  classical
  obtain ⟨x,hx,hxn,H⟩ := eq_on_early_of_lexEarlier h
  by_cases hxBP : x∈BP
  · right
    refine ⟨x,hxBP,fun h => hxn (hA.1 h),?_⟩
    intro y hy hn
    by_contra! hle
    have hlt : y < x := lt_of_le_of_ne hle (fun e => hxn (e ▸ hA.1 hy))
    exact hn (hB.2.2 x hxBP y ((H y hlt).mp (hA.1 hy)) hlt)
  · left
    have hsmall : ∀ y∈BP,y<x := by
      intro y hy
      rcases lt_trichotomy y x with h | rfl | h
      · exact h
      · exact False.elim (hxBP hy)
      · exact False.elim (hxBP (hB.2.2 y hy x hx h))
    apply eq_of_rankPrefix _ hA
    refine ⟨fun y hy => (H y (hsmall y hy)).mpr (hB.1 hy),hB.2.1,?_⟩
    intro y hy z hz hzy
    exact hB.2.2 y hy z ((H z (hzy.trans (hsmall y hy))).mp hz) hzy

/-- If the lower part has at least j elements, the first j entries
are all in the lower part. -/
theorem rankPrefix_subset_initial {S A R : Finset α} {j : ℕ}
    (hS : IsRankPrefix S A j)
    (hR : ∀ x∈R,∀ y,y<x → y∈R)
    (hcard : j≤(A∩R).card) : S⊆R := by
  intro x hx
  by_contra hn
  have H : A∩R ⊆ S := by
    intro y hy
    obtain ⟨hyA,hyR⟩ := Finset.mem_inter.mp hy
    have hlt : y<x := lt_of_not_ge (fun h => ((lt_or_eq_of_le h).elim
      (fun h' => hn (hR y hyR x h')) (fun e => hn (e ▸ hyR))))
    exact hS.2.2 x hx y hyA hlt
  have he : A∩R=S := Finset.eq_of_subset_of_card_le H (by rwa [hS.2.1])
  exact hn ((Finset.mem_inter.mp (he.symm ▸ hx)).2)

#print axioms rankPrefix_lexEarlier_or_eq

end HTTrees
