module

public import HTTrees.CappedPrefixProjection

@[expose] public section

namespace HTTrees

def highBlock (m e : ℕ) : Finset ℕ := Finset.range m \ Finset.range (m-e)

/-- Completion of a prefix of a set containing the entire final block
does not move the set to the right in prefix dominance. -/
theorem dominates_final_block_completion {m e : ℕ} (he : e ≤ m)
    {A B : Finset ℕ} (hA : A ⊆ Finset.range m) (hB : B ⊆ Finset.range m)
    (hcard : B.card = A.card) (hblock : highBlock m e ⊆ A)
    (hBase : A ∩ Finset.range (m-e) ⊆ B) : PrefixDominates B A := by
  intro t
  by_cases ht : t ≤ m-e
  · apply Finset.card_le_card
    intro x hx
    obtain ⟨hxA,hxt⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨hBase (Finset.mem_inter.mpr
      ⟨hxA,Finset.range_subset_range.mpr ht hxt⟩),hxt⟩
  · have H : A \ Finset.range t = Finset.range m \ Finset.range t := by
      apply Finset.Subset.antisymm (Finset.sdiff_subset_sdiff_left _ hA)
      intro x hx
      obtain ⟨hxm,hn⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨hblock (Finset.mem_sdiff.mpr ⟨hxm,?_⟩),hn⟩
      exact fun he => hn (Finset.range_subset_range.mpr (by omega : m-e ≤ t) he)
    have hAB : (B \ Finset.range t).card ≤ (A \ Finset.range t).card := by
      rw [H]
      exact Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ hB)
    have H₁ := Finset.card_sdiff_add_card_inter (s:=A) (t:=Finset.range t)
    have H₂ := Finset.card_sdiff_add_card_inter (s:=B) (t:=Finset.range t)
    change prefixCount A t ≤ prefixCount B t
    change (A \ Finset.range t).card + prefixCount A t = A.card at H₁
    change (B \ Finset.range t).card + prefixCount B t = B.card at H₂
    omega

theorem mem_shifted_of_final_block_completion {P : Finset (Finset ℕ)}
    (hP : ShiftedFaces P) {m e : ℕ} (he : e ≤ m)
    {A B : Finset ℕ} (hA : A ⊆ Finset.range m) (hB : B ⊆ Finset.range m)
    (hAP : A ∈ P) (hcard : B.card = A.card) (hblock : highBlock m e ⊆ A)
    (hBase : A ∩ Finset.range (m-e) ⊆ B) : B ∈ P :=
  mem_of_prefixDominates hP hAP hcard (dominates_final_block_completion he hA hB hcard hblock hBase)

noncomputable def terminalWeight (m k : ℕ) (h : ℕ → ℚ) (A : Finset ℕ) : ℚ := by
  classical
  exact ∑ e ∈ Finset.range (k+1), if highBlock m e ⊆ A then h e else 0

/-- Layer-cake identity: comparison of all final-block counts
implies comparison of the increasing terminal weights. -/
theorem sum_terminalWeight (P : Finset (Finset ℕ)) (m k : ℕ) (h : ℕ → ℚ) :
    (∑ A ∈ P, terminalWeight m k h A) =
      ∑ e ∈ Finset.range (k+1), h e * ((P.filter fun A => highBlock m e ⊆ A).card : ℚ) := by
  classical
  unfold terminalWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem sum_terminalWeight_mono {P Q : Finset (Finset ℕ)} {m k : ℕ} {h : ℕ → ℚ}
    (hn : ∀ e ≤ k, 0 ≤ h e)
    (hCount : ∀ e ≤ k, (P.filter fun A => highBlock m e ⊆ A).card ≤
      (Q.filter fun A => highBlock m e ⊆ A).card) :
    (∑ A ∈ P, terminalWeight m k h A) ≤ ∑ A ∈ Q, terminalWeight m k h A := by
  rw [sum_terminalWeight,sum_terminalWeight]
  apply Finset.sum_le_sum
  intro e he
  have H := Finset.mem_range.mp he
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hCount e (by omega)) (hn e (by omega))

#print axioms mem_shifted_of_final_block_completion
#print axioms sum_terminalWeight_mono

end HTTrees
