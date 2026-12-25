module

public import HTTrees.EligibleFixedFamilies
public import HTTrees.EligibleLastCompression

@[expose] public section

namespace HTTrees

open Finset Finset.Colex

variable {α : Type*} [LinearOrder α]

private theorem eligibleShadowMinimum_of_card_le_one {D B : Finset α} {r : ℕ}
    (h : (eligibleSets D B r).card≤1) : EligibleShadowMinimum D B r := by
  intro F hF P hP hc
  by_cases hp : P.Nonempty
  · have H := (Finset.card_pos.mpr hp).trans_le hc
    obtain ⟨x,hx⟩ := Finset.card_pos.mp H
    exact Finset.card_le_card (shadow_monotone fun y hy =>
      (Finset.card_le_one.mp h y (hP.1 hy) x (hF hx)).symm ▸ hx)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hp,shadow_empty]
    exact Nat.zero_le _

private theorem eligibleShadowMinimum_rankOne (D B : Finset α) :
    EligibleShadowMinimum D B 1 := by
  intro F hF P hP hc
  by_cases hp : P.Nonempty
  · have H := (Finset.card_pos.mpr hp).trans_le hc
    obtain ⟨x,hx⟩ := Finset.card_pos.mp H
    have hcX := (mem_powersetCard.mp (mem_filter.mp (hF hx)).1).2
    apply Finset.card_le_card
    intro y hy
    obtain ⟨z,hz,_,hcZ⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hy
    have K := (mem_powersetCard.mp (mem_filter.mp (hP.1 hz)).1).2
    have E : y=∅ := Finset.card_eq_zero.mp (by omega)
    rw [E]
    exact mem_shadow_iff_exists_mem_card_add_one.mpr ⟨x,hx,empty_subset _,by simp [hcX]⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hp,shadow_empty]
    exact Nat.zero_le _

/-- Restricted Kruskal--Katona comparison for a colex prefix among the
sets meeting an initial block. -/
theorem eligibleShadowMinimum_fin (n : ℕ) (B : Finset (Fin n)) (r : ℕ)
    (hB : BlockInitial univ B) : EligibleShadowMinimum univ B r := by
  revert B r
  induction n using Nat.strong_induction_on with
  | ind n IH =>
    intro B r hB
    by_cases hB0 : B.Nonempty
    · by_cases small : r≤1
      · have cases : r=0 ∨ r=1 := by omega
        rcases cases with rfl|rfl
        · apply eligibleShadowMinimum_of_card_le_one
          apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
          simp
        · exact eligibleShadowMinimum_rankOne _ _
      · by_cases full : n≤r
        · apply eligibleShadowMinimum_of_card_le_one
          apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
          rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
          rcases full.eq_or_lt with E|E
          · simp [E]
          · simp [Nat.choose_eq_zero_of_lt E]
        · by_cases all : B=univ
          · subst B
            have E : eligibleSets (univ : Finset (Fin n)) univ r=univ.powersetCard r := by
              ext x
              simp only [eligibleSets,mem_filter,inter_univ]
              exact ⟨And.left,fun hx => ⟨hx,card_pos.mp (by have H := (mem_powersetCard.mp hx).2; omega)⟩⟩
            intro F hF P hP hc
            rw [E] at hF hP
            exact ordinaryShadowMinimum_relative _ hF hP hc
          · obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
            obtain ⟨s,rfl⟩ : ∃ s,r=s+1 := ⟨r-1,by omega⟩
            intro F hF P hP hcard
            obtain ⟨G,hG,hGc,hGsh,hMin⟩ := exists_noImprovingEligibleCompression hF
            let a := Fin.last k
            have aB : a∉B := by
              intro H
              apply all
              apply eq_univ_of_forall
              intro x
              rcases (Fin.le_last x).eq_or_lt with e|e
              · exact e.symm ▸ H
              · exact hB.2 _ H _ (mem_univ _) e
            have Dsm (x : Fin (k+1)) : (univ.erase x).card<k+1 := by simp
            have Fix (x : Fin (k+1)) (hx : x∈B) : EligibleSectionsFixed univ B G (s+1) x := by
              have I := eligibleShadowMinimum_smaller_domains (r:=s+1) IH _ _ (Dsm x) (blockInitial_erase hB x)
              obtain ⟨A,C⟩ := noImprovingEligibleCompression_block_sections hB hG hMin hx I
              exact eligibleSectionsFixed_of_initial hG A C
            have B' : BlockInitial ((univ : Finset (Fin (k+1))).erase a) B := by
              simpa [erase_eq_of_notMem aB] using blockInitial_erase hB a
            have I₀ := eligibleShadowMinimum_smaller_domains (r:=s) IH _ _ (Dsm a) B'
            have I₁ := eligibleShadowMinimum_smaller_domains (r:=s+1) IH _ _ (Dsm a) B'
            have Dsz : s+1≤((univ : Finset (Fin (k+1))).erase a).card := by simp; omega
            obtain ⟨A,C⟩ := noImprovingEligibleCompression_top_sections hB hG hMin
              (mem_univ a) aB (fun z _ => Fin.le_last z) Dsz (by omega) hB0 I₀ I₁
            have MaxFix : EligibleSectionsFixed univ B G (s+1) a :=
              eligibleSectionsFixed_of_initial_eligible hG aB (by simpa [erase_eq_of_notMem aB] using A) (by simpa [erase_eq_of_notMem aB] using C)
            obtain ⟨Q,hQ,hQc,hQsh⟩ := eligible_fixed_family_minimizer (by omega) (by omega) hB aB hG
              (noImprovingEligibleCompression_shifted hG hB hMin) Fix MaxFix
            have pq : P⊆Q := colexRelativeInitial_subset_of_card_le hP hQ
              (hcard.trans_eq (hQc.trans hGc).symm)
            exact (card_le_card (shadow_monotone pq)).trans (hQsh.trans hGsh)
    · apply eligibleShadowMinimum_of_card_le_one
      rw [Finset.not_nonempty_iff_eq_empty.mp hB0]
      simp [eligibleSets]

#print axioms eligibleShadowMinimum_fin

end HTTrees
