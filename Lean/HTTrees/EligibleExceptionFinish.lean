module

public import HTTrees.EligibleTopAnchor

@[expose] public section

namespace HTTrees

open Finset Finset.Colex UV
open scoped FinsetFamily

variable {n : ℕ}

theorem eligible_exception_finish
    {B : Finset (Fin (n+1))} {F : Finset (Finset (Fin (n+1)))} {r : ℕ}
    (hF : F⊆eligibleSets univ B r)
    (hB : B⊆univ.erase (Fin.last n)) (hB₂ : 2≤B.card) (hD : r+1≤(univ.erase (Fin.last n)).card)
    {A X : Finset (Fin (n+1))} (ha : Fin.last n∈A) (hA : A∈F)
    (hx : X∈eligibleSets (univ.erase (Fin.last n)) B r) (hxF : X∉F)
    (hUniquePresent : ∀ T∈F,Fin.last n∈T → T=A)
    (hUniqueMissing : ∀ T∈eligibleSets (univ.erase (Fin.last n)) B r,T∉F → T=X) :
    ∃ P, ColexRelativeInitial (eligibleSets univ B r) P ∧ P.card=F.card ∧
      (shadow P).card≤(shadow F).card := by
  let Q := eligibleSets (univ.erase (Fin.last n)) B r
  have haQ : A∉Q := fun h =>
    notMem_erase _ _ ((mem_powersetCard.mp (mem_filter.mp h).1).1 ha)
  have he : F=insert A (Q.erase X) := by
    ext T
    rw [mem_insert,mem_erase]
    constructor
    · intro h
      by_cases nT : Fin.last n∈T
      · exact Or.inl (hUniquePresent T h nT)
      · have K := mem_filter.mp (hF h)
        have D := mem_powersetCard.mp K.1
        exact Or.inr ⟨fun e => hxF (e ▸ h),mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨fun z hz => mem_erase.mpr ⟨fun e => nT (e ▸ hz),mem_univ _⟩,D.2⟩,K.2⟩⟩
    · rintro (rfl|⟨hneq,hQ⟩)
      · exact hA
      · by_contra ht
        exact hneq (hUniqueMissing _ hQ ht)
  refine ⟨Q,eligible_lower_without_top_initial B r,?_,?_⟩
  · rw [he,card_insert_of_notMem (fun e => haQ (mem_of_mem_erase e))]
    exact (card_erase_add_one hx).symm
  · have H : shadow (Q.erase X)=shadow Q := eligible_shadow_erase_eq_of_two_extensions hB hB₂ hD X
    rw [← H,he]
    exact card_le_card (shadow_monotone (subset_insert _ _))

#print axioms eligible_exception_finish

end HTTrees
