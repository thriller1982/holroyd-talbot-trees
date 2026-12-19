module

public import HTTrees.LexLocalShadow
public import HTTrees.RestrictedLexUpperShadow

@[expose] public section

namespace HTTrees

open Finset

variable {n : ℕ}

def LexEligibleIn (R B : Finset (Fin n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (R.powersetCard k).filter (fun x => ¬B⊆x)

def RestrictedLexInitialIn (R B : Finset (Fin n)) (P : Finset (Finset (Fin n))) (k : ℕ) : Prop :=
  P⊆LexEligibleIn R B k ∧ ∀ x∈P,∀ y∈LexEligibleIn R B k,lexEarlier y x → y∈P

theorem mem_LexEligibleIn {R B : Finset (Fin n)} {k : ℕ} {S : Finset (Fin n)} :
    S∈LexEligibleIn R B k ↔ S⊆R ∧ S.card=k ∧ ¬B⊆S := by
  simp [LexEligibleIn,and_assoc]

theorem lowerSetLift_mem_LexEligibleIn {R B : Finset (Fin n)} (hB : B⊆R)
    {A : Finset (Fin R.card)} {k : ℕ} :
    lowerSetLift R A∈LexEligibleIn R B k ↔ A∈lexEligible (lowerSetPull R B) k := by
  rw [mem_LexEligibleIn,mem_lexEligible,lowerSetLift_card]
  have E : B⊆lowerSetLift R A ↔ lowerSetPull R B⊆A := by
    rw [← lowerSetLift_subset_iff,lowerSetLift_pull R hB]
  rw [E]
  simp only [lowerSetLift_subset,true_and]

theorem pullBlock_upper {R B : Finset (Fin n)}
    (hB : ∀ a∈B,∀ b∈R,a<b → b∈B) :
    ∀ a∈lowerSetPull R B,∀ b,a<b → b∈lowerSetPull R B := by
  intro a ha b hab
  exact mem_filter.mpr ⟨mem_univ _,hB _ (mem_filter.mp ha).2 _ (R.orderEmbOfFin_mem rfl b)
    ((R.orderEmbOfFin rfl).strictMono hab)⟩

theorem exists_restricted_local_lex_shadow_minimizer {R B : Finset (Fin n)}
    {j : ℕ} (hj : j≤R.card) (hBR : B⊆R) (hB : ∀ a∈B,∀ b∈R,a<b → b∈B)
    {Y : Finset (Finset (Fin n))} (hY : Y⊆LexEligibleIn R B j) :
    ∃ Z : Finset (Finset (Fin n)), Z.card=Y.card ∧ RestrictedLexInitialIn R B Z j ∧
      ∀ k, (boundedUpperLayer R k Z).card ≤ (boundedUpperLayer R k Y).card := by
  classical
  let YM := Y.image (lowerSetPull R)
  have he : YM.image (lowerSetLift R)=Y := by
    ext A
    simp only [YM,Finset.image_image,Finset.mem_image,Function.comp_apply]
    constructor
    · rintro ⟨B,hB,rfl⟩
      simpa only [lowerSetLift_pull R (mem_LexEligibleIn.mp (hY hB)).1] using hB
    · intro hA
      exact ⟨A,hA,lowerSetLift_pull R (mem_LexEligibleIn.mp (hY hA)).1⟩
  have hcard : YM.card=Y.card := by
    rw [← Finset.card_image_of_injective YM (lowerSetLift_injective R),he]
  have hYM : YM⊆lexEligible (lowerSetPull R B) j := by
    intro A hA
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hA
    apply (lowerSetLift_mem_LexEligibleIn hBR).mp
    rw [lowerSetLift_pull R (mem_LexEligibleIn.mp (hY hC)).1]
    exact hY hC
  obtain ⟨ZM,hlex,hZM⟩ := exists_restrictedLexInitial_card (lowerSetPull R B) hj (Finset.card_le_card hYM)
  let Z := ZM.image (lowerSetLift R)
  refine ⟨Z,by rw [Finset.card_image_of_injective ZM (lowerSetLift_injective R),hZM,hcard],
    ⟨?_,?_⟩,?_⟩
  · intro A hA
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
    exact (lowerSetLift_mem_LexEligibleIn hBR).mpr (hlex.1 hC)
  · intro A hA B hB' hBA
    obtain ⟨A0,hA0,rfl⟩ := mem_image.mp hA
    let B0 := lowerSetPull R B
    have HB : lowerSetLift R B0=B := lowerSetLift_pull R (mem_LexEligibleIn.mp hB').1
    have HK := (lowerSetLift_mem_LexEligibleIn hBR).mp (HB.symm ▸ hB')
    have HL : lexEarlier B0 A0 := (lowerSetLift_lexEarlier R).mp (HB.symm ▸ hBA)
    exact mem_image.mpr ⟨B0,hlex.2 A0 hA0 B0 HK HL,HB⟩
  · intro k
    rw [← he,boundedUpperLayer_lift,boundedUpperLayer_lift,
      card_image_of_injective _ (lowerSetLift_injective R),card_image_of_injective _ (lowerSetLift_injective R)]
    by_cases h : j≤k
    · rw [boundedUpperLayer_univ_eq_shadow h (fun x hx => (mem_lexEligible.mp (hlex.1 hx)).1),
         boundedUpperLayer_univ_eq_shadow h (fun x hx => (mem_lexEligible.mp (hYM hx)).1)]
      exact restrictedLexInitial_upperShadow_le hj (pullBlock_upper hB) hYM hlex hZM.le
    · have H : boundedUpperLayer univ k ZM=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨_,hk,z,hz,hsub⟩ := mem_boundedUpperLayer.mp hx
        have E := card_le_card hsub
        rw [(mem_lexEligible.mp (hlex.1 hz)).1,hk] at E
        exact h E
      rw [H]
      exact Nat.zero_le _

#print axioms exists_restricted_local_lex_shadow_minimizer

end HTTrees
