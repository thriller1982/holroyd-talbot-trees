module

public import HTTrees.EligibleCompressionDescent
public import HTTrees.EligibleExceptionStructure

@[expose] public section

namespace HTTrees

open Finset Finset.Colex

variable {n : ℕ}

theorem colexRelativeInitial_measure_le {D S T : Finset (Finset (Fin n))}
    (hT : ColexRelativeInitial D T) (hS : S⊆D) (hcard : T.card=S.card) :
    eligibleFamilyMeasure T≤eligibleFamilyMeasure S := by
  by_cases h : T=S
  · rw [h]
  · exact (hT.sum_bits_lt_of_ne hS hcard h).le

theorem colexRelativeInitial_nested {D S T : Finset (Finset (Fin n))}
    (hS : ColexRelativeInitial D S) (hT : ColexRelativeInitial D T) : S⊆T ∨ T⊆S := by
  rcases le_total S.card T.card with h|h
  · exact Or.inl (colexRelativeInitial_subset_of_card_le hS hT h)
  · exact Or.inr (colexRelativeInitial_subset_of_card_le hT hS h)

theorem noImprovingEligibleCompression_block_sections
    {D B : Finset (Fin n)} {s : ℕ} {F : Finset (Finset (Fin n))}
    (hB : BlockInitial D B) (hF : F⊆eligibleSets D B (s+1))
    (hMin : NoImprovingEligibleCompression D B (s+1) F)
    {a : Fin n} (ha : a∈B)
    (IH : EligibleShadowMinimum (D.erase a) (B.erase a) (s+1)) :
    ColexRelativeInitial (eligibleSets (D.erase a) (B.erase a) (s+1)) (shadowSectionAway F a) ∧
      ColexRelativeInitial ((D.erase a).powersetCard s) (shadowSectionAt F a) := by
  let D' := D.erase a
  let B' := B.erase a
  let U := shadowSectionAway F a
  let V := shadowSectionAt F a
  have hU := eligibleSections_away_subset a hF
  have hV := eligibleSections_at_subset a hF
  obtain ⟨X,hX,hCx⟩ := colexRelativeInitial_exists _ (Finset.card_le_card hU)
  obtain ⟨Y,hY,hCy⟩ := colexRelativeInitial_exists _ (Finset.card_le_card hV)
  have XA : ∀ x∈X,a∉x := fun x hx e => notMem_erase _ _
    ((mem_powersetCard.mp (mem_filter.mp (hX.1 hx)).1).1 e)
  have YA : ∀ y∈Y,a∉y := fun y hy e => notMem_erase _ _
    ((mem_powersetCard.mp (hY.1 hy)).1 e)
  have hBX := blockInitial_erase hB a
  have SHX : ColexRelativeInitial (D'.powersetCard s) (shadow X) := by
    by_cases h : B'.Nonempty
    · have hD : D'.Nonempty := h.mono hBX.1
      let b := D'.min' hD
      have hbD := D'.min'_mem hD
      have hbB : b∈B' := by
        obtain ⟨c,hc⟩ := h
        have L := D'.min'_le c (hBX.1 hc)
        rcases L.eq_or_lt with E|L
        · change D'.min' hD∈B'
          rw [E]
          exact hc
        · exact hBX.2 c hc b hbD L
      have R := colexRelativeInitial_shadow_eligible hBX.1 hX hbB (fun z hz => D'.min'_le z hz)
      simpa only [Nat.add_sub_cancel] using R
    · have B0 := Finset.not_nonempty_iff_eq_empty.mp h
      have X0 : X=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        have F := (Finset.mem_filter.mp (hX.1 hx)).2
        change (x∩B').Nonempty at F
        simpa [B0] using F
      rw [X0,shadow_empty]
      exact ⟨Finset.empty_subset _,by simp⟩
  have nest := colexRelativeInitial_nested SHX hY
  have C := noImprovingEligibleCompression_sections hMin XA YA hCx hCy
    (IH U hU X hX hCx.le) (ordinaryShadowMinimum_relative D' hV hY hCy.le) nest
    (eligibleSections_combine_subset (hB.1 ha) hX.1 hY.1 (Or.inl ha))
    (colexRelativeInitial_measure_le hX hU hCx) (colexRelativeInitial_measure_le hY hV hCy)
    (fun e => hX.sum_bits_lt_of_ne hU hCx e) (fun e => hY.sum_bits_lt_of_ne hV hCy e)
  rw [← C.1,← C.2]
  exact ⟨hX,hY⟩

theorem eligibleSectionsFixed_of_initial {D B : Finset (Fin n)} {s : ℕ}
    {F : Finset (Finset (Fin n))} (hF : F⊆eligibleSets D B (s+1)) {a : Fin n}
    (hU : ColexRelativeInitial (eligibleSets (D.erase a) (B.erase a) (s+1)) (shadowSectionAway F a))
    (hV : ColexRelativeInitial ((D.erase a).powersetCard s) (shadowSectionAt F a)) :
    EligibleSectionsFixed D B F (s+1) a := by
  intro x hx y hy hyx hsame
  by_cases ha : a∈x
  · have hb := hsame.mp ha
    have X : x.erase a∈shadowSectionAt F a := mem_shadowSectionAt.mpr ⟨notMem_erase _ _,by rwa [insert_erase ha]⟩
    have Y : y.erase a∈(D.erase a).powersetCard s := by
      obtain ⟨hD,hk⟩ := mem_powersetCard.mp (mem_filter.mp hy).1
      refine mem_powersetCard.mpr ⟨Finset.erase_subset_erase a hD,?_⟩
      rw [card_erase_of_mem hb,hk,Nat.add_sub_cancel]
    have L : toColex (y.erase a)≤toColex (x.erase a) := by
      apply (colex_insert_both_le_iff (notMem_erase _ _) (notMem_erase _ _)).mp
      rw [insert_erase ha,insert_erase hb]
      exact hyx.le
    have E := mem_shadowSectionAt.mp (hV.2 _ X _ Y L)
    rw [insert_erase hb] at E
    exact E.2
  · have hb : a∉y := fun h => ha (hsame.mpr h)
    have Y := eligibleSections_away_subset a (F:={y}) (Finset.singleton_subset_iff.mpr hy)
      (mem_shadowSectionAway.mpr ⟨Finset.mem_singleton_self _,hb⟩)
    exact (mem_shadowSectionAway.mp
      (hU.2 _ (mem_shadowSectionAway.mpr ⟨hx,ha⟩) _ Y hyx.le)).1

theorem eligibleSectionsFixed_of_initial_eligible {D B : Finset (Fin n)} {s : ℕ}
    {F : Finset (Finset (Fin n))} (hF : F⊆eligibleSets D B (s+1)) {a : Fin n} (haB : a∉B)
    (hU : ColexRelativeInitial (eligibleSets (D.erase a) (B.erase a) (s+1)) (shadowSectionAway F a))
    (hV : ColexRelativeInitial (eligibleSets (D.erase a) (B.erase a) s) (shadowSectionAt F a)) :
    EligibleSectionsFixed D B F (s+1) a := by
  intro x hx y hy hyx hsame
  by_cases ha : a∈x
  · have hb := hsame.mp ha
    have X : x.erase a∈shadowSectionAt F a := mem_shadowSectionAt.mpr ⟨notMem_erase _ _,by rwa [insert_erase ha]⟩
    have Y : y.erase a∈eligibleSets (D.erase a) (B.erase a) s :=
      eligibleSections_at_eligible_subset haB (F:={y}) (Finset.singleton_subset_iff.mpr hy)
        (mem_shadowSectionAt.mpr ⟨notMem_erase _ _,by simp [insert_erase hb]⟩)
    have L : toColex (y.erase a)≤toColex (x.erase a) := by
      apply (colex_insert_both_le_iff (notMem_erase _ _) (notMem_erase _ _)).mp
      rw [insert_erase ha,insert_erase hb]
      exact hyx.le
    have E := mem_shadowSectionAt.mp (hV.2 _ X _ Y L)
    rw [insert_erase hb] at E
    exact E.2
  · have hb : a∉y := fun h => ha (hsame.mpr h)
    have Y := eligibleSections_away_subset a (F:={y}) (Finset.singleton_subset_iff.mpr hy)
      (mem_shadowSectionAway.mpr ⟨Finset.mem_singleton_self _,hb⟩)
    exact (mem_shadowSectionAway.mp
      (hU.2 _ (mem_shadowSectionAway.mpr ⟨hx,ha⟩) _ Y hyx.le)).1

#print axioms noImprovingEligibleCompression_block_sections
#print axioms eligibleSectionsFixed_of_initial

end HTTrees
