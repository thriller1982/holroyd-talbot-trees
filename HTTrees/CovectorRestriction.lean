module

public import HTTrees.ExteriorTrdeg

@[expose] public section

namespace HTTrees.Exterior

open Cardinal

universe u

variable {F L V : Type u} [Field F] [Field L] [Algebra F L] [DecidableEq V]

/-- At most one transcendence degree is lost per removed coordinate. -/
theorem covector_trdeg_restrict_le (b : V → L) (J D : Finset V) :
    Algebra.trdeg F (IntermediateField.adjoin F (b '' (D : Set V))) ≤
      Algebra.trdeg F (IntermediateField.adjoin F (b '' (J : Set V))) +
      ((D \ J).card : Cardinal) := by
  let A := IntermediateField.adjoin F (b '' (J : Set V))
  let a : ↥(D \ J) → L := fun v => b v
  let C := IntermediateField.adjoin A (Set.range a)
  let R := C.restrictScalars F
  have he : IntermediateField.adjoin F (b '' (D : Set V)) ≤ R := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨v,hv,rfl⟩
    change b v ∈ C
    by_cases h : v ∈ J
    · have hA : b v ∈ A := IntermediateField.subset_adjoin _ _ ⟨v,h,rfl⟩
      exact C.algebraMap_mem (⟨b v,hA⟩ : A)
    · exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self
        (⟨v,Finset.mem_sdiff.mpr ⟨hv,h⟩⟩ : ↥(D \ J)))
  have h₁ : Algebra.trdeg F (IntermediateField.adjoin F (b '' (D : Set V))) ≤
      Algebra.trdeg F C := trdeg_le_of_injective (IntermediateField.inclusion he)
        (IntermediateField.inclusion_injective he)
  have h₂ : Algebra.trdeg F C = Algebra.trdeg F A + Algebra.trdeg A C := by
    simpa using (lift_trdeg_add_eq F A C).symm
  have h₃ := trdeg_adjoin_range_le (F := A) a
  rw [Cardinal.mk_fintype,Fintype.card_coe] at h₃
  rw [h₂] at h₁
  exact h₁.trans (add_le_add_right h₃ _)

theorem covector_trdeg_restrict_gt (b : V → L) {J D : Finset V} (hJD : J ⊆ D)
    {m j : ℕ} (hm : m ≤ J.card)
    (htrD : ((D.card-m+j : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (b '' (D : Set V)))) :
    ((J.card-m+j : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (b '' (J : Set V))) := by
  by_contra! h
  have H := (covector_trdeg_restrict_le (F := F) b J D).trans
    (add_le_add_left h (((D \ J).card : ℕ) : Cardinal))
  have he : J.card-m+j+(D \ J).card = D.card-m+j := by
    rw [Finset.card_sdiff_of_subset hJD]
    have hn := Finset.card_le_card hJD
    omega
  rw [← Nat.cast_add,he] at H
  exact (not_le_of_gt htrD) H

#print axioms covector_trdeg_restrict_gt
#print axioms covector_trdeg_restrict_le

end HTTrees.Exterior
