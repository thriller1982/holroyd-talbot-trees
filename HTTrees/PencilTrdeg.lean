module

public import HTTrees.ExteriorTrdeg

@[expose] public section

namespace HTTrees.Exterior

open Cardinal

universe u

variable {F L V : Type u} [Field F] [Field L] [Algebra F L]

/-- Changing b to b+c·a, with a defined over F, loses at most one
transcendence degree: it can be recovered by adjoining c. -/
theorem covector_pencil_trdeg_le (a : V → F) (b : V → L) (D : Set V) (c : L) :
    Algebra.trdeg F (IntermediateField.adjoin F (b '' D)) ≤
      Algebra.trdeg F (IntermediateField.adjoin F ((fun v => b v + c * algebraMap F L (a v)) '' D)) + 1 := by
  let s := (fun v => b v + c * algebraMap F L (a v)) '' D
  let A := IntermediateField.adjoin F s
  let C := IntermediateField.adjoin A ({c} : Set L)
  let R := C.restrictScalars F
  have hc : c ∈ C := IntermediateField.subset_adjoin _ _ (Set.mem_singleton c)
  have he : IntermediateField.adjoin F (b '' D) ≤ R := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨v,hv,rfl⟩
    change b v ∈ C
    have H (x : L) (hx : x ∈ A) : x ∈ C :=
      C.algebraMap_mem (⟨x,hx⟩ : A)
    have h₁ : b v + c * algebraMap F L (a v) ∈ C :=
      H _ (IntermediateField.subset_adjoin _ _ ⟨v,hv,rfl⟩)
    have h₂ : c * algebraMap F L (a v) ∈ C :=
      C.mul_mem hc (H _ (A.algebraMap_mem (a v)))
    simpa using C.sub_mem h₁ h₂
  have h₁ := trdeg_le_of_injective (IntermediateField.inclusion he) (IntermediateField.inclusion_injective he)
  have h₁' : Algebra.trdeg F (IntermediateField.adjoin F (b '' D)) ≤ Algebra.trdeg F C := h₁
  have h₂ : Algebra.trdeg F C = Algebra.trdeg F A + Algebra.trdeg A C := by
    simpa using (lift_trdeg_add_eq F A C).symm
  have hs : Set.range (fun _ : PUnit.{u+1} => c) = ({c} : Set L) := by
    ext x
    simp
  have h₃ : Algebra.trdeg A C ≤ 1 := by
    have H := trdeg_adjoin_range_le (F := A) (fun _ : PUnit.{u+1} => c)
    rw [hs, Cardinal.mk_punit] at H
    exact H
  rw [h₂] at h₁'
  exact h₁'.trans (add_le_add_right h₃ _)

#print axioms covector_pencil_trdeg_le

end HTTrees.Exterior
