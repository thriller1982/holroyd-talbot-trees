module

public import HTTrees.ExteriorCrossParts
public import HTTrees.ExteriorGradeProjection

@[expose] public section

namespace HTTrees.ExactCover

variable {L M : Type*} [Field L] [AddCommGroup M] [Module L M]

/-- Images and cycles of an arbitrary subspace account for all its
dimension, independently of exactness of the ambient differential. -/
theorem dimension_split (d : M →ₗ[L] M) (U : Submodule L M) [Module.Finite L U] :
    Module.finrank L U = Module.finrank L (U.map d) + Module.finrank L (CycleSpace d U) := by
  let f := d.domRestrict U
  have H := f.finrank_range_add_finrank_ker
  have hr : LinearMap.range f = U.map d := LinearMap.range_domRestrict U d
  have he : LinearMap.ker f = (CycleSpace d U).comap U.subtype := by
    ext x
    simp only [LinearMap.mem_ker,Submodule.mem_comap,mem_cycleSpace,Submodule.subtype_apply]
    exact ⟨fun h => ⟨x.property,h⟩,fun h => h.2⟩
  rw [hr,he,(Submodule.comapSubtypeEquivOfLe (p := CycleSpace d U) (q := U) inf_le_left).finrank_eq] at H
  exact H.symm

end HTTrees.ExactCover

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [LinearOrder V]

theorem contracted_parts_dimension (F : Finset (Finset V)) (a b : V → L) :
    let U := (faceSpan F : Submodule L (E L V))
    let X := U.map (contraction a)
    let W := CycleSpace (contraction a) U
    F.card = Module.finrank L (X.map (contraction b)) +
        Module.finrank L (CycleSpace (contraction b) X) +
        Module.finrank L (W.map (contraction b)) +
        Module.finrank L (CycleSpace (contraction b) W) := by
  dsimp only
  let U := (faceSpan F : Submodule L (E L V))
  let X := U.map (contraction a)
  let W := CycleSpace (contraction a) U
  let finite : Module.Finite L U := Module.Finite.of_basis (faceSpanBasis (L := L) F)
  let finiteX : Module.Finite L X := by
    change Module.Finite L (U.map (contraction a))
    rw [← LinearMap.range_domRestrict]
    infer_instance
  let finiteW : Module.Finite L W := by
    have H : W ≤ U := inf_le_left
    exact FiniteDimensional.of_injective (Submodule.inclusion H) (Submodule.inclusion_injective H)
  have hc : Module.finrank L U = F.card := by
    change Module.finrank L (faceSpan (K := L) F) = _
    rw [Module.finrank_eq_card_basis (faceSpanBasis (L := L) F),Fintype.card_coe]
  have h₁ := dimension_split (contraction a) U
  have h₂ := dimension_split (contraction b) X
  have h₃ := dimension_split (contraction b) W
  rw [← hc,h₁]
  change Module.finrank L X + Module.finrank L W = _
  rw [h₂,h₃]
  dsimp [X,W,U]; ac_rfl

#print axioms contracted_parts_dimension

end HTTrees.Exterior
