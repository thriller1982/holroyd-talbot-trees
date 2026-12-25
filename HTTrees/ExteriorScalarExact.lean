module

public import HTTrees.ScalarSpanPivots
public import HTTrees.ExteriorPartsRank
public import HTTrees.ExteriorHomology

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [LinearOrder V]

theorem scalarGroundSpan_map (f : E K V →ₗ[K] E K V) (g : E L V →ₗ[L] E L V)
    (h : ∀ x, g (exteriorScalarEmbed x)=exteriorScalarEmbed (f x)) (U : Submodule K (E K V)) :
    (scalarGroundSpan U).map g = scalarGroundSpan (U.map f) := by
  rw [scalarGroundSpan,Submodule.map_span,scalarGroundSpan]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨f v,Submodule.mem_map.mpr ⟨v,hv,rfl⟩,(h v).symm⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨exteriorScalarEmbed v,⟨v,hv,rfl⟩,h v⟩

theorem scalarGroundSpan_mono {U W : Submodule K (E K V)} (h : U≤W) :
    scalarGroundSpan (Q:=L) U≤scalarGroundSpan W :=
  Submodule.span_mono (Set.image_mono h)

variable [Fintype V]

/-- Taking the kernel on a subspace commutes with scalar extension.
The proof is rank-nullity plus the inclusion of extended cycles. -/
theorem scalarGroundSpan_cycleSpace (f : E K V →ₗ[K] E K V) (g : E L V →ₗ[L] E L V)
    (h : ∀ x, g (exteriorScalarEmbed x)=exteriorScalarEmbed (f x)) (U : Submodule K (E K V)) :
    scalarGroundSpan (Q:=L) (CycleSpace f U)=CycleSpace g (scalarGroundSpan U) := by
  letI : Module.Finite K (E K V) := Module.Finite.of_basis faceBasis
  letI : Module.Finite L (E L V) := Module.Finite.of_basis faceBasis
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨hxU,hz⟩ := mem_cycleSpace.mp hx
    exact mem_cycleSpace.mpr ⟨Submodule.subset_span ⟨x,hxU,rfl⟩,by rw [h,hz,map_zero]⟩
  · have H := dimension_split g (scalarGroundSpan (Q:=L) U)
    rw [scalarGroundSpan_map f g h,finrank_scalarGroundSpan,finrank_scalarGroundSpan] at H
    have H' := dimension_split f U
    rw [finrank_scalarGroundSpan]
    omega

theorem exactAt_iff_image_eq_cycleSpace {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {f : M →ₗ[F] M} {S T : Submodule F M} (h : T.map f≤CycleSpace f S) :
    ExactAt f S T ↔ T.map f=CycleSpace f S := by
  constructor
  · intro E
    exact le_antisymm h (fun u hu => Submodule.mem_map.mpr (E u hu))
  · intro E u hu
    rwa [← E,Submodule.mem_map] at hu

/-- Exactness survives scalar extension and descends back to the
smaller field for commuting finite-dimensional contraction maps. -/
theorem scalarGroundSpan_exactAt_iff (f : E K V →ₗ[K] E K V) (g : E L V →ₗ[L] E L V)
    (h : ∀ x, g (exteriorScalarEmbed x)=exteriorScalarEmbed (f x))
    {S T : Submodule K (E K V)} (hST : T.map f≤CycleSpace f S) :
    ExactAt g (scalarGroundSpan S) (scalarGroundSpan T) ↔ ExactAt f S T := by
  letI : Module.Finite K (E K V) := Module.Finite.of_basis faceBasis
  have H : (scalarGroundSpan T).map g≤CycleSpace g (scalarGroundSpan S) := by
    rw [scalarGroundSpan_map f g h,← scalarGroundSpan_cycleSpace f g h]
    exact scalarGroundSpan_mono hST
  rw [exactAt_iff_image_eq_cycleSpace H,exactAt_iff_image_eq_cycleSpace hST,
    scalarGroundSpan_map f g h,← scalarGroundSpan_cycleSpace f g h]
  constructor
  · intro hEq
    apply Submodule.eq_of_le_of_finrank_le hST
    have HE := congrArg (fun S : Submodule L (E L V) => Module.finrank L S) hEq
    rw [finrank_scalarGroundSpan,finrank_scalarGroundSpan] at HE
    exact HE.symm.le
  · intro E
    rw [E]

#print axioms scalarGroundSpan_exactAt_iff

end HTTrees.Exterior
