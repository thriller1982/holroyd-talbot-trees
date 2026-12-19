module

public import HTTrees.ExteriorHomology
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace HTTrees.ExactCover

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- Lift a quotient cycle and correct the lift by an element of the
smaller space so it becomes an actual cycle. -/
theorem relative_exact_lift {b : M →ₗ[K] M} {J₀ J₁ S T : Submodule K M}
    (hsq : ∀ w, b (b w) = 0) (hJS : J₁ ≤ S)
    (hJ : ExactAt b J₀ J₁) (hM : ExactAt b S T)
    {w : M} (hw : w ∈ S) (hwb : b w ∈ J₀) :
    ∃ z ∈ T, w - b z ∈ J₁ := by
  obtain ⟨v,hv,hbv⟩ := hJ (b w) (mem_cycleSpace.mpr ⟨hwb,hsq w⟩)
  have hc : w - v ∈ CycleSpace b S :=
    mem_cycleSpace.mpr ⟨S.sub_mem hw (hJS hv),by rw [map_sub,hbv,sub_self]⟩
  obtain ⟨z,hz,hbz⟩ := hM (w - v) hc
  refine ⟨z,hz,?_⟩
  rw [hbz,sub_sub_cancel]
  exact hv

/-- Graded rank-and-nullity including the adjacent homology defect.
It is the coefficient identity behind the kernel's dimension series. -/
theorem finrank_source_add_homology {b : M →ₗ[K] M} {S T : Submodule K M}
    [Module.Finite K M] (hb : ∀ w ∈ T, b w ∈ CycleSpace b S) :
    Module.finrank K T + Module.finrank K (HomologyAt b S T) =
      Module.finrank K (CycleSpace b T) + Module.finrank K (CycleSpace b S) := by
  let f : T →ₗ[K] CycleSpace b S := (b.domRestrict T).codRestrict _ (fun x => hb x x.property)
  have hr : LinearMap.range f = Boundaries b S T := by
    ext x
    rw [LinearMap.mem_range,mem_boundaries]
    exact ⟨fun ⟨y,hy⟩ => ⟨y,y.property,congrArg Subtype.val hy⟩,
      fun ⟨y,hy,hy'⟩ => ⟨⟨y,hy⟩,Subtype.ext hy'⟩⟩
  have hk : LinearMap.ker f = (CycleSpace b T).comap T.subtype := by
    ext x
    simp only [LinearMap.mem_ker,Submodule.mem_comap,mem_cycleSpace,Submodule.subtype_apply]
    exact ⟨fun hx => ⟨x.property,congrArg Subtype.val hx⟩,fun hx => Subtype.ext hx.2⟩
  have h₁ := f.finrank_range_add_finrank_ker
  rw [hr,hk,(Submodule.comapSubtypeEquivOfLe (p := CycleSpace b T) (q := T)
    inf_le_left).finrank_eq] at h₁
  have h₂ := (Boundaries b S T).finrank_quotient_add_finrank
  change Module.finrank K (HomologyAt b S T) + Module.finrank K (Boundaries b S T) =
    Module.finrank K (CycleSpace b S) at h₂
  omega

#print axioms relative_exact_lift
#print axioms finrank_source_add_homology

end HTTrees.ExactCover
