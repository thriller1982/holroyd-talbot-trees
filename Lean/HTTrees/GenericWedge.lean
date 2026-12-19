module

public import HTTrees.GenericDimension
public import HTTrees.ExteriorBaseChange

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K V : Type*} [Field K] [LinearOrder V]

local notation "Q" => MatrixFunction K V

@[simp] theorem embedGroundExteriorMap_apply (u : E K V) :
    embedGroundExteriorMap u = embedGroundExterior u := rfl

theorem embedGroundExterior_eq_scalarEmbed (u : E K V) :
    embedGroundExterior u = exteriorScalarEmbed («Q» := Q) u := by
  apply (faceBasis (K := Q) (V := V)).repr.injective
  ext s
  change faceCoeff (embedGroundExterior u) s = faceCoeff (exteriorScalarEmbed («Q» := Q) u) s
  rw [faceCoeff_embedGroundExterior,faceCoeff_exteriorScalarEmbed]

@[simp] theorem embedGroundExterior_basis (s : Finset V) :
    embedGroundExterior (faceBasis (K := K) s) = faceBasis (K := Q) s := by
  rw [embedGroundExterior_eq_scalarEmbed,exteriorScalarEmbed_basis]

theorem embedGroundExterior_mul [Fintype V] (u v : E K V) :
    embedGroundExterior (u*v) = embedGroundExterior u * embedGroundExterior v := by
  simp only [embedGroundExterior_eq_scalarEmbed,exteriorScalarEmbed_mul]

/-- Wedge annihilation is preserved when the scalar field is extended. -/
theorem wedgeZero_groundSpan [Fintype V] {U W : Submodule K (E K V)} (h : WedgeZero U W) :
    WedgeZero (groundSpan U) (groundSpan W) := by
  intro u hu w hw
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hw
  · rintro x y ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    rw [← embedGroundExterior_mul,h p hp q hq]
    exact map_zero (embedGroundExteriorMap (K := K) (V := V))
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ h₁ h₂
    simp [add_mul,h₁,h₂]
  · intro x y z _ _ _ h₁ h₂
    simp [mul_add,h₁,h₂]
  · intro c x y _ _ h₁
    simp [h₁]
  · intro c x y _ _ h₁
    simp [h₁]

theorem wedgeZero_map_algebra {L : Type*} [Field L] (f : E L V →ₐ[L] E L V)
    {U W : Submodule L (E L V)} (h : WedgeZero U W) :
    WedgeZero (U.map f.toLinearMap) (W.map f.toLinearMap) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hb
  change f x * f y = 0
  rw [← map_mul,h x hx y hy,map_zero]

/-- After the same generic basis change, wedge-annihilating subspaces
have cross-intersecting pivot families. -/
theorem generic_pivots_cross [Fintype V] {U W : Submodule K (E K V)} (h : WedgeZero U W)
    {s t : Finset V}
    (hs : s ∈ pivots (lexWeight V) ((groundSpan U).map (genericExterior (K := K)).toLinearMap))
    (ht : t ∈ pivots (lexWeight V) ((groundSpan W).map (genericExterior (K := K)).toLinearMap)) :
    ¬ Disjoint s t := by
  have hw : WedgeZero (groundSpan U) (groundSpan W) := wedgeZero_groundSpan h
  let f : E Q V →ₐ[Q] E Q V := genericExterior (K := K) (V := V)
  have he : WedgeZero ((groundSpan U).map f.toLinearMap) ((groundSpan W).map f.toLinearMap) :=
    wedgeZero_map_algebra f hw
  exact pivots_cross_of_wedgeZero he hs ht

#print axioms generic_pivots_cross

end HTTrees.Exterior
