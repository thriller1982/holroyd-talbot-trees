module

public import HTTrees.ExteriorShiftStep

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [LinearOrder V]

noncomputable def coefficientConj (σ : L ≃+* L) : E L V →ₛₗ[σ.toRingHom] E L V where
  toFun u := faceBasis.repr.symm (Finsupp.mapRange σ (map_zero σ) (faceBasis.repr u))
  map_add' u v := by
    apply (faceBasis (K := L) (V := V)).repr.injective
    ext s
    simp [Finsupp.mapRange_apply]
  map_smul' c u := by
    apply (faceBasis (K := L) (V := V)).repr.injective
    ext s
    simp [Finsupp.mapRange_apply, smul_eq_mul]

@[simp] theorem faceCoeff_coefficientConj (σ : L ≃+* L) (u : E L V) (s : Finset V) :
    faceCoeff (coefficientConj σ u) s = σ (faceCoeff u s) := by
  change faceBasis.repr (faceBasis.repr.symm (Finsupp.mapRange σ (map_zero σ) (faceBasis.repr u))) s = _
  rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
  rfl

noncomputable def conjugateSpace (σ : L ≃+* L) (U : Submodule L (E L V)) :
    Submodule L (E L V) := by
  let inst : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  exact U.map (coefficientConj σ)

theorem mem_conjugateSpace {σ : L ≃+* L} {U : Submodule L (E L V)} {v : E L V} :
    v ∈ conjugateSpace σ U ↔ ∃ u ∈ U, coefficientConj σ u = v := by
  let inst : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  exact Submodule.mem_map

theorem strictLead_coefficientConj (σ : L ≃+* L) (w : V → ℕ) (u : E L V) (s : Finset V) :
    StrictLead w (coefficientConj σ u) s ↔ StrictLead w u s := by
  have hzero (x : L) : σ x ≠ 0 ↔ x ≠ 0 := by
    exact ⟨fun h h0 => h (h0 ▸ map_zero σ),
      fun h e => h (σ.injective (e.trans (map_zero σ).symm))⟩
  simp only [StrictLead, faceCoeff_coefficientConj, hzero]

/-- Changing only the scalar coefficients by a field automorphism
preserves the full set of pivot monomials. -/
theorem pivots_coefficientConj [Fintype V] (σ : L ≃+* L) (w : V → ℕ)
    (U : Submodule L (E L V)) :
    pivots w (conjugateSpace σ U) = pivots w U := by
  ext s
  simp only [mem_pivots]
  constructor
  · rintro ⟨v,hv,hv'⟩
    obtain ⟨u,hu,rfl⟩ := mem_conjugateSpace.mp hv
    exact ⟨u,hu,(strictLead_coefficientConj σ w u s).mp hv'⟩
  · rintro ⟨u,hu,hu'⟩
    exact ⟨coefficientConj σ u,mem_conjugateSpace.mpr ⟨u,hu,rfl⟩,
      (strictLead_coefficientConj σ w u s).mpr hu'⟩

#print axioms pivots_coefficientConj

end HTTrees.Exterior
