module

public import HTTrees.GenericExterior


@[expose] public section

namespace HTTrees.Exterior

variable {K V : Type*} [Field K] [LinearOrder V]

local notation "Q" => MatrixFunction K V

theorem rationalShear_fixes_base (c k : K) {lo hi : V} (hne : hi ≠ lo) :
    rationalShearEquiv c lo hi hne (algebraMap K Q k) = algebraMap K Q k := by
  rw [IsScalarTower.algebraMap_apply K (MatrixPolynomial K V) Q, rationalShearEquiv,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap (MatrixPolynomial K V) Q
    ((polyShearEquiv c lo hi hne) (algebraMap K (MatrixPolynomial K V) k)) = _
  rw [AlgEquiv.commutes]

/-- View the ground-field exterior vector inside the generic field
by applying the coefficient field embedding in the fixed monomial basis. -/
noncomputable def embedGroundExterior (u : E K V) : E Q V :=
  faceBasis.repr.symm (Finsupp.mapRange (algebraMap K Q) (map_zero _) (faceBasis.repr u))

theorem faceCoeff_embedGroundExterior (u : E K V) (s : Finset V) :
    faceCoeff (embedGroundExterior u) s = algebraMap K Q (faceCoeff u s) := by
  unfold faceCoeff embedGroundExterior
  rw [LinearEquiv.apply_symm_apply,Finsupp.mapRange_apply]

/-- Linear span over the generic field of a subspace defined over K. -/
noncomputable def groundSpan (U : Submodule K (E K V)) : Submodule Q (E Q V) :=
  Submodule.span Q (embedGroundExterior '' (U : Set (E K V)))

theorem conjugate_groundSpan (U : Submodule K (E K V)) (c : K) {lo hi : V} (hne : hi ≠ lo) :
    conjugateSpace (rationalShearEquiv c lo hi hne) (groundSpan U) = groundSpan U := by
  let σ := rationalShearEquiv c lo hi hne
  let inst : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have fixes (u : E K V) : coefficientConj σ (embedGroundExterior u) = embedGroundExterior u := by
    apply (faceBasis (K := Q) (V := V)).repr.injective
    ext s
    change faceCoeff (coefficientConj σ (embedGroundExterior u)) s =
      faceCoeff (embedGroundExterior u) s
    rw [faceCoeff_coefficientConj,faceCoeff_embedGroundExterior]
    exact rationalShear_fixes_base c (faceCoeff u s) hne
  change (Submodule.span Q _).map (coefficientConj σ) = Submodule.span Q _
  rw [Submodule.map_span]
  congr 1
  ext u
  constructor
  · rintro ⟨v,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,(fixes z).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨embedGroundExterior z,⟨z,hz,rfl⟩,fixes z⟩

variable [Fintype V]

/-- All the initial families over the common generic matrix are shifted.
No nonzero denominator or generic-pivot choice is an added hypothesis. -/
theorem generic_lexPivots_shifted (U : Submodule K (E K V)) :
    ShiftedFamily (pivots (lexWeight V) ((groundSpan U).map (genericExterior (K := K)).toLinearMap)) := by
  apply lexPivots_shifted_of_conjugate_shears
  intro lo hi hlohi
  have hne : hi ≠ lo := Ne.symm hlohi.ne
  refine ⟨rationalShearEquiv (1 : K) lo hi hne, ?_⟩
  have H := generic_shear_eq_conjugate (U := groundSpan U) (1 : K) hne
    (conjugate_groundSpan U 1 hne)
  simpa only [map_one] using H

#print axioms generic_lexPivots_shifted

end HTTrees.Exterior
