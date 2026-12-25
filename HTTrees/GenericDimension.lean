module

public import HTTrees.GenericShifted
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K V : Type*} [Field K] [LinearOrder V]

local notation "Q" => MatrixFunction K V

private theorem faceCoeff_add' {L : Type*} [Field L] (u v : E L V) (s : Finset V) :
    faceCoeff (u + v) s = faceCoeff u s + faceCoeff v s := by
  simp [faceCoeff]

private theorem faceCoeff_smul' {L : Type*} [Field L] (c : L) (u : E L V) (s : Finset V) :
    faceCoeff (c • u) s = c * faceCoeff u s := by
  simp [faceCoeff]

theorem embedGroundExterior_add (u v : E K V) :
    embedGroundExterior (u+v) = embedGroundExterior u + embedGroundExterior v := by
  apply (faceBasis (K := Q) (V := V)).repr.injective
  ext s
  change faceCoeff (embedGroundExterior (u+v)) s =
    faceCoeff (embedGroundExterior u + embedGroundExterior v) s
  rw [faceCoeff_embedGroundExterior,faceCoeff_add',faceCoeff_add',
    faceCoeff_embedGroundExterior,faceCoeff_embedGroundExterior,map_add]

theorem embedGroundExterior_smul (c : K) (u : E K V) :
    embedGroundExterior (c • u) = (algebraMap K Q c : Q) • embedGroundExterior u := by
  apply (faceBasis (K := Q) (V := V)).repr.injective
  ext s
  change faceCoeff (embedGroundExterior (c • u)) s =
    faceCoeff ((algebraMap K Q c : Q) • embedGroundExterior u) s
  rw [faceCoeff_embedGroundExterior,faceCoeff_smul',faceCoeff_smul',
    faceCoeff_embedGroundExterior,map_mul]

noncomputable def embedGroundExteriorMap : E K V →ₛₗ[algebraMap K Q] E Q V :=
  ⟨⟨embedGroundExterior, embedGroundExterior_add⟩, embedGroundExterior_smul⟩

theorem strictLead_embedGroundExterior (w : V → ℕ) {u : E K V} {s : Finset V}
    (h : StrictLead w u s) : StrictLead w (embedGroundExterior u) s := by
  constructor
  · rw [faceCoeff_embedGroundExterior]
    exact fun e => h.1 ((algebraMap K Q).injective (e.trans (map_zero _).symm))
  · intro t hts ht
    exact h.2 t hts (fun e => ht (by rw [faceCoeff_embedGroundExterior,e,map_zero]))

variable [Fintype V]

/-- Scalar extension into the generic coefficient field preserves the
dimension of the original subspace. -/
theorem finrank_groundSpan (U : Submodule K (E K V)) :
    Module.finrank Q (groundSpan U) = Module.finrank K U := by
  classical
  let w := lexWeight V
  let P := pivots w U
  let B := pivotBasis w U weight_lex_injective
  let f : P → E Q V := fun i => embedGroundExterior (B i : E K V)
  have hf : LinearIndependent Q f :=
    linearIndependent_of_distinct_leads w f Subtype.val Subtype.val_injective
      (fun i => strictLead_embedGroundExterior w (strictLead_pivotBasis w U weight_lex_injective i))
  have he : groundSpan U = Submodule.span Q (Set.range f) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro q ⟨u,hu,rfl⟩
      let g : U →ₛₗ[algebraMap K Q] E Q V := LinearMap.comp embedGroundExteriorMap U.subtype
      have H := congrArg g (B.sum_repr ⟨u,hu⟩)
      simp only [map_sum,map_smulₛₗ] at H
      change (∑ i : P, algebraMap K Q (B.repr ⟨u,hu⟩ i) • f i) = embedGroundExterior u at H
      rw [← H]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i)))
    · apply Submodule.span_le.mpr
      rintro q ⟨i,rfl⟩
      exact Submodule.subset_span ⟨B i,(B i).property,rfl⟩
  rw [he,finrank_span_eq_card hf,Fintype.card_coe]
  exact card_pivots w U weight_lex_injective

theorem genericExterior_injective :
    Function.Injective (genericExterior (K := K) (V := V)) := by
  let B : Module.Basis V Q (VertexSpace Q V) := Finsupp.basisSingleOne
  let inst : Module.Finite Q (VertexSpace Q V) := Module.Finite.of_basis B
  have Hmat : LinearMap.toMatrix B B (genericVertex (K := K)) = fun i j => matrixEntry K i j := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change B.repr (genericVertex (K := K) (Finsupp.single j 1)) i = _
    rw [genericVertex_single_one]
    classical
    simp [B,Finsupp.single_apply]
  have hdet : (genericVertex (K := K) (V := V)).det ≠ 0 := by
    rw [← LinearMap.det_toMatrix B,Hmat]
    exact generic_matrix_det_ne_zero
  have hker : LinearMap.ker (genericVertex (K := K) (V := V)) = ⊥ := by
    by_contra hn
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  exact ExteriorAlgebra.map_injective_field hker

theorem generic_pivot_dimension (U : Submodule K (E K V)) :
    (pivots (lexWeight V) ((groundSpan U).map (genericExterior (K := K)).toLinearMap)).card
      = Module.finrank K U := by
  rw [card_pivots _ _ weight_lex_injective, ← finrank_groundSpan U]
  let g := (genericExterior (K := K) (V := V)).toLinearMap
  have hg : Function.Injective (g.domRestrict (groundSpan U)) :=
    (genericExterior_injective (K := K) (V := V)).comp Subtype.val_injective
  change Module.finrank Q ((groundSpan U).map g) = _
  rw [← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective _ hg).finrank_eq.symm

#print axioms generic_pivot_dimension

#print axioms finrank_groundSpan

end HTTrees.Exterior
