module

public import HTTrees.ExteriorAmbientSum
public import HTTrees.ExteriorScalarSup
public import HTTrees.GenericShifted

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Mₙ" => MatrixFunction ℚ (Fin n)
local notation "Lₙ" => CovectorField (Fin n)

noncomputable local instance : Algebra Mₙ Lₙ := matrixFunctionToCovector.toAlgebra

set_option maxHeartbeats 600000 in
theorem covector_rational_shifted_pivots (U : Submodule ℚ (E ℚ Vₙ)) :
    pivots (lexWeight Vₙ) ((scalarGroundSpan (Q:=Lₙ) U).map (matrixExterior (covectorMatrix n)).toLinearMap) =
    pivots (lexWeight Vₙ) ((groundSpan U).map (genericExterior (K:=ℚ)).toLinearMap) := by
  letI : Module.Finite Lₙ (E Lₙ Vₙ) := Module.Finite.of_basis faceBasis
  have E (u : E ℚ Vₙ) : exteriorScalarEmbed (Q:=Lₙ) (embedGroundExterior u) =
      exteriorScalarEmbed (Q:=Lₙ) u := by
    apply (faceBasis (K:=Lₙ) (V:=Vₙ)).repr.injective
    ext s
    change faceCoeff (L:=Lₙ) (exteriorScalarEmbed (K:=Mₙ) (Q:=Lₙ) (embedGroundExterior u)) s =
      faceCoeff (L:=Lₙ) (exteriorScalarEmbed (K:=ℚ) (Q:=Lₙ) u) s
    rw [faceCoeff_exteriorScalarEmbed,faceCoeff_embedGroundExterior,faceCoeff_exteriorScalarEmbed]
    simp only [eq_ratCast,map_ratCast]
  have H : scalarGroundSpan (Q:=Lₙ) U = scalarGroundSpan (Q:=Lₙ) (groundSpan U) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro u ⟨x,hx,rfl⟩
      rw [← E]
      exact Submodule.subset_span ⟨embedGroundExterior x,Submodule.subset_span ⟨x,hx,rfl⟩,rfl⟩
    · rw [finrank_scalarGroundSpan,finrank_scalarGroundSpan,finrank_groundSpan]
  rw [H,covector_matrix_pivots]

noncomputable def rationalForestKernel (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) :
    GradedContractionSystem ℚ Vₙ (E ℚ Vₙ) := (forestGradedSystem G D).kernel a

noncomputable def rationalForestImage (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) :
    GradedContractionSystem ℚ Vₙ (E ℚ Vₙ) := (forestGradedSystem G D).image a

theorem scalarForestKernel_piece (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) (k : ℕ) :
    scalarGroundSpan (Q:=Lₙ) ((rationalForestKernel G D a).piece k) =
      (covectorForestKernel G D a).piece k := by
  change scalarGroundSpan (Q:=Lₙ) (CycleSpace (contraction a) (degreeSpace G D k)) =
    CycleSpace (contraction (fun x => algebraMap ℚ Lₙ (a x))) (degreeSpace G D k)
  rw [scalarGroundSpan_cycleSpace _ _ (fun x => (exteriorScalarEmbed_contraction a x).symm)]
  exact congrArg (CycleSpace (contraction (fun x => algebraMap ℚ Lₙ (a x)))) (scalarGroundSpan_faceSpan _)

theorem scalarForestImage_piece (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) (k : ℕ) :
    scalarGroundSpan (Q:=Lₙ) ((rationalForestImage G D a).piece k) =
      (covectorForestImage G D a).piece k := by
  change scalarGroundSpan (Q:=Lₙ) ((degreeSpace G D (k+1)).map (contraction a)) =
    (degreeSpace G D (k+1)).map (contraction (fun x => algebraMap ℚ Lₙ (a x)))
  rw [← scalarGroundSpan_map _ _ (fun x => (exteriorScalarEmbed_contraction a x).symm)]
  exact congrArg (Submodule.map (contraction (fun x => algebraMap ℚ Lₙ (a x)))) (scalarGroundSpan_faceSpan _)

theorem covector_rational_total_pivots (U : GradedContractionSystem ℚ Vₙ (E ℚ Vₙ))
    (W : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (H : ∀ i, scalarGroundSpan (Q:=Lₙ) (U.piece i)=W.piece i) :
    pivots (lexWeight Vₙ) (covectorImageTotal W 0) =
      pivots (lexWeight Vₙ) ((groundSpan (⨆ i, U.piece i)).map (genericExterior (K:=ℚ)).toLinearMap) := by
  rw [covectorImageTotal,← Submodule.map_iSup,← covector_rational_shifted_pivots,scalarGroundSpan_iSup]
  congr 2
  exact iSup_congr (fun i => (H i).symm)

#print axioms covector_rational_total_pivots
#print axioms scalarForestKernel_piece
#print axioms scalarForestImage_piece

end HTTrees.Exterior
