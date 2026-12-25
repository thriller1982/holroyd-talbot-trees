module

public import HTTrees.TreeSecondStartDepth
public import HTTrees.ExteriorDimensionDefect
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover PowerSeries
open scoped PowerSeries

variable {n : ℕ}

local notation "Lₙ" => CovectorField (Fin n)

theorem ExteriorAmbient.normalization_kernelAgain_of_exact (A : ExteriorAmbient n) (b : Fin n→ℚ)
    (ex : ∀ j, A.extended.Exact (fun x => algebraMap ℚ Lₙ (b x)) j) (m : ℕ) :
    (A.kernelAgain b).normalization m=A.normalization (m+1) := by
  let C := A.extended
  let b' : Fin n→Lₙ := fun x => algebraMap ℚ Lₙ (b x)
  let B := A.kernelAgain b
  letI : Module.Finite Lₙ (E Lₙ (Fin n)) := Module.Finite.of_basis faceBasis
  have E : gradedDimensionSeries C=(1+X)*gradedDimensionSeries B.extended := by
    rw [add_mul,one_mul]
    ext k
    rw [map_add]
    cases k with
    | zero =>
      rw [coeff_zero_X_mul,add_zero,gradedDimensionSeries,gradedDimensionSeries,coeff_mk,coeff_mk]
      change (Module.finrank Lₙ (C.piece 0):ℚ)=Module.finrank Lₙ ((C.kernel b').piece 0)
      rw [C.kernel_piece_zero b']
    | succ k =>
      rw [coeff_succ_X_mul,gradedDimensionSeries,gradedDimensionSeries,coeff_mk,coeff_mk,coeff_mk]
      have h := C.kernel_rank_step b' k (ex k)
      exact_mod_cast h
  change shiftedNormalized (covectorGradedFaces B.extended) m =
    shiftedNormalized (covectorGradedFaces C) (m+1)
  rw [covectorGradedFaces_normalized B.extended B.extendedContract B.extendedGrade,
    covectorGradedFaces_normalized C A.extendedContract A.extendedGrade]
  change ((1-X)^m : ℚ⟦X⟧)*ratioSubstQ (gradedDimensionSeries B.extended) =
    (1-X)^(m+1)*ratioSubstQ (gradedDimensionSeries C)
  have R : ratioSubstQ (X : ℚ⟦X⟧)=ratio := PowerSeries.substAlgHom_X _
  rw [E,map_mul,map_add,map_one,R,pow_succ]
  have Q : ((1-X) : ℚ⟦X⟧)*(1+ratio)=1 := by rw [mul_add,mul_one,q_mul_ratio,sub_add_cancel]
  rw [mul_assoc ((1-X)^m),← mul_assoc (1-X),Q,one_mul]

theorem dimensionNormalize_one_add_X (m : ℕ) (Q : ℤ⟦X⟧) :
    dimensionNormalize (m+1) ((1+X)*Q)=dimensionNormalize m Q := by
  rw [add_mul,one_mul,dimensionNormalize_add,dimensionNormalize_X_mul,
    dimensionNormalize_more_depth,pow_one,← add_mul,sub_add_cancel,one_mul]

/-- On the exceptional branch the second contracting homotopy costs
exactly one power of 1+z on either ambient; first homology is retained
with the correct sign and shift. -/
theorem j7_exceptional_normalizations (G : SimpleGraph (Fin n)) (J H : Finset (Fin n)) (a b : Fin n→ℚ)
    (exJ : ∀ j, (ExteriorAmbient.forestImage G J a).extended.Exact (fun x => algebraMap ℚ Lₙ (b x)) j)
    (exH : ∀ j, (ExteriorAmbient.forestKernel G H a).extended.Exact (fun x => algebraMap ℚ Lₙ (b x)) j)
    (hh : homologySeries G H (fun x => algebraMap ℚ Lₙ (a x)) =
      homologySeries G J (fun x => algebraMap ℚ Lₙ (a x))) (m : ℕ) :
    let hom := homologySeries G J (fun x => algebraMap ℚ Lₙ (a x))
    ((ExteriorAmbient.forestImage G J a).kernelAgain b).normalization m =
      dimensionNormalize (m+2) (independenceSeries G J X-hom) ∧
    ((ExteriorAmbient.forestKernel G H a).kernelAgain b).normalization m =
      dimensionNormalize (m+2) (independenceSeries G H X+X*hom) := by
  dsimp only
  constructor
  · rw [ExteriorAmbient.normalization_kernelAgain_of_exact _ _ exJ,ExteriorAmbient.forestImage_normalization,
      ← (exterior_dimension_defect G J (fun x => algebraMap ℚ Lₙ (a x))).1,dimensionNormalize_one_add_X]
  · rw [ExteriorAmbient.normalization_kernelAgain_of_exact _ _ exH,ExteriorAmbient.forestKernel_normalization,
      ← hh,← (exterior_dimension_defect G H (fun x => algebraMap ℚ Lₙ (a x))).2,dimensionNormalize_one_add_X]

#print axioms ExteriorAmbient.normalization_kernelAgain_of_exact
#print axioms j7_exceptional_normalizations

end HTTrees.Exterior
