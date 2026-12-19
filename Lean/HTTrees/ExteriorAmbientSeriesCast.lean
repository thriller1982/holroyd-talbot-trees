module

public import HTTrees.ExteriorAmbientCuts
public import HTTrees.ExteriorTransitionMeasures

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

theorem gradedDimensionSeries_forestImage (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) :
    gradedDimensionSeries (covectorForestImage G D a) =
      PowerSeries.map (Int.castRingHom ℚ) (imageSeries G D (fun x => algebraMap ℚ Lₙ (a x))) := by
  ext k
  rw [gradedDimensionSeries,coeff_mk,coeff_map,imageSeries,coeff_mk]
  change ((Module.finrank Lₙ ↥((covectorForestImage G D a).piece k) : ℕ) : ℚ) = _
  simp [covectorForestImage,GradedContractionSystem.image,forestGradedSystem,contractionLinear] <;> rfl

theorem gradedDimensionSeries_forestKernel (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) :
    gradedDimensionSeries (covectorForestKernel G D a) =
      PowerSeries.map (Int.castRingHom ℚ) (cycleSeries G D (fun x => algebraMap ℚ Lₙ (a x))) := by
  ext k
  rw [gradedDimensionSeries,coeff_mk,coeff_map,cycleSeries,coeff_mk]
  simp [covectorForestKernel,GradedContractionSystem.kernel,forestGradedSystem,contractionLinear] <;> rfl

theorem gradedDimensionSeries_forestAmbientSum (G : SimpleGraph Vₙ) (D J : Finset Vₙ) (a : Vₙ → ℚ) :
    gradedDimensionSeries (covectorForestAmbientSum G D J a) =
      PowerSeries.map (Int.castRingHom ℚ) (ambientSumSeries G D J (fun x => algebraMap ℚ Lₙ (a x))) := by
  ext k
  rw [gradedDimensionSeries,coeff_mk,coeff_map,ambientSumSeries,coeff_mk]
  simp [covectorForestAmbientSum,covectorForestImage,covectorForestKernel,GradedContractionSystem.sup,
    GradedContractionSystem.image,GradedContractionSystem.kernel,forestGradedSystem,contractionLinear] <;> rfl

noncomputable def ratioSubstQ : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ :=
  PowerSeries.substAlgHom (show HasSubst ratio from HasSubst.of_constantCoeff_zero' (by simp [ratio]))

noncomputable def dimensionNormalize (m : ℕ) (P : ℤ⟦X⟧) : ℚ⟦X⟧ :=
  (1-X)^m * ratioSubstQ (PowerSeries.map (Int.castRingHom ℚ) P)

theorem dimensionNormalize_add (m : ℕ) (P Q : ℤ⟦X⟧) :
    dimensionNormalize m (P+Q) = dimensionNormalize m P + dimensionNormalize m Q := by
  simp only [dimensionNormalize,map_add,mul_add]

theorem dimensionNormalize_sub (m : ℕ) (P Q : ℤ⟦X⟧) :
    dimensionNormalize m (P-Q) = dimensionNormalize m P - dimensionNormalize m Q := by
  simp only [dimensionNormalize,map_sub,mul_sub]

theorem dimensionNormalize_zero (m : ℕ) : dimensionNormalize m 0 = 0 := by
  simp [dimensionNormalize]

theorem dimensionNormalize_X_mul (m : ℕ) (P : ℤ⟦X⟧) :
    dimensionNormalize (m+1) (X*P) = X*dimensionNormalize m P := by
  let S := ratioSubstQ (PowerSeries.map (Int.castRingHom ℚ) P)
  have E : ratioSubstQ (X : ℚ⟦X⟧)=ratio := PowerSeries.substAlgHom_X _
  simp only [dimensionNormalize,map_mul,PowerSeries.map_X,E,pow_succ]
  change ((1-X)^m*(1-X))*(ratio*S)=X*((1-X)^m*S)
  calc
    _ = (1-X)^m*((1-X)*ratio)*S := by ring
    _ = _ := by rw [q_mul_ratio]; ring

theorem dimensionNormalize_more_depth (m c : ℕ) (P : ℤ⟦X⟧) :
    dimensionNormalize (m+c) P = (1-X)^c*dimensionNormalize m P := by
  simp only [dimensionNormalize,pow_add]
  ring

theorem dimensionNormalize_list_sum {I : Type*} (m : ℕ) (l : List I) (P : I → ℤ⟦X⟧) :
    dimensionNormalize m (l.map P).sum = (l.map (fun i => dimensionNormalize m (P i))).sum := by
  induction l with
  | nil => simp [dimensionNormalize_zero]
  | cons i l ih => simp only [List.map_cons,List.sum_cons,dimensionNormalize_add,ih]

theorem ExteriorAmbient.forestImage_normalization (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) (m : ℕ) :
    (ExteriorAmbient.forestImage G D a).normalization m =
      dimensionNormalize m (imageSeries G D (fun x => algebraMap ℚ Lₙ (a x))) := by
  let A := ExteriorAmbient.forestImage G D a
  change shiftedNormalized (covectorGradedFaces A.extended) m = _
  rw [covectorGradedFaces_normalized A.extended A.extendedContract A.extendedGrade]
  change (1-X)^m * ratioSubstQ (gradedDimensionSeries (covectorForestImage G D a)) = _
  rw [gradedDimensionSeries_forestImage]
  rfl

theorem ExteriorAmbient.forestKernel_normalization (G : SimpleGraph Vₙ) (D : Finset Vₙ) (a : Vₙ → ℚ) (m : ℕ) :
    (ExteriorAmbient.forestKernel G D a).normalization m =
      dimensionNormalize m (cycleSeries G D (fun x => algebraMap ℚ Lₙ (a x))) := by
  let A := ExteriorAmbient.forestKernel G D a
  change shiftedNormalized (covectorGradedFaces A.extended) m = _
  rw [covectorGradedFaces_normalized A.extended A.extendedContract A.extendedGrade]
  change (1-X)^m * ratioSubstQ (gradedDimensionSeries (covectorForestKernel G D a)) = _
  rw [gradedDimensionSeries_forestKernel]
  rfl

theorem ExteriorAmbient.forestAmbientSum_normalization (G : SimpleGraph Vₙ) (D J : Finset Vₙ)
    (a : Vₙ → ℚ) (m : ℕ) :
    ((ExteriorAmbient.forestImage G D a).sup (ExteriorAmbient.forestKernel G J a)).normalization m =
      dimensionNormalize m (ambientSumSeries G D J (fun x => algebraMap ℚ Lₙ (a x))) := by
  let A := (ExteriorAmbient.forestImage G D a).sup (ExteriorAmbient.forestKernel G J a)
  change shiftedNormalized (covectorGradedFaces A.extended) m = _
  rw [covectorGradedFaces_normalized A.extended A.extendedContract A.extendedGrade]
  change (1-X)^m * ratioSubstQ (gradedDimensionSeries (covectorForestAmbientSum G D J a)) = _
  rw [gradedDimensionSeries_forestAmbientSum]
  rfl

#print axioms gradedDimensionSeries_forestImage
#print axioms gradedDimensionSeries_forestKernel
#print axioms gradedDimensionSeries_forestAmbientSum
#print axioms dimensionNormalize_X_mul
#print axioms ExteriorAmbient.forestAmbientSum_normalization

end HTTrees.Exterior
