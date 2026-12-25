module

public import HTTrees.ForestRelativeCoefficients
public import HTTrees.ContractionKernelChain
public import HTTrees.ForestDifferentialInduction

@[expose] public section

namespace HTTrees.Exterior

open PowerSeries ExactCover ForestAnalytic
open scoped PowerSeries

universe u

variable {V : Type u} [LinearOrder V] [DecidableEq V]

theorem forestComparison_nat {G : SimpleGraph V} (hG : G.IsAcyclic)
    {J D : Finset V} (hJD : J ⊆ D) {m : ℕ}
    (hJ : MinRankOn G J m) (hD : MinRankOn G D m) :
    CoeffNN (forestH G D m-forestH G J m) := by
  let L := CovectorField V
  let C := forestRelativeSystem (L:=L) G J D
  intro j
  have Hleft :
      coeff j (forestH G D m - forestH G J m) =
        coeff j (@forestH V LinearOrder.toDecidableEq G D m -
          @forestH V LinearOrder.toDecidableEq G J m) :=
    congrArg (fun q : DecidableEq V => coeff j (@forestH V q G D m - @forestH V q G J m))
      (Subsingleton.elim _ _)
  rw [Hleft]
  rw [forestRelativeCoeff (L:=L) G hJD m j]
  change 0 ≤ ((coeff j ((1-X : ℤ⟦X⟧)^m*C.dimensionPrefix j) : ℤ) : ℚ)
  have HP : 0 ≤ coeff j ((1-X : ℤ⟦X⟧)^m*C.dimensionPrefix j) := by
    by_cases hj : j ≤ m
    · by_cases hj0 : j = 0
      · subst j
        simp [GradedContractionSystem.dimensionPrefix, coeff_zero_eq_constantCoeff]
      · have hDepth : C.HasDepth (covectorGround V 0) D m :=
          fun b _ _ htr => forestRelativeSystem_exact hG b hJD (Finset.Subset.rfl) hJ hD htr
        exact C.genericKernels_coeff_nonneg D hD.le_domain_card hDepth hj (Nat.pos_of_ne_zero hj0)
    · rw [GradedContractionSystem.dimensionPrefix,Finset.mul_sum,map_sum]
      apply Finset.sum_nonneg
      intro i hi
      rw [show (1-X : ℤ⟦X⟧)^m*(PowerSeries.C (Module.finrank L (C.piece i) : ℤ)*ratioSeries^i) =
        PowerSeries.C (Module.finrank L (C.piece i) : ℤ)*((1-X)^m*ratioSeries^i) by ac_rfl,
        coeff_C_mul]
      exact mul_nonneg (by exact_mod_cast Nat.zero_le _) (coeff_scale_ratio_nonnegative_of_high (by omega) i)
  exact_mod_cast HP

end HTTrees.Exterior

namespace HTTrees.ForestAnalytic

/-- E3: simultaneous coefficientwise comparison for arbitrary nested
induced forests, not only for a chain of admissible single deletions. -/
theorem forestCoefficientComparison_of_acyclic {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) : ForestCoefficientComparison G := by
  intro J D m hJD hJ hD
  by_cases hm : m ≤ 0
  · exact forestH_comparison_nonpositive_parameter hJD hm
  · let : LinearOrder V := by classical exact linearOrderOfSTO WellOrderingRel
    have H := @Exterior.forestComparison_nat V inferInstance ‹DecidableEq V› G hG J D hJD m.toNat hJ hD
    have he : (m.toNat : ℤ) = m := by omega
    exact he ▸ H

/-- Section 2's differential inequality with no comparison premise. -/
theorem forest_differential {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V)
    {m : ℤ} (hm : IsAdmissible G D m) :
    SmoothNN (differentialE ((D.card : ℚ)-m) (forestH G D m)) :=
  conditional_forest_differential hG (forestCoefficientComparison_of_acyclic hG) D hm

#print axioms forestCoefficientComparison_of_acyclic
#print axioms forest_differential

end HTTrees.ForestAnalytic
