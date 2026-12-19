module

public import HTTrees.ExteriorIndependentSupportSeries
public import HTTrees.ExteriorAmbientSum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries
open scoped BigOperators PowerSeries

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V] [Fintype V]

noncomputable def ambientSumSeries (G : SimpleGraph V) (D J : Finset V) (a : V → L) : ℤ⟦X⟧ :=
  PowerSeries.mk fun k => Module.finrank L ↥(FirstImage (contraction a) (degreeSpace G D (k+1)) ⊔
    FirstKernel (contraction a) (degreeSpace G J k))

/-- The extra contribution in the independent-support ambient sum is exactly
the homology of the link. -/
theorem ambientSumSeries_eq_image_add_link_homology {G : SimpleGraph V} {D J : Finset V}
    (hJD : J⊆D) (a : V → L) (ha : ∀ x∉J, a x=0) :
    ambientSumSeries G D J a = imageSeries G D a + homologySeries G J a := by
  letI : Module.Finite L (E L V) := Module.Finite.of_basis faceBasis
  ext k
  rw [ambientSumSeries,coeff_mk,map_add,imageSeries,coeff_mk]
  let I := FirstImage (contraction a) (degreeSpace G D (k+1))
  let K := FirstKernel (contraction a) (degreeSpace G J k)
  let B := FirstImage (contraction a) (degreeSpace G J (k+1))
  have HE : I⊓K=B := exterior_image_inf_kernel_of_support G hJD a ha k
  have H := Submodule.finrank_sup_add_finrank_inf_eq I K
  rw [HE] at H
  have H' := congrArg (coeff k) (cycleSeries_eq_image_add_homology G J a)
  rw [map_add,cycleSeries,imageSeries,coeff_mk,coeff_mk] at H'
  change (Module.finrank L K : ℤ) =
    (Module.finrank L B : ℤ) + coeff k (homologySeries G J a) at H'
  have HZ : (Module.finrank L ↥(I⊔K) : ℤ) + (Module.finrank L B : ℤ) =
      (Module.finrank L I : ℤ) + (Module.finrank L K : ℤ) := by exact_mod_cast H
  change (Module.finrank L ↥(I⊔K) : ℤ) = (Module.finrank L I : ℤ)+coeff k (homologySeries G J a)
  rw [H'] at HZ
  omega

/-- Homological form of the pre- and post-addition thresholds (T2) before
division by the common generating series. -/
theorem independent_support_transition_image_measures {G : SimpleGraph V}
    {D C : Finset V} {v : V} (hv : v∈D)
    (hC : C⊆outsideClosed G D v) (hCI : Independent G C)
    (a b : V → L) (ha : ∀ x∉C, a x=0) (han : ∀ x∈C, a x≠0)
    (hb : ∀ x∉insert v C, b x=0) (hbn : ∀ x∈insert v C, b x≠0) :
    (1+X)*imageSeries G D a =
      independenceSeries G D X - (homologySeries G (D.erase v) a +
        X*homologySeries G (outsideClosed G D v) a) ∧
    (1+X)*imageSeries G D b =
      independenceSeries G D X - (homologySeries G (D.erase v) a -
        homologySeries G (outsideClosed G D v) a) := by
  obtain ⟨H₁,H₂⟩ := independent_support_transition_homology hv hC hCI a b ha han hb hbn
  exact ⟨by rw [(exterior_dimension_defect G D a).1,H₁],
    by rw [(exterior_dimension_defect G D b).1,H₂]⟩

#print axioms ambientSumSeries_eq_image_add_link_homology
#print axioms independent_support_transition_image_measures

end HTTrees.Exterior
