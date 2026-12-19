module

public import HTTrees.ExteriorHomologyPositivity
public import HTTrees.ExteriorAtomicNumeratorMass

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem ratioSubstQ_geom_neg : ratioSubstQ (geom (-1)) = 1-X := by
  have H := congrArg ratioSubstQ one_add_X_mul_geom_neg
  have E : ratioSubstQ (X : ℚ⟦X⟧) = ratio := PowerSeries.substAlgHom_X _
  rw [map_mul,map_add,map_one,E] at H
  have H' := congrArg (fun t : ℚ⟦X⟧ => (1-X)*t) H
  change (1-X)*((1+ratio)*ratioSubstQ (geom (-1)))=(1-X)*1 at H'
  rw [← mul_assoc,mul_add,mul_one,q_mul_ratio,sub_add_cancel,one_mul] at H'
  exact H'

theorem numeratorNormalize_geom_neg_mul (m : ℕ) (Q : ℚ⟦X⟧) :
    numeratorNormalize m (geom (-1)*Q)=numeratorNormalize (m+1) Q := by
  simp only [numeratorNormalize,map_mul,ratioSubstQ_geom_neg,pow_succ,mul_assoc]

theorem atomicQuotaMass_mono_prefix {H : ℚ⟦X⟧} {k : ℕ}
    (hH : ∀ i≤k, 0≤coeff i H) (b : ℕ) :
    Monotone (atomicQuotaMass H k b) := by
  intro s t hst
  exact Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (atomicQuotaLayer_mono _ _ hst)
      (hH i (by have := Finset.mem_range.mp hi; omega)))

universe u

variable {V : Type u} [Fintype V] [LinearOrder V]

theorem homology_correction_mass_mono {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D C A : Finset V} (hDA : D⊆A) {k b : ℕ} (hm : MinRankOn G D (k+b+1))
    (hC : Independent G C) (a : V → CovectorField V) (ha : ∀ x∉C, a x=0)
    (hn : ∀ x∈D∩C, a x≠0) :
    Monotone (numeratorAtomicMass (geom (-1)*ratSeries (homologySeries G D a)) k b) := by
  unfold numeratorAtomicMass
  rw [numeratorNormalize_geom_neg_mul,numeratorNormalize_ratSeries]
  apply atomicQuotaMass_mono_prefix _ b
  intro i hi
  exact forestHomology_normalized_prefix_nonneg hG hDA hm
    (hm.le_domain_card.trans (Finset.card_le_card hDA)) hC a ha hn (by omega)

theorem transition_homologyDifference_mass_mono {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D C : Finset V} {v : V} (hv : v∈D) (hCJ : C⊆outsideClosed G D v)
    {p b : ℕ} (hm : MinRankOn G D (p+b+1)) (hC : Independent G C)
    (a a' : V → CovectorField V) (ha : ∀ x∉C, a x=0) (han : ∀ x∈C, a x≠0)
    (ha' : ∀ x∉insert v C, a' x=0) (ha'n : ∀ x∈insert v C, a' x≠0) :
    Monotone (numeratorAtomicMass (geom (-1)*(ratSeries (homologySeries G (D.erase v) a) -
      ratSeries (homologySeries G (outsideClosed G D v) a))) p b) := by
  rw [← map_sub,← (independent_support_transition_homology hv hCJ hC a a' ha han ha' ha'n).2]
  exact homology_correction_mass_mono hG (A:=D) le_rfl hm
    (independent_insert_iff.mpr ⟨hC,fun x hx => (mem_outsideClosed.mp (hCJ hx)).2.2⟩) a' ha'
    (fun x hx => ha'n x (Finset.mem_inter.mp hx).2)

#print axioms transition_homologyDifference_mass_mono

end HTTrees.Exterior
