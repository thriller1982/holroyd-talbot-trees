module

public import HTTrees.ForestRelativeSystem
public import HTTrees.ContractionDimensionSeries
public import HTTrees.ForestNormalizedDeletion

@[expose] public section

namespace HTTrees.Exterior

open PowerSeries ExactCover ForestAnalytic
open scoped PowerSeries

universe u

variable {V L : Type u} [LinearOrder V] [Field L] [CharZero L]

theorem independenceSeries_degreeSum {R : Type*} [CommSemiring R] (G : SimpleGraph V)
    (D : Finset V) (x : R) (N : ℕ) (hN : D.card < N) :
    independenceSeries G D x = ∑ i ∈ Finset.range N, (degreeFaces G D i).card • x^i := by
  classical
  unfold independenceSeries
  rw [← Finset.sum_fiberwise_of_maps_to
    (s:=independentFaces G D) (t:=Finset.range N) (g:=Finset.card)
    (fun s hs => Finset.mem_range.mpr
      ((Finset.card_le_card ((mem_independentFaces.mp hs).1)).trans_lt hN))]
  apply Finset.sum_congr rfl
  intro i hi
  change (∑ s ∈ degreeFaces G D i, x^s.card) = _
  rw [show (∑ s ∈ degreeFaces G D i, x^s.card) = ∑ _s ∈ degreeFaces G D i, x^i from
    Finset.sum_congr rfl (fun s hs => by rw [(mem_degreeFaces.mp hs).2.2]),Finset.sum_const]

theorem map_ratioSeries_rat :
    PowerSeries.map (Int.castRingHom ℚ) ratioSeries = ratio := by
  rw [ratioSeries,ratio,map_mul,PowerSeries.map_X]
  congr 1
  ext i
  simp [PowerSeries.coeff_map,geom]

/-- At each index, the normalized coefficient difference is the image
of the finite relative dimension coefficient. -/
theorem forestRelativeCoeff (G : SimpleGraph V) {J D : Finset V} (hJD : J ⊆ D)
    (m j : ℕ) :
    coeff j (forestH G D m-forestH G J m) =
      ((coeff j ((1-X : ℤ⟦X⟧)^m*(forestRelativeSystem (L:=L) G J D).dimensionPrefix j) : ℤ) : ℚ) := by
  classical
  let N := max D.card j + 1
  have hN : D.card < N := by dsimp [N]; omega
  have hN' : J.card < N := (Finset.card_le_card hJD).trans_lt hN
  let f (i : ℕ) := Module.finrank L (forestRelativeDegree (L:=L) G J D i)
  have he (i : ℕ) : ((degreeFaces G D i).card : ℚ) - ((degreeFaces G J i).card : ℚ) = (f i : ℚ) := by
    have H : (f i : ℚ)+((degreeFaces G J i).card : ℚ) = ((degreeFaces G D i).card : ℚ) := by
      exact_mod_cast forestRelativeDegree_rank (L:=L) G hJD i
    linarith
  have H : forestH G D m - forestH G J m =
      (1-X)^m * ∑ i ∈ Finset.range N, PowerSeries.C (f i : ℚ)*ratio^i := by
    simp only [forestH,scaleAt_nat,← mul_sub]
    rw [independenceSeries_degreeSum G D ratio N hN,independenceSeries_degreeSum G J ratio N hN',
      ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [nsmul_eq_mul,nsmul_eq_mul,← map_natCast PowerSeries.C,
      ← map_natCast PowerSeries.C,← sub_mul,← map_sub,he]
  have hTrunc : coeff j ((1-X)^m * ∑ i ∈ Finset.range N, PowerSeries.C (f i : ℚ)*ratio^i) =
      coeff j ((1-X)^m * ∑ i ∈ Finset.range (j+1), PowerSeries.C (f i : ℚ)*ratio^i) := by
    simp only [Finset.mul_sum,map_sum]
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by dsimp [N]; omega))
    intro i hi hn
    have hji : j < i := by
      have hh := Finset.mem_range.not.mp hn
      omega
    rw [ratio,mul_pow,show (1-X : ℚ⟦X⟧)^m*(PowerSeries.C (f i : ℚ)*(X^i*geom 1^i)) =
      X^i*((1-X)^m*PowerSeries.C (f i : ℚ)*geom 1^i) by ac_rfl,
      coeff_X_pow_mul',ite_eq_right (not_le_of_gt hji)]
  rw [H,hTrunc]
  have Hmap := (PowerSeries.coeff_map (Int.castRingHom ℚ) j
    ((1-X)^m*(forestRelativeSystem (L:=L) G J D).dimensionPrefix j)).symm
  rw [GradedContractionSystem.dimensionPrefix] at Hmap
  simpa only [map_mul,map_pow,map_one,map_sub,PowerSeries.map_X,map_sum,PowerSeries.map_C,
    Int.coe_castRingHom,Int.cast_natCast,map_ratioSeries_rat,f,GradedContractionSystem.dimensionPrefix,forestRelativeSystem] using! Hmap.symm

#print axioms forestRelativeCoeff

end HTTrees.Exterior
