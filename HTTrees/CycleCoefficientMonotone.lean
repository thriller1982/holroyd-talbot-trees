module

public import HTTrees.ExteriorHomologyPositivity
public import HTTrees.ExteriorT4Numerators

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V L : Type*} [LinearOrder V] [Fintype V] [Field L] [CharZero L]

theorem normalized_cycle_eq_forestH_add (G : SimpleGraph V) (D : Finset V) (a : V → L) (m : ℕ) :
    dimensionNormalize m (cycleSeries G D a)=
      forestH G D ((m+1 : ℕ) : ℤ)+ratio*dimensionNormalize (m+1) (homologySeries G D a) := by
  have E := congrArg (fun P : ℤ⟦X⟧ => ratioSubstQ (ratSeries P)) (exterior_dimension_defect G D a).2
  have RX : ratioSubstQ (X : ℚ⟦X⟧)=ratio := PowerSeries.substAlgHom_X _
  have RI : ratioSubstQ (independenceSeries G D (X : ℚ⟦X⟧))=independenceSeries G D ratio := by
    simp [independenceSeries,RX]
  have HX : ratSeries (X : ℤ⟦X⟧) = (X : ℚ⟦X⟧) := PowerSeries.map_X _
  simp only [map_mul,map_add,map_one,ratSeries_independence,HX,RX,RI,
    one_add_ratio_eq_geom] at E
  have P := congrArg (fun x : ℚ⟦X⟧ => (1-X : ℚ⟦X⟧)*x) E
  rw [← mul_assoc,q_mul_geom,one_mul] at P
  simp only [dimensionNormalize,forestH,scaleAt_nat,ratSeries]
  conv_lhs => rw [show PowerSeries.map (Int.castRingHom ℚ) (cycleSeries G D a)=
      ratSeries (cycleSeries G D a) from rfl,P]
  rw [pow_succ]
  simp only [ratSeries]
  ring

theorem coeff_ratio_mul_succ (H : ℚ⟦X⟧) (i : ℕ) :
    coeff (i+1) (ratio*H)=coeff i (ratio*H)+coeff i H := by
  have E := congrArg (fun h : ℚ⟦X⟧ => h*H) q_mul_ratio
  rw [mul_assoc,sub_mul,one_mul] at E
  have Q := congrArg (coeff (i+1)) E
  rw [map_sub,coeff_succ_X_mul,coeff_succ_X_mul] at Q
  linarith only [Q]

theorem normalized_cycle_monotone_of_forestH {G : SimpleGraph V} (D : Finset V) (a : V → L)
    {m i : ℕ}
    (hH : coeff i (forestH G D ((m+1 : ℕ) : ℤ))≤coeff (i+1) (forestH G D ((m+1 : ℕ) : ℤ)))
    (hHom : 0≤coeff i (dimensionNormalize (m+1) (homologySeries G D a))) :
    coeff i (dimensionNormalize m (cycleSeries G D a))≤coeff (i+1) (dimensionNormalize m (cycleSeries G D a)) := by
  rw [normalized_cycle_eq_forestH_add,map_add,map_add,coeff_ratio_mul_succ]
  linarith only [hH,hHom]

theorem normalized_cycle_first_ge_one {G : SimpleGraph V} (D : Finset V) (a : V → L)
    {m : ℕ} (hH : 1≤coeff 1 (forestH G D ((m+1 : ℕ) : ℤ)))
    (hHom : 0≤coeff 0 (dimensionNormalize (m+1) (homologySeries G D a))) :
    1≤coeff 1 (dimensionNormalize m (cycleSeries G D a)) := by
  let H := dimensionNormalize (m+1) (homologySeries G D a)
  have h0 : coeff 0 (ratio*H)=0 := by
    rw [ratio,mul_assoc,coeff_zero_X_mul]
  have E := coeff_ratio_mul_succ H 0
  rw [h0] at E
  simp only [zero_add] at E
  have K : 0≤coeff 1 (ratio*H) := E.symm ▸ hHom
  rw [normalized_cycle_eq_forestH_add,map_add]
  exact hH.trans (le_add_of_nonneg_right K)

theorem normalized_cycle_first_three_order {G : SimpleGraph V} (D : Finset V) (a : V → L)
    {m : ℕ}
    (hH : 1≤coeff 1 (forestH G D ((m+1 : ℕ) : ℤ)) ∧
      coeff 1 (forestH G D ((m+1 : ℕ) : ℤ))≤coeff 2 (forestH G D ((m+1 : ℕ) : ℤ)))
    (h3 : coeff 2 (forestH G D ((m+1 : ℕ) : ℤ))≤coeff 3 (forestH G D ((m+1 : ℕ) : ℤ)))
    (hHom : ∀ i≤2,0≤coeff i (dimensionNormalize (m+1) (homologySeries G D a))) :
    1≤coeff 1 (dimensionNormalize m (cycleSeries G D a)) ∧
      coeff 1 (dimensionNormalize m (cycleSeries G D a))≤coeff 2 (dimensionNormalize m (cycleSeries G D a)) ∧
      coeff 2 (dimensionNormalize m (cycleSeries G D a))≤coeff 3 (dimensionNormalize m (cycleSeries G D a)) :=
  ⟨normalized_cycle_first_ge_one D a hH.1 (hHom 0 (by decide)),
   normalized_cycle_monotone_of_forestH D a hH.2 (hHom 1 (by decide)),
   normalized_cycle_monotone_of_forestH D a h3 (hHom 2 (by decide))⟩

#print axioms normalized_cycle_monotone_of_forestH

end HTTrees.Exterior
