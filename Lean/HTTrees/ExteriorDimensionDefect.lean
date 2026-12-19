module

public import HTTrees.ExteriorDimensionSeries
public import HTTrees.ExteriorPartsRank
public import HTTrees.RelativeExact

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries
open scoped PowerSeries

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V] [Fintype V]

noncomputable def imageSeries (G : SimpleGraph V) (D : Finset V) (a : V → L) : ℤ⟦X⟧ :=
  PowerSeries.mk (fun r => Module.finrank L ((degreeSpace G D (r+1)).map (contraction a)))

noncomputable def homologySeries (G : SimpleGraph V) (D : Finset V) (a : V → L) : ℤ⟦X⟧ :=
  PowerSeries.mk (fun r => Module.finrank L
    (HomologyAt (contraction a) (degreeSpace G D r) (degreeSpace G D (r+1))))

/-- Cycles are the sum of boundaries and homology, coefficient by
coefficient, for an arbitrary supported contraction. -/
theorem cycleSeries_eq_image_add_homology (G : SimpleGraph V) (D : Finset V) (a : V → L) :
    cycleSeries G D a=imageSeries G D a+homologySeries G D a := by
  letI : Module.Finite L (E L V) := Module.Finite.of_basis faceBasis
  ext r
  rw [map_add,cycleSeries,imageSeries,homologySeries,coeff_mk,coeff_mk,coeff_mk]
  have H := finrank_source_add_homology (b:=contraction a)
    (S:=degreeSpace G D r) (T:=degreeSpace G D (r+1)) (fun w hw =>
      ⟨contraction_mem_degreeSpace G D a r hw,contraction_sq_eq_zero a w⟩)
  have H' := dimension_split (contraction a) (degreeSpace G D (r+1))
  omega

theorem independenceSeries_eq_cycle_add_shift_image (G : SimpleGraph V) (D : Finset V) (a : V → L) :
    independenceSeries G D (X : ℤ⟦X⟧)=cycleSeries G D a+X*imageSeries G D a := by
  ext r
  rw [coeff_independenceSeries_X,map_add]
  cases r with
  | zero =>
    rw [coeff_zero_X_mul,add_zero,cycleSeries,coeff_mk,degreeZero_cycleSpace,finrank_degreeSpace]
  | succ k =>
    rw [coeff_succ_X_mul,cycleSeries,coeff_mk,imageSeries,coeff_mk]
    have H := dimension_split (contraction a) (degreeSpace G D (k+1))
    rw [finrank_degreeSpace] at H
    omega

/-- Dimension deficit formulas used in (T2) and (T4).
They apply in all ranks without assuming that homology is zero. -/
theorem exterior_dimension_defect (G : SimpleGraph V) (D : Finset V) (a : V → L) :
    (1+X)*imageSeries G D a=independenceSeries G D X-homologySeries G D a ∧
    (1+X)*cycleSeries G D a=independenceSeries G D X+X*homologySeries G D a := by
  have H := cycleSeries_eq_image_add_homology G D a
  rw [independenceSeries_eq_cycle_add_shift_image G D a]
  constructor <;> rw [H] <;> ring

#print axioms exterior_dimension_defect

end HTTrees.Exterior
