module

public import HTTrees.ExteriorNormalizedBranchMeasures
public import HTTrees.QuotaAtomicContinuation
public import HTTrees.ForestMomentSubstitution

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped BigOperators PowerSeries

variable {V L : Type*} [Field L] [CharZero L] [LinearOrder V] [Fintype V]

noncomputable def ratSeries : ℤ⟦X⟧ →+* ℚ⟦X⟧ :=
  PowerSeries.map (Int.castRingHom ℚ)

theorem ratSeries_independence (G : SimpleGraph V) (D : Finset V) :
    ratSeries (independenceSeries G D (X : ℤ⟦X⟧)) = independenceSeries G D (X : ℚ⟦X⟧) := by
  simp only [independenceSeries,ratSeries,map_sum,map_pow,PowerSeries.map_X]

theorem ratSeries_exterior_image_defect (G : SimpleGraph V) (D : Finset V) (a : V → L) :
    ratSeries (imageSeries G D a) =
      geom (-1) * (independenceSeries G D (X : ℚ⟦X⟧)-ratSeries (homologySeries G D a)) := by
  have H := congrArg ratSeries (exterior_dimension_defect G D a).1
  simp only [map_mul,map_add,map_one,map_sub,ratSeries_independence] at H
  have HX : ratSeries (X : ℤ⟦X⟧) = (X : ℚ⟦X⟧) := PowerSeries.map_X _
  rw [HX] at H
  rw [← H,← mul_assoc,mul_comm (geom (-1)) (1+X),one_add_X_mul_geom_neg,one_mul]

theorem ratSeries_exterior_cycle_defect (G : SimpleGraph V) (D : Finset V) (a : V → L) :
    ratSeries (cycleSeries G D a) =
      geom (-1) * (independenceSeries G D (X : ℚ⟦X⟧)+X*ratSeries (homologySeries G D a)) := by
  have H := congrArg ratSeries (exterior_dimension_defect G D a).2
  simp only [map_mul,map_add,map_one,ratSeries_independence] at H
  have HX : ratSeries (X : ℤ⟦X⟧) = (X : ℚ⟦X⟧) := PowerSeries.map_X _
  rw [HX] at H
  rw [← H,← mul_assoc,mul_comm (geom (-1)) (1+X),one_add_X_mul_geom_neg,one_mul]

/-- The numerators of (T4), including their raw homology corrections.
Here X is the original z variable and the common independence polynomial
denominator from the manuscript has been cleared. -/
theorem transition_T4_numerators {G : SimpleGraph V} {H J : Finset V} (l : List V)
    (hl : l.Nodup) (hH : ∀ u∈l,u∈H) (hJ : H \ l.toFinset=J) (a : V → L) :
    let q := geom (-1)
    let ZJ := independenceSeries G J (X : ℚ⟦X⟧)
    let ZH := independenceSeries G H (X : ℚ⟦X⟧)
    let ZB := ((branchDeletingDomains G H l).map (fun E => independenceSeries G E (X : ℚ⟦X⟧))).sum
    let hJ₀ := ratSeries (homologySeries G J a)
    let hH₀ := ratSeries (homologySeries G H a)
    let A := X^2*q*ZJ
    let B := X*q*ZJ
    let C := X^2*q*ZB
    let D := q*ZH
    let Et := X^2*q*hJ₀
    let Eq := X*q*hJ₀
    let P := X*q*(hH₀-hJ₀)
    A-Et = X^2*ratSeries (imageSeries G J a) ∧
    B+Et = X*ratSeries (cycleSeries G J a) ∧
    B-Eq = X*ratSeries (imageSeries G J a) ∧
    C-P = X*(ratSeries (imageSeries G H a)-ratSeries (imageSeries G J a)) ∧
    D+Eq+P = ratSeries (cycleSeries G H a) := by
  have HZ := independenceSeries_branch_split G H l hl hH
  rw [hJ] at HZ
  have castList (S : List (Finset V)) :
      ratSeries ((S.map (fun E => independenceSeries G E (X : ℤ⟦X⟧))).sum) =
        (S.map (fun E => independenceSeries G E (X : ℚ⟦X⟧))).sum := by
    induction S with
    | nil => simp
    | cons E S ih => simp only [List.map_cons,List.sum_cons,map_add,ratSeries_independence,ih]
  have HZ' := congrArg ratSeries HZ
  simp only [map_add,map_mul,ratSeries_independence,castList] at HZ'
  have HX : ratSeries (X : ℤ⟦X⟧) = (X : ℚ⟦X⟧) := PowerSeries.map_X _
  rw [HX] at HZ'
  dsimp only
  rw [ratSeries_exterior_image_defect,ratSeries_exterior_image_defect,ratSeries_exterior_cycle_defect,
    ratSeries_exterior_cycle_defect,HZ']
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

#print axioms transition_T4_numerators

end HTTrees.Exterior
