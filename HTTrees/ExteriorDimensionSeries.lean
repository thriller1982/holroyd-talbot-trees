module

public import HTTrees.ExteriorRank
public import HTTrees.ExteriorPairRestriction
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries
open scoped BigOperators PowerSeries

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

noncomputable def cycleSeries (G : SimpleGraph V) (D : Finset V) (a : V → L) : ℤ⟦X⟧ :=
  PowerSeries.mk (fun r => Module.finrank L (CycleSpace (contraction a) (degreeSpace G D r)))

noncomputable def bicycleSeries (G : SimpleGraph V) (D : Finset V) (a b : V → L) : ℤ⟦X⟧ :=
  PowerSeries.mk (fun r => Module.finrank L
    (CycleSpace (contraction b) (CycleSpace (contraction a) (degreeSpace G D r))))

theorem coeff_independenceSeries_X (G : SimpleGraph V) (D : Finset V) (r : ℕ) :
    coeff r (independenceSeries G D (X : ℤ⟦X⟧)) = (degreeFaces G D r).card := by
  classical
  unfold independenceSeries
  simp only [map_sum, coeff_X_pow, degreeFaces, Finset.card_filter, eq_comm (a := r)]
  push_cast
  rfl

theorem independenceSeries_mul_cycleSeries (G : SimpleGraph V) (D : Finset V) (a : V → L)
    (h : ExactOn (contraction a) (forestSpan G D)) :
    independenceSeries G D (X : ℤ⟦X⟧) = (1 + X) * cycleSeries G D a := by
  ext r
  rw [coeff_independenceSeries_X, add_mul, one_mul, map_add]
  cases r with
  | zero =>
    rw [coeff_zero_X_mul, add_zero, cycleSeries, coeff_mk, degreeZero_cycleSpace, finrank_degreeSpace]
  | succ r =>
    rw [coeff_succ_X_mul, cycleSeries, coeff_mk, coeff_mk, degree_cycle_finrank G D a h r]
    push_cast
    rfl

theorem cycleSeries_mul_bicycleSeries (G : SimpleGraph V) (D : Finset V) (a b : V → L)
    (h : ExactOn (contraction b) (CycleSpace (contraction a) (forestSpan G D))) :
    cycleSeries G D a = (1 + X) * bicycleSeries G D a b := by
  ext r
  rw [add_mul, one_mul, map_add]
  cases r with
  | zero =>
    rw [coeff_zero_X_mul, add_zero, cycleSeries, bicycleSeries, coeff_mk, coeff_mk,
      degreeZero_cycleSpace G D a, degreeZero_cycleSpace G D b]
  | succ r =>
    rw [coeff_succ_X_mul, cycleSeries, bicycleSeries, coeff_mk, coeff_mk, coeff_mk,
      degree_bicycle_finrank G D a b h r]
    push_cast
    rfl

/-- Two successive exact contractions divide the independence polynomial
by two factors of 1+X, stated without relying on a choice of quotient. -/
theorem independenceSeries_mul_bicycleSeries (G : SimpleGraph V) (D : Finset V) (a b : V → L)
    (ha : ExactOn (contraction a) (forestSpan G D))
    (hb : ExactOn (contraction b) (CycleSpace (contraction a) (forestSpan G D))) :
    independenceSeries G D (X : ℤ⟦X⟧) = (1 + X)^2 * bicycleSeries G D a b := by
  rw [independenceSeries_mul_cycleSeries G D a ha, cycleSeries_mul_bicycleSeries G D a b hb,
    pow_two, mul_assoc]

#print axioms independenceSeries_mul_bicycleSeries

end HTTrees.Exterior

namespace HTTrees.Exterior

open ExactCover PowerSeries
open scoped PowerSeries

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

/-- The dimension identity in (E5), including the degraded cases where
a designated leaf survives as an isolated vertex after deletion. -/
theorem independenceSeries_mul_bicycleSeries_of_available_pairs
    {G : SimpleGraph V} {D : Finset V}
    {p₁ q₁ x₁ y₁ p₂ q₂ x₂ y₂ : V}
    (h₁ : SupportEdge G D p₁ q₁ x₁ y₁ ∨ IsolatedOn G D x₁ ∨ IsolatedOn G D y₁)
    (h₂ : SupportEdge G D p₂ q₂ x₂ y₂ ∨ IsolatedOn G D x₂ ∨ IsolatedOn G D y₂)
    (hxp : x₁ ≠ p₂) (hxq : x₁ ≠ q₂) (hyp : y₁ ≠ p₂) (hyq : y₁ ≠ q₂)
    (hxp' : x₂ ≠ p₁) (hxq' : x₂ ≠ q₁) (hyp' : y₂ ≠ p₁) (hyq' : y₂ ≠ q₁)
    (a b : V → L) (hax : a x₁ ≠ 0) (hay : a y₁ ≠ 0)
    (hxx : minor a b x₁ x₂ ≠ 0) (hyx : minor a b y₁ x₂ ≠ 0)
    (hxy : minor a b x₁ y₂ ≠ 0) (hyy : minor a b y₁ y₂ ≠ 0) :
    independenceSeries G D (X : ℤ⟦X⟧) = (1 + X)^2 * bicycleSeries G D a b :=
  independenceSeries_mul_bicycleSeries G D a b (exact_first_of_available_pair h₁ a hax hay)
    (exact_second_of_available_pairs h₁ h₂ hxp hxq hyp hyq hxp' hxq' hyp' hyq'
      a b hax hay hxx hyx hxy hyy)

#print axioms independenceSeries_mul_bicycleSeries_of_available_pairs

end HTTrees.Exterior
