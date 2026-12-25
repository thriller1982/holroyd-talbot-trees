module

public import HTTrees.ForestCone
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace HTTrees

open PowerSeries
open scoped PowerSeries

/-- Formal expansion of t/(1−t). -/
noncomputable def ratioSeries : ℤ⟦X⟧ := X * PowerSeries.mk (fun _ => 1)

private theorem add_ratioSeries :
    (1 + ratioSeries : ℤ⟦X⟧) = PowerSeries.mk (fun _ => 1) := by
  ext n
  cases n with
  | zero => simp [ratioSeries]
  | succ k => simp [ratioSeries, coeff_one]

theorem one_sub_mul_one_add_ratio :
    (1 - X) * (1 + ratioSeries) = (1 : ℤ⟦X⟧) := by
  have hmul : X * (1 + ratioSeries) = ratioSeries :=
    congrArg (fun p : ℤ⟦X⟧ => X * p) add_ratioSeries
  rw [sub_mul, one_mul, hmul, add_sub_cancel_right]

theorem one_sub_mul_ratio : (1 - X) * ratioSeries = (X : ℤ⟦X⟧) := by
  have h := one_sub_mul_one_add_ratio
  rw [mul_add, mul_one] at h
  calc
    (1 - X) * ratioSeries = 1 - (1 - X) := eq_sub_of_add_eq' h
    _ = _ := by abel

def NonnegativeSeries : AddSubmonoid ℤ⟦X⟧ where
  carrier := {p | ∀ n : ℕ, 0 ≤ coeff n p}
  zero_mem' := by simp
  add_mem' ha hb n := by
    simp only [Set.mem_ofPred_eq] at ha hb
    exact (by simpa only [map_add] using add_nonneg (ha n) (hb n))

theorem nonnegativeSeries_mul {p q : ℤ⟦X⟧}
    (hp : p ∈ NonnegativeSeries) (hq : q ∈ NonnegativeSeries) :
    p * q ∈ NonnegativeSeries := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun ab _ => mul_nonneg (hp ab.1) (hq ab.2)

private theorem ratioSeries_nonnegative : ratioSeries ∈ NonnegativeSeries := by
  intro n
  cases n with
  | zero => simp [ratioSeries]
  | succ k => simp [ratioSeries]

private theorem X_nonnegative : (X : ℤ⟦X⟧) ∈ NonnegativeSeries := by
  intro n
  rw [coeff_X]
  split <;> decide

private theorem one_nonnegative : (1 : ℤ⟦X⟧) ∈ NonnegativeSeries := by
  intro n
  rw [coeff_one]
  split <;> decide

/-- The nonnegativity assertion for the manuscript's H-series (first
half of (E3)), proved via deletion in the original forest. -/
theorem forest_H_coeff_nonnegative {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {m : ℕ}
    (hm : MinRankOn G D m) (n : ℕ) :
    0 ≤ coeff n ((1 - X) ^ m * independenceSeries G D ratioSeries) := by
  have H := forest_scaled_series_in_cone hG (1 - X) ratioSeries
    one_sub_mul_one_add_ratio NonnegativeSeries one_nonnegative
    (fun p hp => nonnegativeSeries_mul ratioSeries_nonnegative hp)
    (fun p hp => by rw [one_sub_mul_ratio]; exact nonnegativeSeries_mul X_nonnegative hp)
    m D hm
  exact H n

#print axioms forest_H_coeff_nonnegative

end HTTrees
