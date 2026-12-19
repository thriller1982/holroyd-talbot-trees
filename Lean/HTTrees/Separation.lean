module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A soundness lemma for the finite separation part of the proof.
It does not claim that any of the manuscript's certificates have been replayed. -/

namespace HTTrees.Separation

open scoped BigOperators

variable {ι J A : Type*} [Fintype ι] [Fintype J] [Fintype A]

def dot {I : Type*} [Fintype I] (x y : I → ℚ) : ℚ := ∑ i, x i * y i

def penalty (v : J → ℚ) : ℚ := ∑ j, max 0 (-(v j))

theorem ordinary_lower (v x : J → ℚ) (hx₀ : ∀ j, 0 ≤ x j) (hx₁ : ∀ j, x j ≤ 1) :
    -(penalty v) ≤ dot v x := by
  unfold penalty dot
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases hv : 0 ≤ v j
  · rw [max_eq_left (neg_nonpos.mpr hv), neg_zero]
    exact mul_nonneg hv (hx₀ j)
  · have hn := le_of_lt (lt_of_not_ge hv)
    rw [max_eq_right (neg_nonneg.mpr hn), neg_neg]
    simpa using mul_le_mul_of_nonpos_left (hx₁ j) hn

/-- Linear constraints with nonnegative multipliers imply their weighted sum. -/
theorem weighted_nonpos (w : ι → ℚ) (x : ι → ℚ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, x i ≤ 0) : dot w x ≤ 0 := by
  exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hx i)

/-- The normalized atom moments contribute at least a common margin. -/
theorem normalized_lower (m value : A → ℚ) (p δ : ℚ)
    (hm : ∀ a, 0 ≤ m a) (hnorm : ∑ a, m a = 1)
    (hval : ∀ a, p + δ ≤ value a) : p + δ ≤ dot m value := by
  calc
    p + δ = (∑ a, m a) * (p + δ) := by rw [hnorm, one_mul]
    _ = ∑ a, m a * (p + δ) := Finset.sum_mul ..
    _ ≤ dot m value := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hval a) (hm a)

/-- Abstract infeasibility test. The atom index covers all mass groups,
so the single normalization is over all groups together. -/
theorem infeasible_of_weighted (v x : J → ℚ) (m value : A → ℚ) (δ : ℚ)
    (hx₀ : ∀ j, 0 ≤ x j) (hx₁ : ∀ j, x j ≤ 1)
    (hm : ∀ a, 0 ≤ m a) (hnorm : ∑ a, m a = 1)
    (hδ : 0 < δ) (hval : ∀ a, penalty v + δ ≤ value a)
    (hbad : dot v x + dot m value ≤ 0) : False := by
  have ha := ordinary_lower v x hx₀ hx₁
  have hb := normalized_lower m value (penalty v) δ hm hnorm hval
  linarith

/-- The integer checker's inequality implies the required lower bound on
the actual atom value, the compressed dot product divided by its denominator. -/
theorem normalized_atom_of_scaled (p z d S W scale : ℚ)
    (hd : 0 < d) (hscale : 0 < scale)
    (hcheck : S * W * d ≤ scale * (z - p * d)) :
    p + S * W / scale ≤ z / d := by
  apply (le_div_iff₀ hd).mpr
  have hs : (S * W * d) / scale ≤ z - p * d :=
    (div_le_iff₀ hscale).mpr (by rwa [mul_comm (z - p * d)])
  calc
    (p + S * W / scale) * d = p * d + (S * W * d) / scale := by ring
    _ ≤ z := by linarith

#print axioms infeasible_of_weighted
#print axioms normalized_atom_of_scaled

end HTTrees.Separation
