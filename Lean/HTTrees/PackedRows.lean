module

public import HTTrees.Separation
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace HTTrees.Separation

open scoped BigOperators

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]

def weightedColumn (w : I → ℚ) (rows : I → J → ℚ) (j : J) : ℚ :=
  ∑ i, w i * rows i j

theorem dot_weightedColumn (w : I → ℚ) (rows : I → J → ℚ) (x : J → ℚ) :
    dot w (fun i => dot (rows i) x) = dot (weightedColumn w rows) x := by
  simp only [dot, weightedColumn, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Rational form of the integer separation check. Each atom column is
scaled by its own positive denominator, before summation with the masses. -/
theorem infeasible_packed_rows (ordinary : I → J → ℚ) (rawAtom : I → A → ℚ)
    (denom : A → ℚ) (w : I → ℚ) (x : J → ℚ) (m : A → ℚ) (margin : ℚ)
    (hw : ∀ i, 0 ≤ w i) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    (hm : ∀ a, 0 ≤ m a) (hnorm : ∑ a, m a = 1)
    (hd : ∀ a, 0 < denom a) (hmargin : 0 < margin)
    (hcheck : ∀ a,
      (penalty (weightedColumn w ordinary) + margin) * denom a ≤
        weightedColumn w rawAtom a)
    (hrows : ∀ i, dot (ordinary i) x + dot m (fun a => rawAtom i a / denom a) ≤ 0) : False := by
  let v := weightedColumn w ordinary
  let packed (i : I) (a : A) := rawAtom i a / denom a
  let values (a : A) := weightedColumn w rawAtom a / denom a
  have hp (a : A) : weightedColumn w packed a = values a := by
    simp only [values, packed, weightedColumn, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  have hsum : dot w (fun i => dot (ordinary i) x + dot m (packed i)) =
      dot v x + dot m values := by
    unfold dot at ⊢
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, v, weightedColumn, Finset.sum_mul]
    congr 1
    · simp only [mul_assoc]
      exact Finset.sum_comm
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      change (∑ i, w i * (m a * packed i a)) = m a * values a
      rw [← hp a, weightedColumn, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ac_rfl
  have hb : dot v x + dot m values ≤ 0 := by
    rw [← hsum]
    exact weighted_nonpos w _ hw hrows
  exact infeasible_of_weighted v x m values margin hx0 hx1 hm hnorm hmargin
    (fun a => (le_div_iff₀ (hd a)).mpr (hcheck a)) hb

#print axioms infeasible_packed_rows

end HTTrees.Separation
