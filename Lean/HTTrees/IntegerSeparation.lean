module

public import HTTrees.PackedRows
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HTTrees.Separation

open scoped BigOperators

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]

def intWeighted (w : I → ℤ) (rows : I → J → ℤ) (j : J) : ℤ :=
  ∑ i, w i * rows i j

def intPenalty (v : J → ℤ) : ℤ :=
  ∑ j, max 0 (-v j)

private theorem cast_intWeighted (w : I → ℤ) (rows : I → J → ℤ) (j : J) :
    (intWeighted w rows j : ℚ) = weightedColumn (fun i => (w i : ℚ))
      (fun i j => (rows i j : ℚ)) j := by
  simp [intWeighted,weightedColumn]

private theorem cast_intPenalty (v : J → ℤ) :
    (intPenalty v : ℚ) = penalty (fun j => (v j : ℚ)) := by
  simp [intPenalty,penalty,Int.cast_max]

/-- Checked, cross-multiplied integer separation implies rational
infeasibility. No trust in the algorithm producing the weights is required. -/
theorem infeasible_of_integer_check (O : I → J → ℤ) (R : I → A → ℤ) (D : A → ℤ)
    (w : I → ℤ) (gain divisor : ℤ) (x : J → ℚ) (m : A → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hD : ∀ a, 0 < D a) (hg : 0 < gain) (hd : 0 < divisor)
    (hx : ∀ j, 0 ≤ x j) (hx' : ∀ j, x j ≤ 1) (hm : ∀ a, 0 ≤ m a)
    (hn : ∑ a, m a = 1)
    (hcheck : ∀ a,
      (divisor * intPenalty (intWeighted w O) + gain) * D a ≤ divisor * intWeighted w R a)
    (hrow : ∀ i, dot (fun j => (O i j : ℚ)) x +
      dot m (fun a => (R i a : ℚ) / (D a : ℚ)) ≤ 0) : False := by
  refine infeasible_packed_rows (fun i j => (O i j : ℚ)) (fun i a => (R i a : ℚ))
    (fun a => (D a : ℚ)) (fun i => (w i : ℚ)) x m ((gain : ℚ) / divisor)
    (fun i => by exact_mod_cast hw i) hx hx' hm hn (fun a => by exact_mod_cast hD a)
    (div_pos (by exact_mod_cast hg) (by exact_mod_cast hd)) ?_ hrow
  intro a
  have H := hcheck a
  have H' : ((divisor : ℚ) * (intPenalty (intWeighted w O) : ℚ) + gain) * (D a : ℚ) ≤
      divisor * (intWeighted w R a : ℚ) := by exact_mod_cast H
  have hd' : 0 < (divisor : ℚ) := by exact_mod_cast hd
  apply (mul_le_mul_iff_right₀ hd').mp
  have H'' : (divisor : ℚ) * ((penalty (weightedColumn (fun i => (w i : ℚ)) (fun i j => (O i j : ℚ))) +
      (gain : ℚ) / divisor) * (D a : ℚ)) =
      ((divisor : ℚ) * (intPenalty (intWeighted w O) : ℚ) + gain) * (D a : ℚ) := by
    rw [cast_intPenalty]
    simp_rw [cast_intWeighted]
    field_simp
    <;> ring
  rw [H'',← cast_intWeighted]
  exact H'

#print axioms infeasible_of_integer_check

end HTTrees.Separation
