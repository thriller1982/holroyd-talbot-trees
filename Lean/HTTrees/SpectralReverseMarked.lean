module

public import HTTrees.ForestReverseDifferential

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

variable {ι : Type*}

noncomputable def markedSeries (S : Finset ι) (d : ι→ℕ) (H : ι→ℚ⟦X⟧) : ℚ⟦X⟧ :=
  ∑ i∈S, X^(d i)*H i

noncomputable def markedUpper (S : Finset ι) (d : ι→ℕ) (H : ι→ℚ⟦X⟧) : ℚ⟦X⟧ :=
  ∑ i∈S, derivative (X^(d i))*H i

theorem marked_reverse_local (S : Finset ι) (d : ι→ℕ) (H : ι→ℚ⟦X⟧) (c : ℚ)
    (hH : ∀ i∈S, CoeffNN (reverseDeficit c (H i))) :
    CoeffNN (C c*markedSeries S d H-(1-X)*(derivative (markedSeries S d H)-markedUpper S d H)) := by
  have E : derivative (markedSeries S d H)-markedUpper S d H =
      ∑ i∈S,X^(d i)*derivative (H i) := by
    unfold markedSeries markedUpper
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib]
    simp only [mul_comm (H _) (derivative _),add_sub_cancel_right]
  rw [E,markedSeries,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply coeffNN_sum
  intro i hi
  have L : C c*(X^(d i)*H i)-(1-X)*(X^(d i)*derivative (H i)) =
      X^(d i)*reverseDeficit c (H i) := by unfold reverseDeficit; ring
  rw [L]
  exact (coeffNN_X.pow _).mul (hH i hi)

/-- Algebraic part of G8 with the residual sign kept separate for G9.
It applies to any marked decomposition and any coefficientwise bound
on the marked derivative. -/
theorem spectral_reverse_certificate (S : Finset ι) (d : ι→ℕ) (H : ι→ℚ⟦X⟧)
    (c p e : ℚ) (he : 0 ≤ e)
    (hH : ∀ i∈S, CoeffNN (H i))
    (hR : ∀ i∈S, CoeffNN (reverseDeficit c (H i)))
    (hU : CoeffNN (C p*markedSeries S d H-(1+X)*markedUpper S d H)) :
    let F := markedSeries S d H
    ∃ R₁ R₂ : ℚ⟦X⟧, CoeffNN R₁ ∧ CoeffNN R₂ ∧
      (C (c+p)+C (c-p+e)*X)*F-(1-X^2)*derivative F=R₁+(1-X)*R₂ := by
  intro F
  let V := markedUpper S d H
  let A := C c*F-(1-X)*(derivative F-V)
  let B := C p*F-(1+X)*V
  have hA : CoeffNN A := marked_reverse_local S d H c hR
  have F0 : CoeffNN F := coeffNN_sum _ _ (fun i hi=>(coeffNN_X.pow _).mul (hH i hi))
  have BA : CoeffNN ((1+X)*A+C e*X*F) := by
    exact (((coeffNN_one).add coeffNN_X).mul hA).add
      (((coeffNN_C he).mul coeffNN_X).mul F0)
  refine ⟨(1+X)*A+C e*X*F,B,BA,hU,?_⟩
  simp only [A,B,map_add,map_sub]
  ring

#print axioms spectral_reverse_certificate
end HTTrees.ForestAnalytic
