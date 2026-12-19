module

public import HTTrees.MiddleMomentTests
public import HTTrees.ForestMomentCoefficientRule

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- Average the three certified families with the coefficient weights
of an arbitrary nonnegative input series. -/
theorem firstMoment_average_test {k : ℕ} (hk : 1 ≤ k) {H : ℚ⟦X⟧} (hH : CoeffNN H) :
    0 ≤ phi k (2*k) (H*momentCubic (fun i => (k : ℚ)*firstMoment_f i+firstMoment_Y i)) := by
  rw [phi_mixture (show k ≤ 2*k by omega)]
  apply Finset.sum_nonneg
  intro i hi
  refine mul_nonneg (hH i) ?_
  have hi' := Finset.mem_range.mp hi
  rw [show 2*k-i=(k-i)+k by omega]
  exact firstMoment_phi_test (Nat.sub_le _ _) hk

theorem gMoment_average_test {k : ℕ} (hk : 1 ≤ k) {H : ℚ⟦X⟧} (hH : CoeffNN H) :
    0 ≤ phi (k-1) (2*k-1)
      (H*momentCubic (fun i => (k : ℚ)*gMoment_f i+gMoment_Y i)) := by
  rw [phi_mixture (show k-1 ≤ 2*k-1 by omega)]
  apply Finset.sum_nonneg
  intro i hi
  refine mul_nonneg (hH i) ?_
  have hi' := Finset.mem_range.mp hi
  rw [show 2*k-1-i=(k-1-i)+k by omega]
  exact gMoment_phi_test (by omega)

theorem fMoment_average_test {k : ℕ} (hk : 1 ≤ k) {H : ℚ⟦X⟧} (hH : CoeffNN H) :
    0 ≤ phi (k-1) (2*k-1)
      (H*momentCubic (fun i => (k : ℚ)*fMoment_f i+fMoment_Y i)) := by
  rw [phi_mixture (show k-1 ≤ 2*k-1 by omega)]
  apply Finset.sum_nonneg
  intro i hi
  refine mul_nonneg (hH i) ?_
  have hi' := Finset.mem_range.mp hi
  rw [show 2*k-1-i=(k-1-i)+k by omega]
  exact fMoment_phi_test (by omega)

/-- Translate the t(1-t) shifts used in the F-moment summation. -/
theorem phi_momentX_pow_mul {k M : ℕ} (j : ℕ) (hKM : k ≤ M) (H : ℚ⟦X⟧) :
    phi (k+j) (M+2*j) (momentX^j*H) = phi k M H := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show k+(j+1)=(k+j)+1 by omega,show M+2*(j+1)=(M+2*j+1)+1 by omega,
      pow_succ',show momentX*(momentX^j)*H = X*((1-X)*(momentX^j*H)) by
        unfold momentX; ring]
    rw [phi_X_mul,phi_pascal (show k+j ≤ M+2*j by omega),ih]

#print axioms firstMoment_average_test
#print axioms gMoment_average_test
#print axioms fMoment_average_test
#print axioms phi_momentX_pow_mul

end HTTrees.ForestAnalytic
