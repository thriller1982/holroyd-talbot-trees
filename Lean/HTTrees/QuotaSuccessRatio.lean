module

public import HTTrees.QuotaPrefixMass
public import HTTrees.MomentBinom

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

private theorem nextSuccess_choose_bound (n k : ℕ) {j : ℕ} (hj : j ≤ k) (hkn : k ≤ n) :
    (n : ℚ)*chooseMoment n k (j+1) ≤ (k : ℚ)*chooseMoment n k j := by
  by_cases hk : j=k
  · subst j
    rw [chooseMoment,ite_eq_right (by omega),mul_zero]
    apply mul_nonneg (by positivity)
    rw [chooseMoment,ite_eq_left le_rfl]
    positivity
  have hjk : j < k := lt_of_le_of_ne hj hk
  have hjn : j < n := hjk.trans_le hkn
  let A := chooseMoment n k (j+1)
  let B := chooseMoment n k j
  have hA : 0 ≤ A := by dsimp [A,chooseMoment]; split <;> positivity
  have hB : 0 ≤ B := by dsimp [B,chooseMoment]; split <;> positivity
  have H := chooseMoment_succ_mul (n:=n) (K:=k) hjn
  rw [Nat.cast_sub hjn.le,Nat.cast_sub hj] at H
  change A*((n : ℚ)-j)=B*((k : ℚ)-j) at H
  have hkl : (k : ℚ) ≤ n := by exact_mod_cast hkn
  have hnj : (0 : ℚ) < n-(j : ℚ) := sub_pos.mpr (by exact_mod_cast hjn)
  have ha : A ≤ B := by
    apply (mul_le_mul_iff_left₀ hnj).mp
    rw [H]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hkl _) hB
  change (n : ℚ)*A ≤ (k : ℚ)*B
  have He := mul_le_mul_of_nonneg_right ha (show 0 ≤ (j : ℚ) by positivity)
  linarith

/-- The probability of next success is at most that of the uniform
word with the same quotas and no terminal successes preassigned. -/
theorem quota_nextSuccess_uniform_bound {H : ℚ⟦X⟧} (hH : CoeffNN H) {k b : ℕ}
    (hk : 0 < k) :
    ((k+b : ℕ) : ℚ)*quotaWeight H (k-1) b ≤ (k : ℚ)*quotaWeight H k b := by
  let n := k+b
  have he : quotaWeight H (k-1) b = phi k n (H*X) := by
    rw [mul_comm H X,quotaWeight]
    simpa [show k-1+1=k by omega,show k-1+b+1=n by dsimp [n]; omega] using
      (phi_X_mul (k-1) (k-1+b) H).symm
  have H' (j : ℕ) (hj : j ≤ k) : phi (k-j) (n-j) X = chooseMoment n k (j+1) := by
    rw [← pow_one (X : ℚ⟦X⟧),phi_monomial (Nat.sub_le_sub_right (Nat.le_add_right k b) j),
      chooseMoment]
    split <;> split <;> rename_i h₁ h₂
    · congr 2 <;> omega
    · exact False.elim (h₂ (by omega))
    · exact False.elim (h₁ (by omega))
    · rfl
  change (n : ℚ)*quotaWeight H (k-1) b ≤ (k : ℚ)*phi k n H
  rw [he,phi_mixture (Nat.le_add_right k b),phi,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have Hk : j ≤ k := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [H' j Hk,show ((n-j).choose (k-j) : ℚ)=chooseMoment n k j by
    rw [chooseMoment,ite_eq_left Hk],← mul_left_comm (coeff j H),(mul_left_comm (k : ℚ))]
  exact mul_le_mul_of_nonneg_left (nextSuccess_choose_bound n k Hk (Nat.le_add_right _ _)) (hH j)

theorem quota_nextSuccess_uniform_ratio {H : ℚ⟦X⟧} (hH : CoeffNN H) {k b : ℕ}
    (hk : 0 < k) (hW : 0 < quotaWeight H k b) :
    quotaWeight H (k-1) b / quotaWeight H k b ≤ (k : ℚ)/((k+b : ℕ) : ℚ) := by
  have HH := quota_nextSuccess_uniform_bound hH (b:=b) hk
  apply (div_le_div_iff₀ hW (by positivity)).2
  simpa only [mul_comm (quotaWeight H (k-1) b)] using HH

#print axioms quota_nextSuccess_uniform_ratio

end HTTrees.ForestAnalytic
