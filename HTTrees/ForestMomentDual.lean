module

public import HTTrees.ForestMomentMixture

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem coeff_forest_derivative (H : ℚ⟦X⟧) (n : ℕ) :
    coeff n (derivative H) = coeff (n+1) H * ((n : ℚ)+1) := by
  simp [coeff,derivative,MvPowerSeries.coeff_pderiv]

theorem coeff_X_mul_forest_derivative (H : ℚ⟦X⟧) (i : ℕ) :
    coeff i (X*derivative H) = coeff i H * i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_succ_X_mul,coeff_forest_derivative,Nat.cast_succ]

/-- At fixed normalized binomial weight, multiplying by t(1-t)
turns the formal derivative in t into the Euler operator in z,
after accounting for the derivative of (1+z)^M. -/
theorem phi_euler {k M : ℕ} (hKM : k ≤ M) (H : ℚ⟦X⟧) :
    phi k M ((X*(1-X))*derivative H) = (k : ℚ)*phi k M H - (M : ℚ)*phi k M (X*H) := by
  have H' : (X*(1-X))*derivative H = (X*derivative H)-X*(X*derivative H) := by ring
  rw [H',phi_sub]
  cases k with
  | zero => simp [phi]
  | succ k =>
    obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
    rw [phi_X_mul k M (X*derivative H),phi_X_mul k M H]
    have hPair (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        ((k+1 : ℕ) : ℚ) * (coeff i H * ((M+1-i).choose (k+1-i) : ℚ)) -
        (coeff i H * i * ((M+1-i).choose (k+1-i) : ℚ)) =
        ((M+1 : ℕ) : ℚ) * (coeff i H * ((M-i).choose (k-i) : ℚ)) -
        (coeff i H * i * ((M-i).choose (k-i) : ℚ)) := by
      have hi' := Finset.mem_range.mp hi
      have hiM : i ≤ M := by omega
      have HN := Nat.add_one_mul_choose_eq (M-i) (k-i)
      have HM : M-i+1=M+1-i := by omega
      have HK : k-i+1=k+1-i := by omega
      rw [HM,HK] at HN
      have HQ : ((M+1-i : ℕ) : ℚ) * ((M-i).choose (k-i) : ℚ) =
          ((M+1-i).choose (k+1-i) : ℚ) * ((k+1-i : ℕ) : ℚ) := by exact_mod_cast HN
      rw [Nat.cast_sub (show i ≤ M+1 by omega),Nat.cast_sub (show i ≤ k+1 by omega)] at HQ
      linear_combination - (coeff i H) * HQ
    have Hsum := Finset.sum_congr rfl hPair
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at Hsum
    have H₀ : (k.succ : ℚ)*phi k.succ M.succ H - phi k.succ M.succ (X*derivative H) =
        (M.succ : ℚ)*phi k M H - phi k M (X*derivative H) := by
      simp only [phi,coeff_X_mul_forest_derivative]
      conv_lhs =>
        arg 1
        arg 2
        rw [Finset.sum_range_succ]
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ]
      rw [mul_add]
      have hEnd : (k.succ : ℚ) * (coeff (k+1) H * ((M.succ-(k+1)).choose (k.succ-(k+1)) : ℚ)) =
        coeff (k+1) H * (k.succ : ℚ) * ((M.succ-(k+1)).choose (k.succ-(k+1)) : ℚ) := by ring
      rw [hEnd]
      simp only [Nat.succ_eq_add_one] at Hsum ⊢
      linarith
    linarith

#print axioms phi_euler

end HTTrees.ForestAnalytic
