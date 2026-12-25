module

public import HTTrees.ForestMomentDual

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem phi_smooth_nonneg {k M : ℕ} (hKM : k ≤ M)
    (hs : (k : ℚ) ≤ rho*(M : ℚ)) {H : ℚ⟦X⟧} (hH : SmoothNN H) :
    0 ≤ phi k M H := by
  let B := H*smoothing
  have hb : CoeffNN B := hH
  have hr : 0 < rho := by norm_num [rho]
  have hr1 : rho ≤ 1 := by norm_num [rho]
  have hB : H = (1-C (1/rho)*X)*B := by
    calc
      _ = ((1-C (1/rho)*X)*smoothing)*H := by rw [smoothing,one_sub_CX_mul_geom,one_mul]
      _ = _ := by dsimp [B]; ring
  rw [hB,sub_mul,one_mul,mul_assoc,phi_sub,phi_C_mul]
  apply sub_nonneg.mpr
  cases k with
  | zero => simpa [phi] using hb 0
  | succ k =>
    obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
    rw [phi_X_mul k M B,phi,phi,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    apply le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (hb _) (by exact_mod_cast Nat.zero_le _)))
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have eM : M-i+1=M+1-i := by omega
    have ek : k-i+1=k+1-i := by omega
    have hN := Nat.add_one_mul_choose_eq (M-i) (k-i)
    rw [eM,ek] at hN
    have hbin : ((M+1-i : ℕ) : ℚ)*((M-i).choose (k-i) : ℚ) =
      ((M+1-i).choose (k+1-i) : ℚ)*((k+1-i : ℕ) : ℚ) := by exact_mod_cast hN
    have hpos : (0 : ℚ) < ((M+1-i : ℕ) : ℚ) := by exact_mod_cast (show 0 < M+1-i by omega)
    have hSlope : ((k+1-i : ℕ) : ℚ) ≤ rho*((M+1-i : ℕ) : ℚ) := by
      rw [Nat.cast_sub (show i ≤ k+1 by omega),Nat.cast_sub (show i ≤ M+1 by omega)]
      have hm := mul_nonneg (sub_nonneg.mpr hr1) (show (0 : ℚ) ≤ i by positivity)
      simp only [Nat.succ_eq_add_one] at hs
      nlinarith
    have hchoose : (0 : ℚ) ≤ ((M+1-i).choose (k+1-i) : ℚ) := by positivity
    have hh : ((M-i).choose (k-i) : ℚ) ≤ rho*((M+1-i).choose (k+1-i) : ℚ) := by
      apply le_of_not_gt
      intro hbad
      have hbad' := mul_lt_mul_of_pos_left hbad hpos
      nlinarith only [hbad',hbin,mul_nonneg (sub_nonneg.mpr hSlope) hchoose]
    have Hc : (1/rho)*((M-i).choose (k-i) : ℚ) ≤ ((M+1-i).choose (k+1-i) : ℚ) := by
      rw [one_div,mul_comm rho⁻¹,← div_eq_mul_inv]
      exact (div_le_iff₀ hr).mpr (by simpa only [mul_comm] using hh)
    simp only [Nat.succ_eq_add_one]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left Hc (hb i)

theorem phi_smoothed_shift_nonneg {k M : ℕ} (hKM : k+1 ≤ M)
    (hSlope : ((k-1 : ℕ) : ℚ) ≤ rho*((M-2 : ℕ) : ℚ))
    {H : ℚ⟦X⟧} (hH : SmoothNN H) :
    0 ≤ phi k M ((X*(1-X))*H) := by
  rw [mul_assoc]
  cases k with
  | zero => simp [phi]
  | succ k =>
    obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
    obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
    rw [phi_X_mul k (M+1),phi_pascal (show k ≤ M by omega)]
    exact phi_smooth_nonneg (show k ≤ M by omega) (by simpa using hSlope) hH

#print axioms phi_smooth_nonneg
#print axioms phi_smoothed_shift_nonneg

end HTTrees.ForestAnalytic
