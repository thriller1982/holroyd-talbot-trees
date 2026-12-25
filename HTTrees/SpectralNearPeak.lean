module

public import HTTrees.SpectralHarmonicDecomposition
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace HTTrees

/-- Two grouped terms in the elementary AM-GM inequality. -/
theorem weighted_product_peak (n : ℕ) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hs : (n:ℝ)*a+2*b≤(n:ℝ)+2) :
    a^n*b^2≤1 := by
  let N := (n:ℝ)+2
  have P : 0<N := by dsimp [N]; positivity
  have hW : (n:ℝ)/N+2/N=1 := by
    rw [←add_div,show (n:ℝ)+2=N by rfl,div_self P.ne']
  have H := Real.geom_mean_le_arith_mean2_weighted (div_nonneg (by positivity) P.le)
      (div_nonneg (by norm_num) P.le) ha hb hW
  have h : a^((n:ℝ)/N)*b^((2:ℝ)/N)≤1 := by
    apply H.trans
    have Q : ((n:ℝ)/N)*a+(2/N)*b=((n:ℝ)*a+2*b)/N := by field_simp
    rw [Q]
    exact (div_le_one P).mpr hs
  have R := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)) h (n+2)
  rw [mul_pow,one_pow,← Real.rpow_mul_natCast ha,← Real.rpow_mul_natCast hb] at R
  rw [show ((n+2:ℕ):ℝ)=N by push_cast; rfl, div_mul_cancel₀ _ P.ne',
      div_mul_cancel₀ _ P.ne',Real.rpow_natCast, Real.rpow_two] at R
  exact R

theorem affine_power_peak_real (n : ℕ) (hn : 0<n) {L z : ℝ} (hL : 1<L) (hz : 0≤z)
    (hB : 0≤L-1-L*z) :
    z^n*(L-1-L*z)^2 ≤ (((L-1)*(n:ℝ))/(L*((n:ℝ)+2)))^n *
      (2*(L-1)/((n:ℝ)+2))^2 := by
  let a := ((L-1)*(n:ℝ))/(L*((n:ℝ)+2))
  let b := 2*(L-1)/((n:ℝ)+2)
  let w := L-1-L*z
  have N : (0:ℝ)<n := by exact_mod_cast hn
  have P : 0<L-1 := by linarith
  have lp : 0<L := by linarith
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have E : (n:ℝ)*(z/a)+2*(w/b)=(n:ℝ)+2 := by
    dsimp [w,a,b]
    field_simp [P.ne',N.ne',lp.ne']
    ring
  have H := weighted_product_peak n (div_nonneg hz ap.le) (div_nonneg hB bp.le) E.le
  rw [div_pow z a,div_pow w b,div_mul_div_comm] at H
  exact (div_le_one (mul_pos (pow_pos ap _) (sq_pos_of_pos bp))).mp H

theorem affine_power_peak (n : ℕ) (hn : 0<n) {L z : ℚ} (hL : 1<L) (hz : 0≤z)
    (hB : 0≤L-1-L*z) :
    z^n*(L-1-L*z)^2 ≤ (((L-1)*(n:ℚ))/(L*((n:ℚ)+2)))^n *
      (2*(L-1)/((n:ℚ)+2))^2 := by
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact affine_power_peak_real n hn (by exact_mod_cast hL) (by exact_mod_cast hz) (by exact_mod_cast hB)

#print axioms affine_power_peak
end HTTrees
