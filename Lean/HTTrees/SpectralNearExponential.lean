module

public import HTTrees.SpectralNearRatio
public import HTTrees.SpectralNearPeak

@[expose] public section

namespace HTTrees

open scoped BigOperators

theorem exp_neg_le_inv_trunc (x : ℝ) (hx : 0≤x) (h : ℝ) (hh : 0<h)
    (H : h≤∑ j∈Finset.range 9,x^j/(j.factorial:ℝ)) :
    Real.exp (-x)≤1/h := by
  rw [Real.exp_neg,one_div]
  exact inv_anti₀ hh (H.trans (Real.sum_le_exp_of_nonneg hx 9))

theorem spectral_near_D_bound {d : ℕ} (hd : 2≤d) {z : ℚ} (hz : 0≤z)
    (hc : 1≤spectralNearL d*(1-z)) : z^d≤572/1000 := by
  let L : ℝ := (spectralNearL d:ℝ)
  let Z : ℝ := z
  have D : (2:ℝ)≤d := by exact_mod_cast hd
  have LE : L=(1526/1000:ℝ)*d+519/1000 := by simp [L,spectralNearL]
  have LP : 0<L := by rw [LE]; linarith
  have hL : 1≤L*(1-Z) := by
    have H := (Rat.cast_le (K:=ℝ)).mpr hc
    push_cast at H
    exact H
  have Z0 : 0≤Z := (Rat.cast_nonneg).mpr hz
  have Zb : Z≤1-1/L := by
    have := (div_le_iff₀ LP).mpr (show (1:ℝ)≤(1-Z)*L by simpa [mul_comm] using hL)
    linarith
  have Q : 1-1/L≤Real.exp (-(1/L)) := Real.one_sub_le_exp_neg _
  have E := pow_le_pow_left₀ Z0 (Zb.trans Q) d
  rw [← Real.exp_natCast_mul] at E
  have a : (56/100:ℝ)≤(d:ℝ)/L := by
    apply (le_div_iff₀ LP).mpr
    rw [LE]
    linarith
  have R : Real.exp (-(56/100))≤(572/1000:ℝ) := by
    have H := exp_neg_le_inv_trunc (56/100) (by norm_num) (1000/572)
      (by norm_num) (by norm_num [Finset.sum_range_succ])
    convert H using 1; norm_num
  have E' : Z^d≤(572/1000:ℝ) := by
    apply E.trans
    exact (Real.exp_le_exp.mpr (by rw [mul_neg, mul_one_div]; linarith only [a])).trans R
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact E'

def spectralNearPeak (d : ℕ) : ℚ :=
  let L := spectralNearL d
  (((L-1)*((d-1:ℕ):ℚ))/(L*((d+1:ℕ):ℚ)))^(d-1) *
        (2*(L-1)/((d+1:ℕ):ℚ))^2

theorem spectral_near_peak_large (d : ℕ) (hd : 100≤d) : spectralNearPeak d≤70/100 := by
  let D : ℝ := d
  let L : ℝ := (1526/1000)*D+519/1000
  let A : ℝ := 1-1/L
  let B : ℝ := 1-2/(D+1)
  have D0 : (100:ℝ)≤D := by dsimp [D]; exact_mod_cast hd
  have LP : 0<L := by dsimp [L]; linarith
  have DP : 0<D+1 := by linarith
  have A0 : 0≤A := by
    dsimp [A]
    have := (div_le_iff₀ LP).mpr (show (1:ℝ)≤1*L by dsimp [L]; linarith)
    linarith
  have B0 : 0≤B := by
    dsimp [B]
    have := (div_le_iff₀ DP).mpr (show (2:ℝ)≤1*(D+1) by linarith)
    linarith
  have C : 0≤2*(L-1)/(D+1) := div_nonneg (by dsimp [L]; linarith) DP.le
  have C1 : 2*(L-1)/(D+1)≤2*(1526/1000) := by
    apply (div_le_iff₀ DP).mpr
    dsimp [L]
    linarith
  have E : (((L-1)*(D-1))/(L*(D+1)))^(d-1)*(2*(L-1)/(D+1))^2
      = A^(d-1)*B^(d-1)*(2*(L-1)/(D+1))^2 := by
    dsimp [A,B]
    rw [←mul_pow]
    congr 2
    field_simp
    ring
  have HA := pow_le_pow_left₀ A0 (Real.one_sub_le_exp_neg (1/L)) (d-1)
  have HB := pow_le_pow_left₀ B0 (Real.one_sub_le_exp_neg (2/(D+1))) (d-1)
  rw [←Real.exp_natCast_mul] at HA HB
  have H := mul_le_mul HA HB (by positivity) (Real.exp_nonneg _)
  rw [← Real.exp_add, Nat.cast_sub (by omega : 1≤d),Nat.cast_one] at H
  have ha : (99/(1526/10+519/1000):ℝ)≤(D-1)/L := by
    apply (le_div_iff₀ LP).mpr
    dsimp [L]
    linarith
  have hb : (198/101:ℝ)≤2*(D-1)/(D+1) := by
    apply (le_div_iff₀ DP).mpr
    linarith
  let x : ℝ := 99/(1526/10+519/1000)+198/101
  have HH : A^(d-1)*B^(d-1) ≤ Real.exp (-x) := by
    apply H.trans (Real.exp_le_exp.mpr ?_)
    change (D-1)*(-(1/L))+(D-1)*(-(2/(D+1)))≤-x
    rw [show (D-1)*(-(1/L))+(D-1)*(-(2/(D+1)))=
      -((D-1)/L)-2*(D-1)/(D+1) by ring]
    dsimp [x]
    linarith only [ha,hb]
  have Ebound : Real.exp (-x)*(2*(1526/1000))^2≤(70/100:ℝ) := by
    have T := exp_neg_le_inv_trunc x (by dsimp [x]; norm_num)
      ((2*(1526/1000))^2/(70/100)) (by norm_num) (by dsimp [x]; norm_num [Finset.sum_range_succ])
    apply (mul_le_mul_of_nonneg_right T (sq_nonneg _)).trans
    norm_num
  have last : A^(d-1)*B^(d-1)*(2*(L-1)/(D+1))^2≤(70/100:ℝ) :=
    (mul_le_mul HH (pow_le_pow_left₀ C C1 2) (sq_nonneg _) (Real.exp_nonneg _)).trans Ebound
  apply (Rat.cast_le (K:=ℝ)).mp
  unfold spectralNearPeak spectralNearL
  push_cast
  rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  change (((L-1)*(D-1))/(L*(D+1)))^(d-1)*(2*(L-1)/(D+1))^2≤_
  rwa [E]

#print axioms spectral_near_D_bound
#print axioms spectral_near_peak_large
end HTTrees
