module

public import HTTrees.SpectralNearExponential
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace HTTrees

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem spectral_near_peak_cert (d : ℕ) (hd : 2 ≤ d) (hd' : d < 100) :
    spectralNearPeak d ≤ 72/100 := by
  interval_cases d <;> norm_num [spectralNearPeak,spectralNearL]

theorem spectral_large_high_ratio {k s i : ℕ} (hks : k+1 < s) (hs : 61 ≤ s) (hi : 1 ≤ i) (hik : i ≤ k)
    (hu : 95/100 < (k:ℚ)/s) (hbig : 1 ≤ spectralC k s*spectralHarmonicIndex k s i) :
    spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
     ≤  ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  let d := s-k
  let L := spectralNearL d
  let z := (1-(i:ℚ)/s)^2
  let w := spectralC k s*spectralHarmonicIndex k s i
  have ds : 2 ≤ d := by dsimp [d]; omega
  have L1 : 1<L := by
    have D : (2:ℚ) ≤ d := by exact_mod_cast ds
    dsimp [L,spectralNearL]
    linarith
  have z0 : 0 ≤ z := sq_nonneg _
  have E := spectralNear_c_index hs hks hu hi hik
  have E1 : w ≤ L*(1-z) := E
  obtain ⟨D,P⟩ := spectralNear_factors hks hik
  have D1 : spectralDir k s i ≤ 572/1000 :=
    D.trans (spectral_near_D_bound ds z0 (hbig.trans E1))
  have W : (1-w)^2 ≤ (L-1-L*z)^2 := by
    rw [←neg_sq (1-w),neg_sub]
    apply pow_le_pow_left₀ (sub_nonneg.mpr hbig)
    linarith only [E1]
  have P1 : spectralRect k s i*(1-w)^2 ≤ z^(d-1)*(L-1-L*z)^2 :=
    mul_le_mul P W (sq_nonneg _) (pow_nonneg z0 _)
  have PE := affine_power_peak (d-1) (by omega) L1 z0
    (show 0 ≤ L-1-L*z by linarith only [E1,hbig])
  have PE' : z^(d-1)*(L-1-L*z)^2 ≤ spectralNearPeak d := by
    have Ecast : ((d-1:ℕ):ℚ)+2=((d+1:ℕ):ℚ) := by
      exact_mod_cast (show d-1+2=d+1 by omega)
    simpa only [spectralNearPeak,L,Ecast] using PE
  have PL : spectralNearPeak d ≤ 72/100 := by
    by_cases h : d < 100
    · exact spectral_near_peak_cert d ds h
    · exact (spectral_near_peak_large d (by omega)).trans (by norm_num)
  have P2 := P1.trans (PE'.trans PL)
  have final : (572/1000:ℚ)+(17/4)*(72/100) ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
    have H2 := pow_le_pow_left₀ (show (0:ℚ) ≤ 95/100 by norm_num) hu.le 2
    have H8 := pow_le_pow_left₀ (show (0:ℚ) ≤ 95/100 by norm_num) hu.le 8
    apply le_trans _ (add_le_add H2 (mul_le_mul_of_nonneg_left H8 (show (0:ℚ) ≤ 17/4 by norm_num)))
    norm_num
  apply le_trans _ final
  convert add_le_add D1 (mul_le_mul_of_nonneg_left P2 (show (0:ℚ) ≤ 17/4 by norm_num)) using 1
  dsimp only [w]
  ring

theorem spectral_large_mode_bound {k s i : ℕ} (hs : 400 ≤ s) (hk : 0 < k) (hks : k < s)
    (hi : 1 ≤ i) (hik : i ≤ k) :
    spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
     ≤  ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  apply spectral_reduce_mode_checks hk hks (by omega) hi hik
  intro hgap hb
  by_cases h : (k:ℚ)/s ≤ 95/100
  · exact spectral_large_low_ratio hk hgap hs hi hik h hb.le
  · exact spectral_large_high_ratio hgap (by omega) hi hik (lt_of_not_ge h) hb.le

#print axioms spectral_near_peak_cert
#print axioms spectral_large_mode_bound
end HTTrees
