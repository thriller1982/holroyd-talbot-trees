module

public import HTTrees.SpectralFirstBranch

@[expose] public section

namespace HTTrees

theorem spectral_factors_step {k s i : ℕ} (hks : k<s) (hi : i<k) :
    spectralDir k s (i+1)≤spectralDir k s i ∧
    spectralRect k s (i+1)≤spectralRect k s i := by
  have his : i<s := by omega
  have hia : i<s-1 := by omega
  let a : ℚ := ((k-i:ℕ):ℚ)/((s-i:ℕ):ℚ)
  let b : ℚ := ((k+1-i:ℕ):ℚ)/((s-1-i:ℕ):ℚ)
  have pa : (0:ℚ)<((s-i:ℕ):ℚ) := by exact_mod_cast (show 0<s-i by omega)
  have pb : (0:ℚ)<((s-1-i:ℕ):ℚ) := by exact_mod_cast (show 0<s-1-i by omega)
  have ha : a≤1 := (div_le_iff₀ pa).mpr (by simpa using (show k-i≤s-i by omega))
  have a0 : 0≤a := by dsimp [a]; positivity
  have hab : a*b≤1 := by
    change ((k-i:ℕ):ℚ)/((s-i:ℕ):ℚ)*(((k+1-i:ℕ):ℚ)/((s-1-i:ℕ):ℚ))≤1
    rw [div_mul_div_comm]
    apply (div_le_iff₀ (mul_pos pa pb)).mpr
    rw [one_mul,mul_comm ((s-i:ℕ):ℚ)]
    apply mul_le_mul
    · exact_mod_cast (show k-i ≤ s-1-i by omega)
    · exact_mod_cast (show k+1-i ≤ s-i by omega)
    · positivity
    · positivity
  -- In the product comparison the two denominator factors above are swapped.
  unfold spectralDir spectralRect
  rw [fallingRatio_succ his,fallingRatio_succ hia]
  change ((a*fallingRatio k s i)^2≤_) ∧
    (a*fallingRatio k s i*(b*fallingRatio (k+1) (s-1) i)≤_)
  constructor
  · apply pow_le_pow_left₀ (mul_nonneg a0 (fallingRatio_nonnegative ..)) _ 2
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha (fallingRatio_nonnegative k s i)
  · let Q := fallingRatio k s i*fallingRatio (k+1) (s-1) i
    have H : a*fallingRatio k s i*(b*fallingRatio (k+1) (s-1) i)=(a*b)*Q := by
      dsimp only [Q]
      ring
    rw [H]
    have Q0 : 0≤Q := mul_nonneg (fallingRatio_nonnegative ..) (fallingRatio_nonnegative ..)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hab Q0

theorem spectral_factors_le_first {k s i : ℕ} (hks : k<s) (h1 : 1≤i) (hik : i≤k) :
    spectralDir k s i≤spectralDir k s 1 ∧ spectralRect k s i≤spectralRect k s 1 := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i=0
    · subst i; exact ⟨le_rfl,le_rfl⟩
    · have E := spectral_factors_step hks (show i<k by omega)
      have F := ih (by omega) (by omega)
      exact ⟨E.1.trans F.1,E.2.trans F.2⟩

/-- All harmonic indices in the nonnegative multiplier branch follow
from the degree-one calculation. -/
theorem spectral_small_multiplier {k s i : ℕ}
    (hks : k<s) (hi : 1≤i) (hik : i≤k)
    (hc : 0≤spectralC k s) (hsmall : spectralC k s*spectralHarmonicIndex k s i≤1) :
    spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
      ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  have p : (0:ℚ)<(s:ℚ)+k := by
    have H : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
    positivity
  have hI : (1:ℚ)≤i := by exact_mod_cast hi
  have hK : (i:ℚ)≤k := by exact_mod_cast hik
  have H : 1≤spectralHarmonicIndex k s i := by
    unfold spectralHarmonicIndex
    apply (le_div_iff₀ p).mpr
    nlinarith only [mul_nonneg (show 0≤(i:ℚ)-1 by linarith)
      (show 0≤(s:ℚ)+k-i by linarith [show (0:ℚ)≤s by positivity])]
  have F := spectral_factors_le_first hks hi hik
  have hC : spectralC k s≤spectralC k s*spectralHarmonicIndex k s i := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H hc
  have hq : (1-spectralC k s*spectralHarmonicIndex k s i)^2≤(1-spectralC k s)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hsmall) (sub_le_sub_left hC 1) 2
  have R : 0≤spectralRect k s 1 :=
    mul_nonneg (fallingRatio_nonnegative ..) (fallingRatio_nonnegative ..)
  apply le_trans _ (spectral_first_mode (show 1≤k by omega) hks)
  exact add_le_add F.1 (mul_le_mul (mul_le_mul_of_nonneg_left F.2 (by norm_num)) hq
    (sq_nonneg _) (mul_nonneg (by norm_num) R))

#print axioms spectral_small_multiplier

end HTTrees
