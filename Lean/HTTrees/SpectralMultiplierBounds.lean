module

public import HTTrees.SpectralMonotoneBranch
public import HTTrees.SpectralOneGap

@[expose] public section

namespace HTTrees

theorem spectralC_eq_split {k s : ℕ} (hk : 0 < k) (hks : k < s) :
    let u : ℚ := (k:ℚ)/s
    spectralC k s=1-u^3+u^2/(2*(s:ℚ))+u^3/(2*((s:ℚ)-1)) := by
  intro u
  have K : (0:ℚ)<k := by exact_mod_cast hk
  have S : (1:ℚ)<s := by exact_mod_cast (show 1<s by omega)
  have S0 : (0:ℚ)<s := by linarith
  have S1 : (s:ℚ)-1≠0 := by linarith
  dsimp [spectralC,u]
  field_simp [K.ne',S0.ne',S1]
  ring

theorem spectralC_nonnegative {k s : ℕ} (hk : 0 < k) (hks : k < s) :
    0≤spectralC k s := by
  rw [spectralC_eq_split hk hks]
  have K : (0:ℚ)<k := by exact_mod_cast hk
  have KS : (k:ℚ)<s := by exact_mod_cast hks
  have S : (1:ℚ)<s := by exact_mod_cast (show 1<s by omega)
  have sp : (0:ℚ)<s := by linarith
  have U₁ : (k:ℚ)/s≤1 := (div_le_iff₀ sp).mpr (by simpa using KS.le)
  have U₃ : ((k:ℚ)/s)^3 ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) U₁ 3
  exact add_nonneg (add_nonneg (sub_nonneg.mpr U₃) (by positivity))
    (div_nonneg (by positivity) (mul_nonneg (by norm_num) (by linarith)))

theorem spectralC_le_large {k s : ℕ} (hk : 0 < k) (hks : k < s) (hs : 400≤s) :
    let u : ℚ := (k:ℚ)/s
    spectralC k s ≤ 1-u^3+u^2*(1+u)/798 := by
  intro u
  have S : (400:ℚ)≤s := by exact_mod_cast hs
  have u0 : 0≤u := by dsimp [u]; positivity
  have e₂ := div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num : (0:ℚ)<798)
    (show (798:ℚ)≤2*(s:ℚ) by linarith)
  have e₃ := div_le_div_of_nonneg_left (pow_nonneg u0 3) (by norm_num : (0:ℚ)<798)
    (show (798:ℚ)≤2*((s:ℚ)-1) by linarith)
  rw [spectralC_eq_split hk hks]
  change 1-u^3+u^2/(2*(s:ℚ))+u^3/(2*((s:ℚ)-1))≤_
  linarith only [e₂,e₃,show u^2*(1+u)/798=u^2/798+u^3/798 by ring]

/-- The arithmetic checks can skip the small-multiplier region and the
entire one-gap slice, including the endpoints of both comparisons. -/
theorem spectral_reduce_mode_checks {k s i : ℕ} (hk : 0 < k) (hks : k < s) (hs : 61≤s)
    (hi : 1≤i) (hik : i≤k)
    (remaining : k+1<s → 1<spectralC k s*spectralHarmonicIndex k s i →
      spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
      ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8) :
    spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
      ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  by_cases h : spectralC k s*spectralHarmonicIndex k s i≤1
  · exact spectral_small_multiplier hks hi hik (spectralC_nonnegative hk hks) h
  by_cases e : k+1=s
  · obtain rfl : k=s-1 := by omega
    exact spectral_one_gap hs hi hik (le_of_lt (lt_of_not_ge h))
  exact remaining (by omega) (lt_of_not_ge h)

#print axioms spectral_reduce_mode_checks
#print axioms spectralC_le_large
end HTTrees
