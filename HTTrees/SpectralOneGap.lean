module

public import HTTrees.SpectralMonotoneBranch

@[expose] public section

namespace HTTrees

/-- Boundary modes k=s−1 require no finite numerical certificate. -/
theorem spectral_one_gap {s i : ℕ} (hs : 61≤s) (hi : 1≤i) (hik : i≤s-1)
    (hbig : 1≤spectralC (s-1) s * spectralHarmonicIndex (s-1) s i) :
    spectralDir (s-1) s i+(17/4)*spectralRect (s-1) s i*
      (1-spectralC (s-1) s*spectralHarmonicIndex (s-1) s i)^2
    ≤ (((s-1:ℕ):ℚ)/s)^2+(17/4)*(((s-1:ℕ):ℚ)/s)^8 := by
  let z : ℚ := (i:ℚ)/s
  let t : ℚ := spectralC (s-1) s*spectralHarmonicIndex (s-1) s i
  have sp : 0<(s:ℚ) := by exact_mod_cast (show 0<s by omega)
  have ss : (61:ℚ)≤s := by exact_mod_cast hs
  have ii : (1:ℚ)≤i := by exact_mod_cast hi
  have kcast : ((s-1:ℕ):ℚ)=(s:ℚ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have is' : (i:ℚ)≤(s:ℚ)-1 := by rw [← kcast]; exact_mod_cast hik
  have C : spectralC (s-1) s=4/s-5/(s:ℚ)^2+2/(s:ℚ)^3 := by
    unfold spectralC
    rw [kcast]
    have h : (s:ℚ)-1≠0 := by linarith
    field_simp [sp.ne',h]
    ring
  have C0 : 0≤spectralC (s-1) s := by
    rw [C]
    have E : 4/(s:ℚ)-5/(s:ℚ)^2+2/(s:ℚ)^3=(4*(s:ℚ)^2-5*s+2)/(s:ℚ)^3 := by
      field_simp <;> ring
    rw [E]
    exact div_nonneg (by nlinarith only [mul_nonneg sp.le (show 0≤4*(s:ℚ)-5 by linarith)])
      (by positivity)
  have CU : spectralC (s-1) s≤4/s := by
    rw [C]
    have D : 5/(s:ℚ)^2-2/(s:ℚ)^3=(5*(s:ℚ)-2)/(s:ℚ)^3 := by field_simp <;> ring
    have H : 0≤(5*(s:ℚ)-2)/(s:ℚ)^3 := div_nonneg (by linarith) (by positivity)
    linarith only [D,H]
  have Spos : 0<(s:ℚ)+((s-1:ℕ):ℚ) := by positivity
  have I : 0≤spectralHarmonicIndex (s-1) s i := by
    unfold spectralHarmonicIndex
    exact div_nonneg (mul_nonneg (by positivity) (by rw [kcast]; linarith)) Spos.le
  have i2 : spectralHarmonicIndex (s-1) s i≤((s:ℚ)^2-1)/(2*(s:ℚ)-1) := by
    unfold spectralHarmonicIndex
    rw [kcast,show (s:ℚ)+((s:ℚ)-1)=2*(s:ℚ)-1 by ring]
    apply (div_le_div_iff_of_pos_right (show 0<2*(s:ℚ)-1 by linarith)).mpr
    nlinarith only [mul_nonneg (show 0≤(s:ℚ)-1-i by linarith)
      (show 0≤(s:ℚ)+1-i by linarith)]
  have i3 : spectralHarmonicIndex (s-1) s i≤i := by
    unfold spectralHarmonicIndex
    apply (div_le_iff₀ Spos).mpr
    nlinarith only [mul_nonneg (show 0≤(i:ℚ) by positivity) (show 0≤(i:ℚ)-1 by linarith)]
  have t2 : t≤2 := by
    apply (mul_le_mul_of_nonneg_left i2 C0).trans
    rw [C]
    have hn : (2*(s:ℚ)-1)≠0 := by linarith
    have ep : 0<(s:ℚ)^3*(2*(s:ℚ)-1) := mul_pos (pow_pos sp _) (by linarith)
    have E : (4/(s:ℚ)-5/(s:ℚ)^2+2/(s:ℚ)^3)*(((s:ℚ)^2-1)/(2*(s:ℚ)-1)) =
        ((4*(s:ℚ)^2-5*s+2)*((s:ℚ)^2-1))/((s:ℚ)^3*(2*(s:ℚ)-1)) := by
      field_simp [sp.ne',hn] <;> ring
    rw [E]
    apply (div_le_iff₀ ep).mpr
    nlinarith only [mul_nonneg (sq_nonneg (s:ℚ)) (show 0≤3*(s:ℚ)-3 by linarith),
      mul_nonneg (show (0:ℚ)≤s by linarith) (show 0≤5*(s:ℚ)-5 by linarith)]
  have tz : t≤4*z := by
    have E := mul_le_mul CU i3 I (by positivity : 0≤(4:ℚ)/s)
    convert E using 1 <;> dsimp [z] <;> ring
  have Z0 : 0≤z := by dsimp [z]; positivity
  have Z1 : z≤1 := (div_le_iff₀ sp).mpr (by linarith)
  have Eq : spectralDir (s-1) s i=(1-z)^2 := by
    rw [spectralDir,fallingRatio_sub_transpose (by omega : 1+i≤s)]
    simp only [fallingRatio,Nat.descFactorial_one]
    rw [Nat.cast_sub (show i≤s by omega)]
    dsimp [z]; field_simp
  have Rect : spectralRect (s-1) s i=1 := by
    unfold spectralRect fallingRatio
    rw [show s-1+1=s by omega]
    have d (k : ℕ) (h : i≤k) : (k.descFactorial i:ℚ)≠0 := by
      exact_mod_cast (fun E=>Nat.not_lt_of_ge h (Nat.descFactorial_eq_zero_iff_lt.mp E))
    field_simp [d _ hik,d s (by omega)]
  have U : (60/61:ℚ)≤(((s-1:ℕ):ℚ)/s) := by
    rw [kcast]
    exact (le_div_iff₀ sp).mpr (by linarith)
  have B : (60/61:ℚ)^2+(17/4)*(60/61:ℚ)^8≤_ :=
    add_le_add (pow_le_pow_left₀ (by norm_num) U 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) U 8) (by norm_num))
  apply le_trans _ B
  rw [Eq,Rect,mul_one]
  change (1-z)^2+(17/4)*(1-t)^2≤_
  have t0 : 1≤t := hbig
  by_cases Z : (4/10:ℚ)≤z
  · have X := pow_le_pow_left₀ (sub_nonneg.mpr Z1) (show 1-z≤(6/10:ℚ) by linarith) 2
    have Y := pow_le_pow_left₀ (sub_nonneg.mpr t0) (show t-1≤(1:ℚ) by linarith) 2
    rw [show (1-t)^2=(t-1)^2 by ring]
    norm_num at X Y ⊢
    linarith only [X,Y]
  · have X := pow_le_pow_left₀ (sub_nonneg.mpr Z1) (show 1-z≤(1:ℚ) by linarith) 2
    have Y := pow_le_pow_left₀ (sub_nonneg.mpr t0) (show t-1≤(6/10:ℚ) by linarith) 2
    rw [show (1-t)^2=(t-1)^2 by ring]
    norm_num at X Y ⊢
    linarith only [X,Y]

#print axioms spectral_one_gap

end HTTrees
