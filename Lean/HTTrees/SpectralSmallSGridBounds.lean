module

public import HTTrees.SpectralLargeGridBounds

@[expose] public section

namespace HTTrees

theorem spectralC_le_smallS {k s : ℕ} (hk : 0 < k) (hks : k < s) (hs : 61≤s) :
    let u : ℚ := (k:ℚ)/s
    spectralC k s ≤ 1-u^3+u^2*(1+u)/120 := by
  intro u
  have S : (61:ℚ)≤s := by exact_mod_cast hs
  have u0 : 0≤u := by dsimp [u]; positivity
  have e₂ := div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num : (0:ℚ)<120)
    (show (120:ℚ)≤2*(s:ℚ) by linarith)
  have e₃ := div_le_div_of_nonneg_left (pow_nonneg u0 3) (by norm_num : (0:ℚ)<120)
    (show (120:ℚ)≤2*((s:ℚ)-1) by linarith)
  rw [spectralC_eq_split hk hks]
  change 1-u^3+u^2/(2*(s:ℚ))+u^3/(2*((s:ℚ)-1))≤_
  linarith only [e₂,e₃,show u^2*(1+u)/120=u^2/120+u^3/120 by ring]

theorem spectralRect_le_smallS_power {k s i : ℕ} (hks : k+1<s) (hi : i≤k) (hs : 61≤s) :
    let u : ℚ := (k:ℚ)/s
    spectralRect k s i≤(u*((u+1/61)/(1-1/61)))^i := by
  intro u
  have Q : (k+1:ℚ)/((s-1:ℕ):ℚ) ≤ (u+1/61)/(1-1/61) := by
    have hs' : (61:ℚ)≤s := by exact_mod_cast hs
    have sh : (0:ℚ)<s := by linarith
    have sz : (1:ℚ)<s := by linarith
    have e : (k+1:ℚ)/((s-1:ℕ):ℚ)=(u+1/(s:ℚ))/(1-1/(s:ℚ)) := by
      rw [Nat.cast_sub (by omega : 1≤s),Nat.cast_one]
      dsimp [u]
      field_simp [sh.ne', (sub_ne_zero.mpr sz.ne')]
    rw [e]
    have hp : (1:ℚ)/(s:ℚ)≤1/61 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs'
    apply div_le_div₀
    · dsimp [u]; positivity
    · linarith
    · norm_num
    · linarith
  unfold spectralRect
  rw [mul_pow]
  have u0 : 0≤u := by dsimp [u]; positivity
  apply mul_le_mul (fallingRatio_le_pow (by omega) (by omega)) _
      (fallingRatio_nonnegative _ _ _) (pow_nonneg u0 _)
  apply (fallingRatio_le_pow (show k+1≤s-1 by omega) (show i≤s-1 by omega)).trans
  exact pow_le_pow_left₀ (by push_cast; positivity) (by push_cast; exact Q) i

theorem spectral_smallS_grid_peak {k s i : ℕ} (hk : 0<k) (hks : k+1<s) (hi : i≤k) (hs : 61≤s)
    (hsmallIndex : 2≤i) (p q : ℚ) (hp : 0≤p) (hpq : p≤(k:ℚ)/s) (hqu : (k:ℚ)/s≤q)
    (hbig : 1≤spectralC k s*spectralHarmonicIndex k s i) :
    let c0 : ℚ := 1-p^3+q^2*(1+q)/120
    spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
    ≤ ((k:ℚ)/s)^2*(q^(2*i-2)+(17/4)*
      (((q+1/61)/(1-1/61))^i*q^(i-2))*(max 0 (c0*(i:ℚ)-1))^2) := by
  intro c0
  let u : ℚ := (k:ℚ)/s
  have u0 : 0≤u := hp.trans hpq
  have q0 : 0≤q := u0.trans hqu
  have cpos := spectralC_nonnegative hk (by omega : k<s)
  have cUp := spectralC_le_smallS hk (by omega : k<s) hs
  have p3 := pow_le_pow_left₀ hp hpq 3
  have Q2 := pow_le_pow_left₀ u0 hqu 2
  have P2 : u^2*(1+u)≤q^2*(1+q) :=
    mul_le_mul Q2 (by linarith) (by linarith) (sq_nonneg _)
  have cC : spectralC k s≤c0 := by
    dsimp [c0] at *
    linarith [div_le_div_of_nonneg_right P2 (by norm_num : (0:ℚ)≤120)]
  have I := spectralHarmonicIndex_le_degree (k:=k) (s:=s) (i:=i) (by omega) (by omega)
  have H : spectralC k s*spectralHarmonicIndex k s i≤c0*i :=
    (mul_le_mul_of_nonneg_left I cpos).trans (mul_le_mul_of_nonneg_right cC (by positivity))
  have HS : (1-spectralC k s*spectralHarmonicIndex k s i)^2≤(max 0 (c0*(i:ℚ)-1))^2 := by
    rw [← neg_sq (1-spectralC k s*spectralHarmonicIndex k s i),neg_sub]
    apply pow_le_pow_left₀ (by linarith)
    exact (sub_le_sub_right H 1).trans (le_max_right _ _)
  let t (x : ℚ) : ℚ := (x+1/61)/(1-1/61)
  have t0 : 0≤t u := by dsimp [t]; positivity
  have tq : 0≤t q := by dsimp [t]; positivity
  have hrect : t u≤t q := by
    apply (div_le_div_iff_of_pos_right (by norm_num : (0:ℚ)<1-1/61)).mpr
    linarith
  have hd : spectralDir k s i ≤ u^2*q^(2*i-2) := by
    apply (spectralDir_le_power (show k≤s by omega) hi).trans
    change u^(2*i) ≤ _
    conv_lhs => rw [show 2*i=2+(2*i-2) by omega,pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0 hqu _) (sq_nonneg _)
  have hr : spectralRect k s i ≤ u^2*(t q^i*q^(i-2)) := by
    apply (spectralRect_le_smallS_power hks hi hs).trans
    change (u*t u)^i ≤ _
    have rr : u^i = u^2*u^(i-2) := by rw [←pow_add]; congr 1; omega
    rw [mul_pow,rr,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [mul_comm (u^(i-2))]
    exact mul_le_mul (pow_le_pow_left₀ t0 hrect _) (pow_le_pow_left₀ u0 hqu _) (by positivity) (by positivity)
  have Hrect := mul_le_mul (mul_le_mul_of_nonneg_left hr (show (0:ℚ)≤17/4 by norm_num)) HS (sq_nonneg _)
    (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (mul_nonneg (pow_nonneg tq _) (pow_nonneg q0 _))))
  convert add_le_add hd Hrect using 1
  dsimp only [u,t]
  ring

theorem spectral_smallS_grid_cell {k s i : ℕ} (hk : 0<k) (hks : k+1<s) (hi : i≤k) (hs : 61≤s)
    (hi2 : 2≤i) (p q : ℚ) (hp : 0≤p) (hpq : p≤(k:ℚ)/s) (hqu : (k:ℚ)/s≤q)
    (hbig : 1≤spectralC k s*spectralHarmonicIndex k s i)
    (hcell : let c0 : ℚ := 1-p^3+q^2*(1+q)/120
      q^(2*i-2)+(17/4)*(((q+1/61)/(1-1/61))^i*q^(i-2))*
        (max 0 (c0*(i:ℚ)-1))^2≤1+(17/4)*p^6) :
    spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
    ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  let u : ℚ := (k:ℚ)/s
  have E := spectral_smallS_grid_peak hk hks hi hs hi2 p q hp hpq hqu hbig
  apply E.trans
  calc
    _ ≤ u^2*(1+(17/4)*p^6) := mul_le_mul_of_nonneg_left hcell (sq_nonneg _)
    _ ≤ u^2*(1+(17/4)*u^6) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hpq 6) (show (0:ℚ)≤17/4 by norm_num))
    _ = _ := by dsimp [u]; ring


#print axioms spectral_smallS_grid_peak
end HTTrees
