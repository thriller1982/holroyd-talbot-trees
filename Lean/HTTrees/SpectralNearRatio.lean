module

public import HTTrees.SpectralLargeLowRatio

@[expose] public section

namespace HTTrees

def spectralNearL (d : ℕ) : ℚ := (1526/1000:ℚ)*d+519/1000

theorem spectralNear_c_index {s k i : ℕ} (hs : 61≤s) (hgap : k+1<s)
    (hu : 95/100<(k:ℚ)/s) (hi : 1≤i) (hik : i≤k) :
    let z := (1-(i:ℚ)/s)^2
    spectralC k s*spectralHarmonicIndex k s i≤spectralNearL (s-k)*(1-z) := by
  intro z
  let d := s-k
  let u : ℚ := (k:ℚ)/s
  have hd : (d:ℚ)=(s:ℚ)-k := Nat.cast_sub (by omega)
  have ss : (61:ℚ)≤s := by exact_mod_cast hs
  have S : (0:ℚ)<s := by linarith
  have hu0 : 0≤u := by dsimp [u]; positivity
  have hu1 : u≤1 := (div_le_iff₀ S).mpr (by simpa using (show (k:ℚ)≤s by exact_mod_cast (show k≤s by omega)))
  have hK : 0<k := by
    by_contra H
    obtain rfl : k=0 := by omega
    norm_num at hu
  have r1 : 1-u^3≤3*(1-u) := by
    nlinarith only [mul_nonneg (sq_nonneg (1-u)) (show 0≤u+2 by linarith)]
  have uu : ((s:ℚ)-k)/s=1-u := by dsimp [u]; rw [sub_div,div_self S.ne']
  have r2 : u^2/(2*(s:ℚ))*(s:ℚ)≤1/2 := by
    have H := pow_le_pow_left₀ hu0 hu1 2
    field_simp
    linarith
  have r3 : u^3/(2*((s:ℚ)-1))*(s:ℚ)≤61/120 := by
    have H : u^3≤1 := by simpa using (pow_le_pow_left₀ hu0 hu1 3)
    rw [div_mul_eq_mul_div₀]
    apply (div_le_iff₀ (show 0<2*((s:ℚ)-1) by linarith)).mpr
    have Hb := mul_le_mul_of_nonneg_right H S.le
    linarith
  have cc : spectralC k s*(s:ℚ)≤3*(d:ℚ)+121/120 := by
    have E := mul_le_mul_of_nonneg_right r1 S.le
    rw [←uu,mul_assoc,div_mul_cancel₀ _ S.ne',← hd] at E
    rw [spectralC_eq_split hK (show k<s by omega)]
    change (1-u^3+u^2/(2*(s:ℚ))+u^3/(2*((s:ℚ)-1)))*(s:ℚ)≤_
    linarith only [E,r2,r3]
  let m : ℚ := (s:ℚ)+k
  have m400 : (61:ℚ)≤m := by dsimp [m]; linarith [show (0:ℚ)≤k by positivity]
  have mp : 0<m := by linarith
  have I : (1:ℚ)≤i := by exact_mod_cast hi
  have IK : (i:ℚ)≤k := by exact_mod_cast hik
  have K : (k:ℚ)+1≤s := by exact_mod_cast (show k+1≤s by omega)
  have zpos : 0≤1-z := by
    dsimp [z]
    have T : (i:ℚ)/s≤1 := (div_le_iff₀ S).mpr (by linarith)
    have T0 : 0≤(i:ℚ)/s := by positivity
    have L := pow_le_pow_left₀ (sub_nonneg.mpr T) (show 1-(i:ℚ)/s≤1 by linarith) 2
    linarith
  have Iz : spectralHarmonicIndex k s i ≤ (s:ℚ)*(1-z)*((m+1)/(2*m)) := by
    unfold spectralHarmonicIndex
    change (i:ℚ)*(m-i+1)/m≤(s:ℚ)*(1-z)*((m+1)/(2*m))
    dsimp [z]
    field_simp [S.ne',mp.ne']
    have E := mul_nonneg (show (0:ℚ)≤i by positivity)
      (mul_nonneg (show (0:ℚ)≤i by positivity) (show 0≤2*(s:ℚ)-m-1 by dsimp [m]; linarith))
    nlinarith only [E]
  have factor : (m+1)/(2*m)≤31/61 := by
    apply (div_le_iff₀ (show 0<2*m by positivity)).mpr
    linarith
  have K1 : spectralC k s*spectralHarmonicIndex k s i
      ≤ spectralC k s*((s:ℚ)*(1-z)*((m+1)/(2*m))) :=
    mul_le_mul_of_nonneg_left Iz (spectralC_nonnegative hK (by omega))
  apply K1.trans
  rw [show spectralC k s*((s:ℚ)*(1-z)*((m+1)/(2*m)))=
    (spectralC k s*(s:ℚ)*((m+1)/(2*m)))*(1-z) by ring]
  apply mul_le_mul_of_nonneg_right _ zpos
  calc
    _ ≤ (3*(d:ℚ)+121/120)*(31/61) :=
      mul_le_mul cc factor (by positivity) (by positivity)
    _ ≤ spectralNearL d := by unfold spectralNearL; linarith [show (0:ℚ)≤d by positivity]

theorem spectralNear_factors {s k i : ℕ} (hgap : k+1<s) (hi : i≤k) :
    let z := (1-(i:ℚ)/s)^2
    spectralDir k s i≤z^(s-k) ∧ spectralRect k s i≤z^(s-k-1) := by
  intro z
  let d := s-k
  have ds : d≤s := by omega
  have di : d+i≤s := by omega
  have d2 : 2≤d := by omega
  have h1 : s-d=k := by omega
  have h2 : s-(d-1)=k+1 := by omega
  have h3 : s-1-(d-1)=k := by omega
  have hd1 : d-1+i≤s-1 := by omega
  have hA := fallingRatio_le_pow (show s-i≤s by omega) ds
  have hB := fallingRatio_le_pow (show s-1-i≤s-1 by omega) (show d-1≤s-1 by omega)
  have hC := fallingRatio_le_pow (show s-i≤s by omega) (show d-1≤s by omega)
  have sP : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
  have sP' : (0:ℚ)<(s-1:ℕ) := by exact_mod_cast (show 0<s-1 by omega)
  have E : ((s-i:ℕ):ℚ)/s=1-(i:ℚ)/s := by
    rw [Nat.cast_sub (by omega : i≤s),sub_div,div_self sP.ne']
  have F : ((s-1-i:ℕ):ℚ)/(s-1:ℕ)≤1-(i:ℚ)/s := by
    rw [Nat.cast_sub (by omega : i≤s-1),sub_div,div_self sP'.ne']
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_left (by positivity) sP'
    exact_mod_cast (show s-1≤s by omega)
  have DA := fallingRatio_sub_transpose di
  have RA := fallingRatio_sub_transpose hd1
  have RB := fallingRatio_sub_transpose (by omega : d-1+i≤s)
  rw [h1] at DA
  rw [h3] at RA
  rw [h2] at RB
  rw [E] at hA hC
  have R₁ : fallingRatio k (s-1) i ≤ (1-(i:ℚ)/s)^(d-1) :=
    by rw [RA]; exact hB.trans (pow_le_pow_left₀ (by positivity) F _)
  have R₂ : fallingRatio (k+1) s i ≤ (1-(i:ℚ)/s)^(d-1) := by rwa [RB]
  have D₁ : fallingRatio k s i ≤ (1-(i:ℚ)/s)^d := by rwa [DA]
  have R : spectralRect k s i=fallingRatio k (s-1) i*fallingRatio (k+1) s i := by
    unfold spectralRect fallingRatio
    rw [div_mul_div_comm,div_mul_div_comm,mul_comm ((s.descFactorial i:ℕ):ℚ)]
  have u0 : 0≤1-(i:ℚ)/s := sub_nonneg.mpr ((div_le_iff₀ sP).mpr (by simpa using (show (i:ℚ)≤s by exact_mod_cast (show i≤s by omega))))
  constructor
  · have D := pow_le_pow_left₀ (fallingRatio_nonnegative k s i) D₁ 2
    rw [spectralDir,show z^d=((1-(i:ℚ)/s)^d)^2 by dsimp [z]; rw [←pow_mul,←pow_mul,mul_comm 2]]
    exact D
  · rw [R,show z^(d-1)=(1-(i:ℚ)/s)^(d-1)*(1-(i:ℚ)/s)^(d-1) by
      dsimp [z]; rw [← pow_mul,two_mul,pow_add]]
    exact mul_le_mul R₁ R₂ (fallingRatio_nonnegative _ _ _) (pow_nonneg u0 _)

#print axioms spectralNear_c_index
#print axioms spectralNear_factors
end HTTrees
