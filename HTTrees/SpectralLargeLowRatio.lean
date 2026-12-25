module

public import HTTrees.SpectralLargeGridCover
public import HTTrees.SpectralGeometricTail

@[expose] public section

namespace HTTrees

def spectralGridEnvelope (p q : ℚ) (i : ℕ) : ℚ :=
  let c : ℚ := 1-p^3+q^2*(1+q)/798
  q^(2*i-2)+(17/4)*(((q+1/400)/(1-1/400))^i*q^(i-2))*
    (max 0 (c*(i:ℚ)-1))^2

theorem spectralGridEnvelope_tail {p q : ℚ} (hp : 0≤p) (hpq : p≤q) (hq0 : 0<q) (hq : q≤95/100)
    {i : ℕ} (hi : 32≤i) :
    spectralGridEnvelope p q i≤spectralGridEnvelope p q 32 := by
  let t : ℚ := (q+1/400)/(1-1/400)
  let c : ℚ := 1-p^3+q^2*(1+q)/798
  let b := q*t
  obtain ⟨hb0,hb,hc,hd⟩ := spectral_geometric_parameters hp hpq hq
  change 0<c at hc
  change 1/c≤71/10 at hd
  have H := spectral_geometric_tail (b:=b) (delta:=1/c) hb0 hb hd hi
  have C (n : ℕ) (hn : 32≤n) : max 0 (c*(n:ℚ)-1)=c*((n:ℚ)-1/c) := by
    have HN : (32:ℚ)≤n := by exact_mod_cast hn
    have arg : (0:ℚ)≤(n:ℚ)-1/c := by linarith
    have E : c*((n:ℚ)-1/c)=c*(n:ℚ)-1 := by field_simp
    rw [← E,max_eq_right (mul_nonneg hc.le arg)]
  have P (n : ℕ) (hn : 32≤n) :
      t^n*q^(n-2)*(max 0 (c*(n:ℚ)-1))^2 =
        (c^2/q^2)*(b^n*((n:ℚ)-1/c)^2) := by
    have Q : q^n=q^2*q^(n-2) := by rw [← pow_add]; congr 1; omega
    rw [C n hn,mul_pow,show b^n=q^n*t^n by rw [mul_pow],Q]
    field_simp
  have T := mul_le_mul_of_nonneg_left H
    (div_nonneg (sq_nonneg c) (sq_nonneg q))
  have P32 := P 32 le_rfl
  norm_num only [Nat.cast_ofNat] at P32
  rw [← P _ hi,← P32] at T
  have D : q^(2*i-2)≤q^(2*32-2) :=
    pow_le_pow_of_le_one hq0.le (by linarith) (by omega)
  simpa only [spectralGridEnvelope,mul_assoc,c,t,Nat.cast_ofNat] using
    add_le_add D (mul_le_mul_of_nonneg_left T (show (0:ℚ)≤17/4 by norm_num))

/-- All large-s modes in the low-ratio regime, including the geometric tail. -/
theorem spectral_large_low_ratio {k s i : ℕ} (hk : 0<k) (hks : k+1<s)
    (hs : 400≤s) (hi : 1≤i) (hik : i≤k) (hu : (k:ℚ)/s≤95/100)
    (hbig : 1≤spectralC k s*spectralHarmonicIndex k s i) :
    spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
    ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  by_cases he : i=1
  · subst i
    unfold spectralHarmonicIndex
    have E : (1:ℚ)*((s:ℚ)+k-1+1)/((s:ℚ)+k)=1 := by
      have P : 0<(s:ℚ)+k := by
        have hSP : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
        positivity
      rw [one_mul,sub_add_cancel,div_self P.ne']
    rw [Nat.cast_one,E,mul_one]
    exact spectral_first_mode (by omega) (by omega)
  by_cases h : i≤32
  · exact spectral_large_grid_modes hk hks hs (by omega) hik h hu hbig
  obtain ⟨p,q,hp,hpu,huq,hq,hc⟩ := spectralGridCover ((k:ℚ)/s) (by positivity) hu
    (i:=32) (by norm_num) (by norm_num)
  have qpos : 0<q := (show 0<(k:ℚ)/s by positivity).trans_le huq
  have H := spectralGridEnvelope_tail hp (hpu.trans huq) qpos hq (by omega : 32≤i)
  have I : spectralGridEnvelope p q i ≤ 1+(17/4)*p^6 := H.trans hc
  exact spectral_grid_cell hk hks hik hs (by omega) p q hp hpu huq hbig I

#print axioms spectral_large_low_ratio
end HTTrees
