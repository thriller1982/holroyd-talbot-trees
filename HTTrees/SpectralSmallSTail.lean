module

public import HTTrees.SpectralSmallSGridCover
public import HTTrees.SpectralSmallSGeometricTail

@[expose] public section

namespace HTTrees

def spectralSmallSGridEnvelope (p q : ℚ) (i : ℕ) : ℚ :=
  let c : ℚ := 1-p^3+q^2*(1+q)/120
  q^(2*i-2)+(17/4)*(((q+1/61)/(1-1/61))^i*q^(i-2))*
    (max 0 (c*(i:ℚ)-1))^2

theorem spectralSmallSGridEnvelope_tail {p q : ℚ} (hp : 0≤p) (hpq : p≤q) (hq0 : 0<q) (hq : q≤95/100)
    {i : ℕ} (hi : 70≤i) :
    spectralSmallSGridEnvelope p q i≤spectralSmallSGridEnvelope p q 70 := by
  let t : ℚ := (q+1/61)/(1-1/61)
  let c : ℚ := 1-p^3+q^2*(1+q)/120
  let b := q*t
  obtain ⟨hb0,hb,hc,hd⟩ := spectral_smallS_geometric_parameters hp hpq hq
  change 0<c at hc
  change 1/c≤71/10 at hd
  have H := spectral_smallS_geometric_tail (b:=b) (delta:=1/c) hb0 hb hd hi
  have C (n : ℕ) (hn : 70≤n) : max 0 (c*(n:ℚ)-1)=c*((n:ℚ)-1/c) := by
    have HN : (70:ℚ)≤n := by exact_mod_cast hn
    have arg : (0:ℚ)≤(n:ℚ)-1/c := by linarith
    have E : c*((n:ℚ)-1/c)=c*(n:ℚ)-1 := by field_simp
    rw [← E,max_eq_right (mul_nonneg hc.le arg)]
  have P (n : ℕ) (hn : 70≤n) :
      t^n*q^(n-2)*(max 0 (c*(n:ℚ)-1))^2 =
        (c^2/q^2)*(b^n*((n:ℚ)-1/c)^2) := by
    have Q : q^n=q^2*q^(n-2) := by rw [← pow_add]; congr 1; omega
    rw [C n hn,mul_pow,show b^n=q^n*t^n by rw [mul_pow],Q]
    field_simp
  have T := mul_le_mul_of_nonneg_left H
    (div_nonneg (sq_nonneg c) (sq_nonneg q))
  have P70 := P 70 le_rfl
  norm_num only [Nat.cast_ofNat] at P70
  rw [← P _ hi,← P70] at T
  have D : q^(2*i-2)≤q^(2*70-2) :=
    pow_le_pow_of_le_one hq0.le (by linarith) (by omega)
  simpa only [spectralSmallSGridEnvelope,mul_assoc,c,t,Nat.cast_ofNat] using
    add_le_add D (mul_le_mul_of_nonneg_left T (show (0:ℚ)≤17/4 by norm_num))

theorem spectral_smallS_tail_mode {k s i : ℕ} (hk : 0<k) (hks : k+1<s)
    (hs : 61≤s) (hi : 70≤i) (hik : i≤k) (hu : (k:ℚ)/s≤95/100)
    (hbig : 1≤spectralC k s*spectralHarmonicIndex k s i) :
    spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
    ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  obtain ⟨p,q,hp,hpu,huq,hq,hc⟩ := spectralSmallSGridCover ((k:ℚ)/s) (by positivity) hu
  have qpos : 0<q := (show 0<(k:ℚ)/s by positivity).trans_le huq
  have H := spectralSmallSGridEnvelope_tail hp (hpu.trans huq) qpos hq hi
  have I : spectralSmallSGridEnvelope p q i ≤ 1+(17/4)*p^6 := H.trans hc
  exact spectral_smallS_grid_cell hk hks hik hs (by omega) p q hp hpu huq hbig I

#print axioms spectral_smallS_tail_mode
end HTTrees
