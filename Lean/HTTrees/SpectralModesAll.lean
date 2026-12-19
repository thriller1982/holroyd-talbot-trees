module

public import HTTrees.SpectralNearComplete
public import HTTrees.SpectralEpsilonGridAll
public import HTTrees.SpectralG3

@[expose] public section

namespace HTTrees

theorem spectral_mode_bound {k s i : ℕ} (hs : 61 ≤ s) (hk : 0 < k) (hks : k < s)
    (hi : 1 ≤ i) (hik : i ≤ k) :
    spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
    ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  by_cases h : 400 ≤ s
  · exact spectral_large_mode_bound h hk hks hi hik
  by_cases i1 : i=1
  · subst i
    have H : spectralHarmonicIndex k s 1=1 := by
      unfold spectralHarmonicIndex
      have P : 0<(s:ℚ)+k := by
        have hSP : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
        positivity
      rw [Nat.cast_one,one_mul,sub_add_cancel,div_self P.ne']
    rw [H,mul_one]
    exact spectral_first_mode (by omega) hks
  apply spectral_reduce_mode_checks hk hks hs hi hik
  intro hgap hb
  by_cases hu : ((k:ℚ)/s) ≤ 95/100
  · by_cases hi70 : 70 ≤ i
    · exact spectral_smallS_tail_mode hk hgap hs hi70 hik hu hb.le
    have E₀ : (1/400:ℚ)≤1/(s:ℚ) := by
      apply div_le_div_of_nonneg_left (by norm_num)
      · exact_mod_cast (show 0<s by omega)
      · exact_mod_cast (show s≤400 by omega)
    have E₁ : (1:ℚ)/(s:ℚ)≤1/61 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact_mod_cast hs
    obtain ⟨p,q,e,f,hp,hpu,huq,hq,he0,he,hf,hf1,hc⟩ :=
      spectralEpsilonCover ((k:ℚ)/s) (1/(s:ℚ)) (by positivity) hu E₀ E₁ (i := i) (by omega) (by omega)
    exact spectral_epsilon_cell hs hk hgap (by omega) hik hp hpu huq (by linarith) he0 he hf hf1 hb.le hc
  · exact spectral_large_high_ratio hgap hs hi hik (lt_of_not_ge hu) hb.le

theorem spectral_G3_all {V : Type*} [DecidableEq V] (U : Finset V) {k s : ℕ}
    (hm : U.card=k+s) (hks : k ≤ s) (hs : 61 ≤ s)
    (A H J : Finset (Finset V))
    (hA : A⊆U.powersetCard k) (hH : H⊆U.powersetCard k) (hJ : J⊆U.powersetCard (k+1))
    (a_lt : A.card<(U.powersetCard k).card) (h_lt : H.card<(U.powersetCard k).card)
    (j_lt : J.card<(U.powersetCard (k+1)).card)
    (hcH : ∀ a∈A, ∀ b∈H, ¬Disjoint a b)
    (hcJ : ∀ a∈A, ∀ b∈J, 2≤(a∩b).card) :
    odds ((A.card:ℚ)/(U.powersetCard k).card) *
      (odds ((H.card:ℚ)/(U.powersetCard k).card)+(17/4)*odds ((J.card:ℚ)/(U.powersetCard (k+1)).card)) ≤
      ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 :=
  spectral_G3 U hm hks (by omega) A H J hA hH hJ a_lt h_lt j_lt hcH hcJ
    (fun hk hks i hi hik=>spectral_mode_bound hs hk hks hi hik)

#print axioms spectral_G3_all
end HTTrees
