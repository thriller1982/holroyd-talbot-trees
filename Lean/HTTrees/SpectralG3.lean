module

public import HTTrees.SpectralLocalBoundary
public import HTTrees.SpectralMonotoneBranch

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

/-- G3 for a single projection. The only remaining numerical input is
the bounded squared singular factors at an interior projection. -/
theorem spectral_G3 (U : Finset V) {k s : ℕ} (hm : U.card=k+s) (hks : k≤s) (hs : 0<s)
    (A H J : Finset (Finset V))
    (hA : A⊆U.powersetCard k) (hH : H⊆U.powersetCard k) (hJ : J⊆U.powersetCard (k+1))
    (a_lt : A.card<(U.powersetCard k).card) (h_lt : H.card<(U.powersetCard k).card)
    (j_lt : J.card<(U.powersetCard (k+1)).card)
    (hcH : ∀ a∈A, ∀ b∈H, ¬Disjoint a b)
    (hcJ : ∀ a∈A, ∀ b∈J, 2≤(a∩b).card)
    (hf : 0 < k → k < s → ∀ i, 1 ≤ i → i ≤ k →
      spectralDir k s i+(17/4)*spectralRect k s i*(1-spectralC k s*spectralHarmonicIndex k s i)^2
      ≤ ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8) :
    odds ((A.card:ℚ)/(U.powersetCard k).card) *
      (odds ((H.card:ℚ)/(U.powersetCard k).card)+(17/4)*odds ((J.card:ℚ)/(U.powersetCard (k+1)).card)) ≤
      ((k:ℚ)/s)^2+(17/4)*((k:ℚ)/s)^8 := by
  by_cases hk : k=0
  · have hlt : A.card<1 := by simpa [hk] using a_lt
    have ha : A.card=0 := by omega
    simp [ha,hk,odds]
  by_cases he : k=s
  · subst k
    have H₀ := spectral_cross_family_odds_boundary U (by omega) hs A H J hA hH hJ a_lt h_lt j_lt hcH hcJ
      (17/4) (by norm_num)
    have H₁ : odds ((A.card:ℚ)/(U.powersetCard s).card) *
        (odds ((H.card:ℚ)/(U.powersetCard s).card)+(17/4)*odds ((J.card:ℚ)/(U.powersetCard (s+1)).card)) ≤
        1+(17/4) := by
      unfold odds at H₀ ⊢
      apply (Rat.cast_le (K:=ℝ)).mp
      push_cast
      exact H₀
    rw [div_self (by exact_mod_cast hs.ne' : (s:ℚ)≠0)]
    simpa using H₁
  · have hks' : k<s := lt_of_le_of_ne hks he
    let W : ℝ := ((k:ℝ)/s)^2+(17/4)*((k:ℝ)/s)^8
    have hc (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
        squaredFactor U.card k k i + (17/4)*shiftFactor U.card i (spectralC k s:ℝ)^2*
          squaredFactor U.card k (k+1) i≤W := by
      have E := hf (Nat.pos_of_ne_zero hk) hks' i hi hik
      have B := (Rat.cast_le (K:=ℝ)).mpr E
      push_cast at B
      simp only [W,shiftFactor,squaredFactor,hm,show k+s-k=s by omega,
        show k+s-(k+1)=s-1 by omega]
      unfold spectralDir spectralRect spectralHarmonicIndex at B
      push_cast at B ⊢
      have R : (fallingRatio k (s-1) i:ℝ)*(fallingRatio (k+1) s i:ℝ)=
          (fallingRatio k s i:ℝ)*(fallingRatio (k+1) (s-1) i:ℝ) := by
        unfold fallingRatio
        push_cast
        rw [div_mul_div_comm,div_mul_div_comm,mul_comm (↑((s-1).descFactorial i):ℝ)]
      rw [mul_assoc (17/4:ℝ),mul_comm ((1-_)^2),← mul_assoc, mul_assoc (17/4:ℝ), R]
      convert B using 1; ring
    have T := spectral_cross_family_odds U (by omega) A H J hA hH hJ a_lt h_lt j_lt hcH hcJ
      (spectralC k s:ℝ) (17/4) W (by norm_num) (by dsimp [W]; positivity) hc
    dsimp [W] at T
    unfold odds at T ⊢
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact T

#print axioms spectral_G3
end HTTrees
