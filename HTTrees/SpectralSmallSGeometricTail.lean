module

public import HTTrees.SpectralSmallSGridBounds

@[expose] public section

namespace HTTrees

theorem spectral_smallS_geometric_tail_step {b delta : ℚ} (hb0 : 0≤b) (hb : b≤(967/1000)^2)
    (hd : delta≤71/10) {n : ℕ} (hn : 70≤n) :
    b^(n+1)*(((n+1:ℕ):ℚ)-delta)^2 ≤ b^n*((n:ℚ)-delta)^2 := by
  have hn' : (70:ℚ)≤n := by exact_mod_cast hn
  have H : (967/1000:ℚ)*((n:ℚ)-delta+1)≤(n:ℚ)-delta := by linarith
  have Hpow := pow_le_pow_left₀ (show 0≤(967/1000:ℚ)*((n:ℚ)-delta+1) by apply mul_nonneg (by norm_num); linarith) H 2
  rw [mul_pow] at Hpow
  have Hscale := mul_le_mul_of_nonneg_right hb (sq_nonneg ((n:ℚ)-delta+1))
  have E := mul_le_mul_of_nonneg_left (Hscale.trans Hpow) (pow_nonneg hb0 n)
  rw [pow_succ,Nat.cast_succ]
  convert E using 1; ring

theorem spectral_smallS_geometric_tail {b delta : ℚ} (hb0 : 0≤b) (hb : b≤(967/1000)^2)
    (hd : delta≤71/10) {n : ℕ} (hn : 70≤n) :
    b^n*((n:ℚ)-delta)^2 ≤ b^70*(70-delta)^2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 70≤n
    · exact (spectral_smallS_geometric_tail_step hb0 hb hd h).trans (ih h)
    · obtain rfl : n=69 := by omega
      exact le_rfl

theorem spectral_smallS_geometric_parameters {p q : ℚ} (hp : 0≤p) (hpq : p≤q) (hq : q≤95/100) :
    let b := q*((q+1/61)/(1-1/61))
    let c : ℚ := 1-p^3+q^2*(1+q)/120
    0≤b ∧ b≤(967/1000)^2 ∧ 0<c ∧ 1/c≤71/10 := by
  intro b c
  have q0 := hp.trans hpq
  have p3 := pow_le_pow_left₀ hp (hpq.trans hq) 3
  have cq : 57/400 ≤ c := by
    have H : 0≤q^2*(1+q)/120 := by positivity
    dsimp [c]
    linarith
  have cpos : 0<c := by linarith
  refine ⟨by dsimp [b]; positivity,?_,cpos,?_⟩
  · have R : (q+1/61)/(1-1/61)≤((95/100:ℚ)+1/61)/(1-1/61) := by
      exact (div_le_div_iff_of_pos_right (by norm_num)).mpr (by linarith)
    exact (mul_le_mul hq R (by positivity) (by norm_num)).trans (by norm_num)
  · apply (div_le_iff₀ cpos).mpr
    linarith

#print axioms spectral_smallS_geometric_parameters
#print axioms spectral_smallS_geometric_tail
end HTTrees
