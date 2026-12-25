module

public import HTTrees.SpectralScalarData
public import HTTrees.SpectralDualG9
public import HTTrees.SpectralMomentTotals

@[expose] public section

namespace HTTrees.SpectralCert

open PowerSeries ForestAnalytic
open scoped BigOperators PowerSeries

theorem rowF_monotone {r : DualRow} (hy : 0  ≤  r.y)
    (hY : ∀ i∈Finset.range 6, 0  ≤  r.yExtra[i]?.getD 0) : Monotone (rowF r) := by
  intro x y hxy
  unfold rowF
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      ((Odd.pow_le_pow (by decide : Odd (9:ℕ))).mpr ((div_le_div_iff_of_pos_right (by norm_num : (0:ℚ)<63/100)).mpr hxy)) hy
  · apply Finset.sum_le_sum
    intro i hi
    have H := Finset.mem_range.mp hi
    have Hi : (i:ℚ)<6 := by exact_mod_cast H
    exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_right hxy _))
      (div_nonneg (hY _ hi) (by linarith))

theorem rowF_nonnegative {r : DualRow} (hy : 0  ≤  r.y)
    (hY : ∀ i∈Finset.range 6, 0  ≤  r.yExtra[i]?.getD 0) {u : ℚ} (hu : 0  ≤  u) : 0  ≤  rowF r u := by
  unfold rowF
  apply add_nonneg (mul_nonneg hy (by positivity))
  apply Finset.sum_nonneg
  intro i hi
  have H := Finset.mem_range.mp hi
  have Hi : (i:ℚ)<6 := by exact_mod_cast H
  exact mul_nonneg (div_nonneg (hY i hi) (by linarith)) (le_max_left _ _)

/-- Summing G10 by the three exact binomial moments eliminates the
two signed dual terms and yields the strict tested moment bound. -/
theorem spectral_g10_sum {r : ℕ} (hr : 62  ≤  r) (H : ℚ⟦X⟧) (c : DualRow)
    (hH : CoeffNN H) (h0 : 0 < coeff 0 H)
    (plus : ∑ j∈Finset.range (r+1), coeff j H*spectralMomentCount r j*
      spectralDplus c.etaLo (spectralMomentU r j) (1/(r:ℚ)) (rowF c)  ≤  0)
    (minus : ∑ j∈Finset.range (r+1), coeff j H*spectralMomentCount r j*
      spectralDminus c.etaHi (spectralMomentU r j) (1/(r:ℚ)) (spectralNegativeTest c.w)  ≤  0)
    (test : ∀ u v : ℚ, 0  ≤  u → u  ≤  1 → 0  ≤  v → v  ≤  1/62 → 0 < g10 c u v)
    (hP : 0<phi (r-1) (2*r-1) H) :
    let P := phi (r-1) (2*r-1) H
    let a := phi (r-2) (2*r-2) H/P
    let b := phi r (2*r) H/P
    let v : ℚ := 1/(r:ℚ)
    (∑ j∈Finset.range (r+1), coeff j H*spectralMomentCount r j*
      (spectralMomentT r j-spectralMomentZ r j)*spectralF ((spectralMomentU r j-v)/(1-v))) <
      P*rowJ c a b v := by
  intro P a b v
  let S := Finset.range (r+1)
  let W (j : ℕ) := coeff j H*spectralMomentCount r j
  let u := spectralMomentU r
  let t := spectralMomentT r
  let z := spectralMomentZ r
  let f (j : ℕ) := spectralF ((u j-v)/(1-v))
  have p : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have w0 (j : ℕ) : 0 ≤ W j := mul_nonneg (hH _) (by unfold spectralMomentCount; positivity)
  have vu : v ≤ 1/62 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hr)
  have nt (j : ℕ) : 0<g10 c (u j) v := by
    apply test _ _ (by unfold u spectralMomentU; positivity) _ (by unfold v; positivity) vu
    unfold u spectralMomentU
    apply (div_le_iff₀ p).mpr
    rw [one_mul]
    exact_mod_cast Nat.sub_le r j
  have Sum : 0<∑ j∈S,W j*g10 c (u j) v := by
    have zmem : 0∈S := by simp [S]
    rw [← Finset.sum_erase_add _ _ zmem]
    apply add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun j _=>mul_nonneg (w0 _) (nt _).le))
    apply mul_pos _ (nt _)
    apply mul_pos h0
    unfold spectralMomentCount
    exact_mod_cast Nat.choose_pos (show r-0 ≤ 2*r-0 by omega)
  have ET : ∑ j∈S,W j*t j=P := spectral_moment_phi_first H r (by omega)
  have EZ : ∑ j∈S,W j*z j=phi (r-2) (2*r-2) H := spectral_moment_phi_second H r (by omega)
  have EC : ∑ j∈S,W j=phi r (2*r) H := rfl
  have El (j : ℕ) : W j*g10 c (u j) v =
      (c.I+c.E*v)*(W j*t j)+c.A*(W j*z j-362/1000*(W j*t j))+
      c.D*((W j*t j)/(362/1000)-W j)-W j*(t j-z j)*f j+
      W j*spectralDplus c.etaLo (u j) v (rowF c)+
      W j*spectralDminus c.etaHi (u j) v (spectralNegativeTest c.w) := by
    unfold g10 t z f v u
    simp only [spectralMomentZ,spectralMomentT]
    ring
  simp only [El,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,←Finset.sum_div,
    ET,EZ,EC] at Sum
  have E' : P*rowJ c a b v =
      (c.I+c.E*v)*P+c.A*(phi (r-2) (2*r-2) H-362/1000*P)+
      c.D*(P/(362/1000)-phi r (2*r) H) := by
    unfold rowJ a b
    change P*(c.I+c.A*(phi (r-2) (2*r-2) H/P-362/1000)+
      c.D*(1/(362/1000)-phi r (2*r) H/P)+c.E*v)=_
    have hp : P≠0 := hP.ne'
    field_simp [hp]
    <;> ring
  change _ < P*rowJ c a b v
  rw [E']
  linarith only [Sum,plus,minus]

#print axioms spectral_g10_sum
end HTTrees.SpectralCert
