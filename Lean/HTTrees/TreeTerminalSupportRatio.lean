module

public import HTTrees.TreeSupportMatchingRatios
public import HTTrees.TreeSupportMatchingScalar

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

/-- Finite-rank error in the rational moment gain at the terminal-link
arguments. Both denominators have the lower bound two. -/
theorem matching_gain_error_window {x ε : ℚ}
    (hx : (35/100:ℚ)≤x) (hx' : x≤42/100) (he : 0≤ε) (he' : ε≤1/236) :
    c1MomentGain 0 x-c1MomentGain ε x≤ε/48 := by
  have x0 : 0≤x := by linarith
  have x4 : x≤(42/100:ℚ) := hx'
  have u := mul_nonneg (sub_nonneg.mpr hx) x0
  have d0 : 0≤(x^2-0)/3 := by rw [sub_zero]; positivity
  have dε : 0≤(x^2-ε)/3 := by nlinarith only [hx,u,he']
  have U : c1MomentDenom ε x-c1MomentDenom 0 x=ε/3 := by
    rw [c1MomentDenom,c1MomentDenom,max_eq_right d0,max_eq_right dε]; ring
  have dL : 2≤c1MomentDenom 0 x := by
    rw [c1MomentDenom,max_eq_right d0]
    nlinarith only [hx,mul_nonneg (sub_nonneg.mpr x4) x0]
  have dR : 2≤c1MomentDenom ε x := by linarith only [U,dL,he]
  unfold c1MomentGain
  rw [div_sub_div _ _ (by linarith : c1MomentDenom 0 x ≠ 0) (by linarith : c1MomentDenom ε x≠0),
    mul_comm (c1MomentDenom 0 x) (x*(1-x)),← mul_sub,U]
  apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
  have H := mul_le_mul_of_nonneg_right (show x*(1-x)≤1/4 by nlinarith only [sq_nonneg (x-1/2)]) (show 0≤ε/3 by positivity)
  have L := mul_le_mul_of_nonneg_right (show (4:ℚ)≤c1MomentDenom 0 x*c1MomentDenom ε x by
    exact (mul_le_mul dL dR (by norm_num) (by linarith)).trans_eq' (by norm_num)) (show 0≤ε/48 by positivity)
  linarith only [H,L]

theorem matching_terminal_gain_error {x ε : ℚ}
    (hx : (35/100:ℚ)≤x) (hx' : x≤templateR) (he : 0≤ε) (he' : ε≤1/236) :
    c1MomentGain 0 x-c1MomentGain ε x≤ε/48 :=
  matching_gain_error_window hx (hx'.trans (by norm_num [templateR])) he he'

theorem matching_terminal_gain_monotone {x : ℚ}
    (hx : (35/100:ℚ)≤x) (hx' : x≤templateR) :
    c1MomentGain 0 templateR≤c1MomentGain 0 x := by
  have x0 : 0≤x := by linarith
  have w0 : 0≤templateR := by norm_num [templateR]
  have w1 : templateR≤(1/2:ℚ) := by norm_num [templateR]
  unfold c1MomentGain
  apply (div_le_div_iff₀ (c1MomentDenom_pos (by norm_num) w0 w1)
    (c1MomentDenom_pos (by norm_num) x0 (hx'.trans w1))).mpr
  have E : x*(1-x)*c1MomentDenom 0 templateR-templateR*(1-templateR)*c1MomentDenom 0 x =
      (templateR-x)*(8/3*x*templateR+x+templateR-1) := by
    simp only [c1MomentDenom,sub_zero,max_eq_right (div_nonneg (sq_nonneg _) (by norm_num : (0:ℚ)≤3))]
    ring
  have Z : 0≤8/3*x*templateR+x+templateR-1 := by norm_num [templateR] at *; linarith only [hx]
  have P := mul_nonneg (sub_nonneg.mpr hx') Z
  linarith only [P,E]

def matchingTerminalRatio (r ξ : ℚ) : ℚ := templateR-((5/100)*ξ+43/100)/r

/-- Exact differential test for the sharpened ratio at terminal supports. -/
theorem matching_terminal_ratio_test {r ξ : ℚ} (hr : 62≤r)
    (hξ : 0≤ξ) (hξ' : ξ≤441/1000*r) :
    0≤matchingTerminalRatio r ξ ∧
    r-2<c1MomentTest (2*r-2) (2*r+ξ-2) (1/(4*(r-3))) (matchingTerminalRatio r ξ) := by
  let a := (5/100)*ξ+43/100
  let w := matchingTerminalRatio r ξ
  let ε := 1/(4*(r-3))
  have rp : 0<r := by linarith
  have eo : 0≤ε := by dsimp [ε]; exact div_nonneg (by norm_num) (by linarith)
  have et : ε≤1/236 := by dsimp [ε]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have ap : 0≤a := by dsimp [a]; positivity
  have wl : (35/100:ℚ)≤w := by
    have H : a/r≤templateR-35/100 := (div_le_iff₀ rp).mpr (by dsimp [a]; norm_num [templateR]; linarith only [hξ',hr])
    dsimp [w,matchingTerminalRatio]
    dsimp [a] at H
    linarith only [H]
  have wu : w≤templateR := sub_le_self _ (div_nonneg ap rp.le)
  refine ⟨by linarith only [wl],?_⟩
  have err := matching_terminal_gain_error wl wu eo et
  have mono := matching_terminal_gain_monotone wl wu
  have d : 0≤2*r+ξ-2 := by linarith
  have eBound : (2*r+ξ-2)*(ε/48)≤2/100 := by
    dsimp [ε]
    have K : 0<r-3 := by linarith
    apply le_of_mul_le_mul_right _ K
    field_simp [K.ne']
    linarith only [hξ',hr]
  have E := mul_le_mul_of_nonneg_left err d
  have L := mul_le_mul_of_nonneg_left mono d
  have C : (112/1000:ℚ)≤c1MomentGain 0 templateR := by
    norm_num [c1MomentGain,c1MomentDenom,templateR,max_def]
  have CF : (1/2:ℚ)≤templateR+c1MomentGain 0 templateR := by
    norm_num [c1MomentGain,c1MomentDenom,templateR,max_def]
  have H := mul_le_mul_of_nonneg_left CF (show 0≤2*r-2 by linarith)
  have H' := mul_le_mul_of_nonneg_left C hξ
  have A := mul_le_mul_of_nonneg_right (show 2*r-2≤2*r by linarith) (div_nonneg ap rp.le)
  have divEq : 2*r*(a/r)=2*a := by field_simp [rp.ne']
  rw [divEq] at A
  change r-2<c1MomentTest (2*r-2) (2*r+ξ-2) ε w
  unfold c1MomentTest
  have Hw : w=templateR-a/r := rfl
  have W : (2*r-2)*w=(2*r-2)*templateR-(2*r-2)*(a/r) := by rw [Hw]; ring
  nlinarith only [E,L,eBound,H,H',A,hξ,W,show a=(5/100)*ξ+43/100 by rfl]

#print axioms matching_terminal_ratio_test

end HTTrees.Exterior
