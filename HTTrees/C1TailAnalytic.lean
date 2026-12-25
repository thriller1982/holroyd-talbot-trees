module

public import HTTrees.C1RowStructure
public import HTTrees.C1ClipLocalBounds

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem c1R_between_large {r : ℚ} (hr : 160≤ r) :
    38491/100000≤ c1SupportRatio r ∧ c1SupportRatio r≤1/2 := by
  have hp : 0<r := by linarith
  have E := (div_le_div_iff₀ hp (by norm_num : (0:ℚ)<160)).mpr
    (mul_le_mul_of_nonneg_left hr (show (0:ℚ)≤44/100 by norm_num))
  have N : 0≤(44/100 : ℚ)/r := div_nonneg (by norm_num) hp.le
  unfold c1SupportRatio c1Rho
  constructor <;> linarith only [E,N]

theorem c1Delta_tail_lower {r t : ℚ} (hr : 160≤ r) (ht : t≤ c1Rho) :
    1795/10000≤(1/2-t)/(1-c1Rho)-(53/100)/r := by
  have E := (div_le_div_iff₀ (show 0<r by linarith) (by norm_num : (0:ℚ)<160)).mpr
    (mul_le_mul_of_nonneg_left hr (show (0:ℚ)≤53/100 by norm_num))
  have F := div_le_div_of_nonneg_right (sub_le_sub_left ht (1/2:ℚ)) (show (0:ℚ)≤1-c1Rho by norm_num [c1Rho])
  norm_num [c1Rho] at F ⊢
  linarith only [F,E]

theorem c1_next_excess_scalar {r D y : ℚ} (hr : 160≤ r)
    (hD : 0≤ D) (hD' : D≤2*r-3) (hy0 : 0≤ y) (hy : y≤1/2)
    (hTest : c1MomentTest (2*r-2) D (1/(4*(r-3))) y≤ r-2) :
    max 0 (y-c1SupportRatio r) ≤ (23/200)*((2*r-3)-D)/((7/4)*(r-1)) := by
  let R := c1SupportRatio r
  let ε := 1/(4*(r-3))
  obtain ⟨hRlo,hRhi⟩ := c1R_between_large hr
  have hR0 : 0≤ R := (show (0:ℚ)≤38491/100000 by norm_num).trans hRlo
  have hε : 0≤ε := div_nonneg (by norm_num) (by linarith)
  have hp : 0<(7/4)*(r-1) := by linarith
  have C : 0≤(23/200)*((2*r-3)-D)/((7/4)*(r-1)) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hD')) hp.le
  refine max_le C ?_
  by_cases h : y≤ R
  · exact (sub_nonpos.mpr h).trans C
  have hR : R≤ y := le_of_lt (lt_of_not_ge h)
  have E := c1MomentTest_increment (M:=2*r-2) (D:=D) (ε:=ε) hD hε hR0 hR hy
  have W := c1_support_ratio_test (show 4≤ r by linarith)
  change r-2<c1MomentTest (2*r-2) (2*r-3) ε R at W
  have G := mul_le_mul_of_nonneg_left (c1MomentGain_le hε hR0 hRhi) (sub_nonneg.mpr hD')
  have V := mul_le_mul_of_nonneg_right
    (show (7/4)*(r-1)≤(2*r-2)-D/8 by linarith only [hD']) (sub_nonneg.mpr hR)
  apply (le_div_iff₀ hp).mpr
  unfold c1MomentTest at E W hTest
  linarith only [E,W,hTest,G,V]

private theorem c1Gain_floor {ε x : ℚ} (he : 0≤ε) (hx0 : 0≤ x) (hx1 : x≤1/2) :
    x*(1-x)/(1+3*x)≤ c1MomentGain ε x := by
  have H := c1MomentDenom_pos he hx0 hx1
  have h : (0:ℚ)<1+3*x := by linarith
  apply (div_le_div_iff₀ h H).mpr
  have K : c1MomentDenom ε x≤1+3*x := by
    unfold c1MomentDenom
    linarith only [le_max_left 0 ((x^2-ε)/3)]
  exact mul_le_mul_of_nonneg_left K (mul_nonneg hx0 (by linarith))

theorem c1_first_tail_cap_scalar {r D ε y x i : ℚ}
    (hr : 160≤ r) (hi : 0≤ i ∧ i≤14) (he : 0≤ε) (hD : 2*r-1-i≤ D) (hD' : D≤2*r-1)
    (hx : 0≤ x ∧ x≤1/2) (hy : y≤1/2)
    (hTest : c1MomentTest (2*r-1) D ε y≤ r-1)
    (g₁ : 1/2<x+x*(1-x)/(1+3*x))
    (g₂ : 159<319*x+(319-i)*(x*(1-x)/(1+3*x))) :
    y<x := by
  let f := x*(1-x)/(1+3*x)
  have hp : 0≤2*r-1-i := by linarith only [hr,hi.2]
  have F := c1Gain_floor he hx.1 hx.2
  have f0 : 0≤ f := div_nonneg (mul_nonneg hx.1 (by linarith only [hx.2])) (by linarith only [hx.1])
  have U := mul_le_mul hD F f0 (hp.trans hD)
  have V := mul_nonneg (sub_nonneg.mpr hr) (show 0≤2*(x+f)-1 by linarith only [g₁])
  have S : r-1<c1MomentTest (2*r-1) D ε x := by
    unfold c1MomentTest
    linarith only [U,V,g₂]
  exact c1MomentTest_above_gives_upper (hp.trans hD) (by linarith only [hr,hD']) he hx.1 hy hTest S

#print axioms c1_next_excess_scalar
#print axioms c1_first_tail_cap_scalar

end HTTrees.ForestAnalytic
