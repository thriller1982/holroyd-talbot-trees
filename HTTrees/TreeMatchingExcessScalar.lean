module

public import HTTrees.TreeTerminalSupportRatio
public import HTTrees.C1TailAnalytic

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic

/-- At rho the differential test already excludes the next moment
ratio for at most nine isolates, at every rank from 62. -/
theorem matching_rho_test {r : ℚ} (hr : 62≤r) :
    r-2<c1MomentTest (2*r-2) (2*r-10) (1/(4*(r-3))) templateR := by
  let ε := 1/(4*(r-3))
  have ep : 0≤ε := by dsimp [ε]; exact div_nonneg (by norm_num) (by linarith)
  have eup : ε≤1/236 := by dsimp [ε]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have E := matching_terminal_gain_error (x:=templateR) (by norm_num [templateR]) le_rfl ep eup
  have K : 0<r-3 := by linarith
  have B : (2*r-10)*(ε/48)≤12/1000 := by
    dsimp [ε]
    apply le_of_mul_le_mul_right _ K
    field_simp [K.ne']
    linarith only [hr]
  have F := mul_le_mul_of_nonneg_left E (show 0≤2*r-10 by linarith)
  have T := matching_ratio_scalar_test (r:=r) (j:=2) (i:=9) (x:=templateR) hr
    (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
  unfold c1MomentTest at T ⊢
  change r-2<(2*r-2)*templateR+(2*r-10)*c1MomentGain ε templateR
  nlinarith only [T,B,F]

/-- The extra contribution beyond rho at a core link is at most
the explicit deficit of its differential coefficient divided by
the lower derivative bound. -/
theorem matching_next_excess {r D y : ℚ} (hr : 62≤r)
    (hD : 0≤D) (hD' : D≤2*r-3) (hy0 : 0≤y) (hy : y≤1/2)
    (hTest : c1MomentTest (2*r-2) D (1/(4*(r-3))) y≤r-2) :
    max 0 (y-templateR)≤(23/200)*((2*r-3)-D)/((7/4)*(r-1)) := by
  let ε := 1/(4*(r-3))
  have hR0 : 0≤templateR := by norm_num [templateR]
  have hR1 : templateR≤(1/2:ℚ) := by norm_num [templateR]
  have hε : 0≤ε := div_nonneg (by norm_num) (by linarith)
  have hp : 0<(7/4)*(r-1) := by linarith
  have C : 0≤(23/200)*((2*r-3)-D)/((7/4)*(r-1)) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hD')) hp.le
  refine max_le C ?_
  by_cases h : y≤templateR
  · exact (sub_nonpos.mpr h).trans C
  have hR : templateR≤y := le_of_lt (lt_of_not_ge h)
  have E := c1MomentTest_increment (M:=2*r-2) (D:=D) (ε:=ε) hD hε hR0 hR hy
  have A := matching_rho_test hr
  have B : c1MomentTest (2*r-2) (2*r-10) ε templateR≤c1MomentTest (2*r-2) (2*r-3) ε templateR :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (c1MomentGain_nonneg hε hR0 hR1))
  have F := A.trans_le B
  have K := mul_le_mul_of_nonneg_left (c1MomentGain_le hε hR0 hR1) (sub_nonneg.mpr hD')
  have V := mul_le_mul_of_nonneg_right
    (show (7/4)*(r-1)≤(2*r-2)-D/8 by linarith only [hD']) (sub_nonneg.mpr hR)
  apply (le_div_iff₀ hp).mpr
  unfold c1MomentTest at E F hTest
  nlinarith only [E,F,hTest,K,V]

#print axioms matching_rho_test
#print axioms matching_next_excess

end HTTrees.Exterior
