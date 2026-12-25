module

public import HTTrees.C1GridExtraction
public import HTTrees.C1SupportStructure

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem c1LeafFactorSum_nonneg {r : ℕ} (hr : 3≤r) (k : ℕ) :
    0≤c1LeafFactorSum r k := Finset.sum_nonneg fun i _ => c1LeafFactor_nonneg hr i

theorem c1RowBasic_bounds {n : ℕ} (hn : 5≤n) :
    (0<c1RowBasicH n ∧ c1RowBasicH n≤1/2) ∧ (0≤c1RowBasicE n ∧ c1RowBasicE n≤1/2) := by
  have E : (5 : ℚ)≤n := by exact_mod_cast hn
  by_cases h : n=160
  · norm_num [c1RowBasicH,c1RowBasicE,h]
  · have H : (0:ℚ)<2*(n : ℚ)-1 := by linarith
    have H' : (0:ℚ)<2*(n : ℚ)-2 := by linarith
    simp only [c1RowBasicH,c1RowBasicE,h,if_false]
    exact ⟨⟨div_pos (by linarith) H,(div_le_iff₀ H).mpr (by linarith)⟩,
      ⟨div_nonneg (by linarith) H'.le,(div_le_iff₀ H').mpr (by linarith)⟩⟩

private theorem factorSum3_expanded {r : ℕ} (hr : 3≤r) :
    c1LeafFactorSum r 3 =
      1+(1-((r : ℚ)-2)/(2*(r : ℚ)-2))+
        (1-((r : ℚ)-2)/(2*(r : ℚ)-2))*(1-((r : ℚ)-2)/(2*(r : ℚ)-3)) := by
  norm_num [c1LeafFactorSum,Finset.sum_range_succ,c1LeafFactor,Nat.cast_sub (by omega : 2≤r)]

theorem c1_row_leaf_sum_le {r : ℕ} (hr : 5≤r) :
    c1RowLeafSum3 (min r 160)≤c1LeafFactorSum r 3 := by
  rw [factorSum3_expanded (by omega : 3≤r)]
  have rc : (5:ℚ)≤r := by exact_mod_cast hr
  have H : (0:ℚ)<2*(r : ℚ)-2 := by linarith
  have H' : (0:ℚ)<2*(r : ℚ)-3 := by linarith
  by_cases h : 160≤r
  · rw [min_eq_right h]
    norm_num [c1RowLeafSum3,c1RowBasicE]
    have L₁ : 1/2≤1-((r:ℚ)-2)/(2*r-2) := by
      have Z : ((r:ℚ)-2)/(2*r-2)≤1/2 := (div_le_iff₀ H).mpr (by linarith)
      linarith only [Z]
    have L₂ : 1/2≤1-((r:ℚ)-2)/(2*r-3) := by
      have Z : ((r:ℚ)-2)/(2*r-3)≤1/2 := (div_le_iff₀ H').mpr (by linarith)
      linarith only [Z]
    have U := mul_le_mul L₁ L₂ (by norm_num : (0:ℚ)≤1/2) (by linarith : 0≤1-((r:ℚ)-2)/(2*r-2))
    linarith only [L₁,U]
  · have E : r≠160 := by omega
    rw [min_eq_left (by omega)]
    simp only [c1RowLeafSum3,c1RowBasicE,E,if_false]
    have K : 1-((r:ℚ)-2)/(2*r-3)=((r:ℚ)-1)/(2*r-3) := by
      apply (eq_div_iff H'.ne').mpr
      rw [sub_mul,one_mul,div_mul_cancel₀ _ H'.ne']
      ring
    rw [K,mul_div_assoc]

theorem c1RowLeafSum3_bounds {n : ℕ} (hn : 5≤n) :
    0≤c1RowLeafSum3 n ∧ c1RowLeafSum3 n≤3 := by
  have E := (c1RowBasic_bounds hn).2
  have A : 0≤1-c1RowBasicE n := by linarith only [E.2]
  have B : 1-c1RowBasicE n≤1 := by linarith only [E.1]
  by_cases h : n=160
  · norm_num [c1RowLeafSum3,c1RowBasicE,h]
  · have N : (5:ℚ)≤n := by exact_mod_cast hn
    have D : (0:ℚ)<2*(n : ℚ)-3 := by linarith
    have F : 0≤((n : ℚ)-1)/(2*n-3) := div_nonneg (by linarith) D.le
    have G : ((n : ℚ)-1)/(2*n-3)≤1 := (div_le_iff₀ D).mpr (by linarith)
    have G₀ := mul_nonneg A F
    have G₁ := mul_le_mul B G F (by norm_num : (0 : ℚ)≤1)
    simp only [c1RowLeafSum3,h,if_false,mul_div_assoc]
    constructor <;> linarith only [A,B,G₀,G₁]

/-- Row margins in C9 survive enlarging the actual moment and
deficit and using the possibly larger leaf-prefix mass at the true rank. -/
theorem c1_C9_transfer {r j : ℕ} (hr : 5≤r) {t Δ : ℚ}
    (ht : c1RowBottom j≤t) (ht0 : 29/100≤t) (hΔ : c1RowDeltaMin (min r 160) j≤Δ)
    (hΔ0 : 0≤Δ) (hΔ1 : Δ≤7/20)
    (hCheck : 1<(1+1/c1RowBasicH (min r 160))*c1RowDeltaMin (min r 160) j+
      c1RowLeafSum3 (min r 160)*(c1RowBottom j-c1RowBasicE (min r 160)*c1RowDeltaMin (min r 160) j)) :
    1<(1+1/c1RowBasicH (min r 160))*Δ+
      c1LeafFactorSum r 3*(t-c1RowBasicE (min r 160)*Δ) := by
  let n := min r 160
  let H := c1RowBasicH n
  let E := c1RowBasicE n
  let B := c1RowLeafSum3 n
  let d := c1RowDeltaMin n j
  have hn : 5≤n := le_min hr (by decide)
  obtain ⟨⟨hH,hH'⟩,hE,hE'⟩ := c1RowBasic_bounds hn
  obtain ⟨hB,hB'⟩ := c1RowLeafSum3_bounds hn
  have Hr : (2 : ℚ)≤1/H := (le_div_iff₀ hH).mpr (by linarith)
  have BE := mul_le_mul hB' hE' hE (by norm_num : (0:ℚ)≤3)
  have A := mul_le_mul_of_nonneg_left hΔ (show 0≤1+1/H-B*E by linarith only [Hr,BE])
  have T := mul_le_mul_of_nonneg_left ht hB
  have s0 : 0≤t-E*Δ := by
    have V := mul_le_mul hE' hΔ1 hΔ0 (by norm_num : (0:ℚ)≤1/2)
    linarith only [V,ht0]
  have U := mul_le_mul_of_nonneg_right (c1_row_leaf_sum_le hr) s0
  change 1<(1+1/H)*d+B*(c1RowBottom j-E*d) at hCheck
  change 1<(1+1/H)*Δ+c1LeafFactorSum r 3*(t-E*Δ)
  linarith only [A,T,U,hCheck]

theorem c1_C10_transfer_general {A B₀ B F₀ F g d Δ t₀ t E : ℚ}
    (hB₀ : 0≤B₀) (hB : B₀≤B) (hF₀ : 0≤F₀) (hF : F₀≤F) (hg : 0≤g)
    (hd₀ : 0≤d) (hd : d≤Δ) (ht : t₀≤t)
    (hM₀ : 0≤A+B₀) (hM₁ : 0≤A-B₀*E)
    (hCheck : 1<A*d+B₀*max d (t₀-E*d)+F₀*g*d) :
    1<A*Δ+B*max Δ (t-E*Δ)+F*g*Δ := by
  have P := c1_support_local_mono (A:=A) (B:=B₀) (t:=t₀) (E:=E) hB₀ hM₀ hM₁ hd
  have M : max Δ (t₀-E*Δ)≤max Δ (t-E*Δ) := max_le_max le_rfl (sub_le_sub_right ht _)
  have D : 0≤Δ := hd₀.trans hd
  have Md : 0≤max Δ (t₀-E*Δ) := D.trans (le_max_left _ _)
  have U := mul_le_mul hB M Md (hB₀.trans hB)
  have V := mul_le_mul (mul_le_mul_of_nonneg_right hF hg) hd hd₀
    (mul_nonneg (hF₀.trans hF) hg)
  linarith only [P,U,V,hCheck]

#print axioms c1_C10_transfer_general
#print axioms c1_C9_transfer

end HTTrees.Exterior
