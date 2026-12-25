module

public import HTTrees.C1GridAdjustment
public import HTTrees.C1AdjustmentBudget
public import HTTrees.C1TailGraphBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1_finite_adjustment_pointwise {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 5≤ r) (hr' : r<160) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (hn : 2≤ Fintype.card V)
    (hTwo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card≤2)
    {v : V} (hv : ∀ w, ¬ LeafAt G v w)
    (hI : 3≤(isolatedOn G (outsideClosed G Finset.univ v)).card)
    {j : ℕ} {Δ : ℚ} (hδ : c1RowDeltaMin r j≤Δ) (hq : c1Q G r≤1-Δ) :
    let R := c1SupportRatio (r : ℚ)
    max (c1D G r v) (c1E G r v/R)-c1D G r v ≤
      c1RowW r j/(r : ℚ)*(((isolatedOn G (outsideClosed G Finset.univ v)).card-2 : ℕ) : ℚ) := by
  let I := (isolatedOn G (outsideClosed G Finset.univ v)).card
  let i := min I (2*r-1)
  let b := min 14 ((i+1)/2)
  let R := c1SupportRatio (r : ℚ)
  let H := c1ReplayRoot r 1 i
  let E := c1ReplayRoot r 2 i
  let Y := c1Sigma G r v
  let U := 1-c1Hit b*c1RowDeltaMin r j
  let W := c1RowW r j
  have rq : (5:ℚ)≤ r := by exact_mod_cast hr
  have rp : (0:ℚ)<r := by linarith
  have hp := c1P_pos hG.isAcyclic (by omega) hm
  have hi : 3≤ i := le_min hI (by omega)
  have hi' : i<2*r := (min_le_right _ _).trans_lt (by omega)
  have ip : 0<((i : ℚ)-2) := by
    have H : (3:ℚ)≤ i := by exact_mod_cast hi
    linarith
  have Rpos : 0<R := by
    unfold R c1SupportRatio c1Rho
    have H := (div_lt_iff₀ rp).mpr (show (44/100 : ℚ)<(38766/100000)*r by linarith)
    linarith only [H]
  have hRat := c1_row_link_actual_ratios hG.isAcyclic hr hm v (i:=I) le_rfl
  have HR (k : ℕ) : c1ReplayRoot (min r 160) k I=c1ReplayRoot r k i := by
    rw [min_eq_left hr'.le,c1ReplayRoot,c1ReplayRoot,if_neg (by omega : r≠160),if_neg (by omega : r≠160),c1FiniteRoot,c1FiniteRoot]
    have K : 2*r-1-I=2*r-1-i := by dsimp [i]; omega
    rw [K]
  rw [HR 1,HR 2] at hRat
  obtain ⟨Y0,x0,_⟩ := c1_normalized_vertex_nonneg hG.isAcyclic (by omega) hm v
  have ICap : I≤2*(c1SupportNeighbors G v).card :=
    c1_isolated_link_le_support_neighbors hG hn v (fun w hw => by
      by_cases h : w∈supportVertices G
      · exact hTwo w h
      · by_contra! h'
        exact h (c1_mem_support_iff_card_pos.mpr (by omega)))
  have hb : b≤(c1SupportNeighbors G v).card := by dsimp [b,i]; omega
  have G0 : 0≤ c1Hit b := by
    unfold c1Hit c1Survive
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
  have Yle : Y≤ U := (c1_sigma_support_subset_bound hG (by omega) hm hv hb hq).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hδ G0) 1)
  have U0 : 0≤ U := Y0.trans Yle
  have W0 : 0≤ W := c1RowW_nonneg r j
  have H0 : 0≤ H := (c1ReplayRoot_between r 1 i).1
  have WT := c1RowW_term_le (j:=j) (show r≠160 by omega) hi hi'
  have M : (E/R-1)*H*U≤(W/r)*((i : ℚ)-2) := by
    change (r : ℚ)*(E/R-1)*H*U/((i : ℚ)-2)≤ W at WT
    have T := (div_le_iff₀ ip).mp WT
    apply (mul_le_mul_iff_left₀ rp).mp
    have X : (W/r*((i : ℚ)-2))*(r : ℚ)=W*((i : ℚ)-2) := by
      rw [mul_right_comm (W/r) ((i : ℚ)-2) (r : ℚ),div_mul_cancel₀ _ rp.ne']
    rw [X,mul_comm _ (r : ℚ)]
    linarith only [T]
  have MM : max 0 (E/R-1)*H*U≤(W/r)*((i : ℚ)-2) := by
    by_cases h : E/R-1≤0
    · rw [max_eq_left h,zero_mul,zero_mul]
      exact mul_nonneg (div_nonneg W0 rp.le) ip.le
    · rw [max_eq_right (le_of_not_ge h)]
      exact M
  have F := c1_core_adjustment_pointwise Rpos x0 H0 hRat.1 hRat.2 Yle MM
  have Tail : ((i : ℚ)-2)≤((I-2 : ℕ) : ℚ) := by
    rw [← Nat.cast_ofNat (R:=ℚ) (n:=2),← Nat.cast_sub (show 2≤ i by omega)]
    exact_mod_cast Nat.sub_le_sub_right (min_le_left I (2*r-1)) 2
  exact F.trans (mul_le_mul_of_nonneg_left Tail (div_nonneg W0 rp.le))

#print axioms c1_finite_adjustment_pointwise

end HTTrees.Exterior
