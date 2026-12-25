module

public import HTTrees.C1GridGraphAdapters

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1Row_leaf_factor_nonneg {n i : ℕ} (hn : 5≤n) (hi : i≤2) :
    0≤(c1RowLeafArr n)[i]! := by
  have hE := (c1RowBasic_bounds hn).2
  have H : 0≤1-c1RowBasicE n := by linarith only [hE.2]
  have N : (5:ℚ)≤n := by exact_mod_cast hn
  interval_cases i <;> simp [c1RowLeafArr]
  · linarith only [H]
  · split
    · norm_num
    · exact div_nonneg (mul_nonneg H (by linarith)) (by linarith)

theorem c1Row_leaf_factor_le {r i : ℕ} (hr : 5≤r) (hi : i≤2) :
    (c1RowLeafArr (min r 160))[i]!≤c1LeafFactor r i := by
  have rq : (5:ℚ)≤r := by exact_mod_cast hr
  have D₁ : 0<2*(r : ℚ)-2 := by linarith
  have D₂ : 0<2*(r : ℚ)-3 := by linarith
  have a₁ : (1/2 : ℚ)≤1-((r : ℚ)-2)/(2*r-2) := by
    have H := (div_le_iff₀ D₁).mpr (show (r:ℚ)-2≤(1/2)*(2*r-2) by linarith)
    linarith only [H]
  have a₂ : (1/2 : ℚ)≤1-((r : ℚ)-2)/(2*r-3) := by
    have H := (div_le_iff₀ D₂).mpr (show (r:ℚ)-2≤(1/2)*(2*r-3) by linarith)
    linarith only [H]
  have K : 1-((r:ℚ)-2)/(2*r-3)=((r:ℚ)-1)/(2*r-3) := by
    apply (eq_div_iff D₂.ne').mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ D₂.ne']
    ring
  by_cases h : 160≤r
  · rw [min_eq_right h]
    interval_cases i <;> norm_num [c1RowLeafArr,c1RowBasicE,c1LeafFactor,Nat.cast_sub (by omega : 2≤r)]
    · exact a₁
    · norm_num at a₁ a₂
      have E := mul_le_mul a₁ a₂ (by norm_num : (0:ℚ)≤1/2) (show 0≤1-((r : ℚ)-2)/(2*r-2) by linarith only [a₁])
      norm_num at E
      exact E
  · have hn : r≠160 := by omega
    rw [min_eq_left (by omega)]
    interval_cases i <;>
      simp [c1RowLeafArr,c1RowBasicE,c1LeafFactor,hn,Nat.cast_sub (by omega : 2≤r)]
    rw [K,mul_div_assoc]

theorem c1Row_leaf_sum_le {r k : ℕ} (hr : 5≤r) (hk : k≤3) :
    (((List.range k).map (fun i => (c1RowLeafArr (min r 160))[i]!)).sum)≤c1LeafFactorSum r k := by
  induction k with
  | zero => simp [c1LeafFactorSum]
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,c1LeafFactorSum,Finset.sum_range_succ]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact add_le_add (ih (by omega)) (c1Row_leaf_factor_le hr (by omega))

theorem c1Row_leaf_sum_nonneg {n k : ℕ} (hn : 5≤n) (hk : k≤3) :
    0≤(((List.range k).map (fun i => (c1RowLeafArr n)[i]!)).sum) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact add_nonneg (ih (by omega)) (c1Row_leaf_factor_nonneg hn (by omega))

theorem c1_delta_row_bounds {r j : ℕ} (hr : 5≤r) (hj : j≤387) {t : ℚ}
    (ht0 : 29/100≤t) (ht1 : t≤c1RowTop j) :
    0<c1RowDeltaMin (min r 160) j ∧
    c1RowDeltaMin (min r 160) j≤c1Delta r t ∧ c1Delta r t≤7/20 := by
  let n := min r 160
  have hn : (5:ℚ)≤n := by exact_mod_cast (show 5≤n from le_min hr (by decide))
  have hr' : (5:ℚ)≤r := by exact_mod_cast hr
  have nr : (n : ℚ)≤r := by exact_mod_cast min_le_left r 160
  have E := (div_le_div_iff₀ (show (0:ℚ)<r by linarith) (show (0:ℚ)<n by linarith)).mpr
    (mul_le_mul_of_nonneg_left nr (show (0:ℚ)≤53/100 by norm_num))
  have F := div_le_div_of_nonneg_right (sub_le_sub_left ht1 (1/2:ℚ)) (show (0:ℚ)≤1-c1Rho by norm_num [c1Rho])
  have htJ : c1RowTop j≤388/1000 := by
    have K : (j:ℚ)≤387 := by exact_mod_cast hj
    unfold c1RowTop c1RowBottom
    linarith
  have F₀ := div_le_div_of_nonneg_right (sub_le_sub_left htJ (1/2:ℚ)) (show (0:ℚ)≤1-c1Rho by norm_num [c1Rho])
  have E₀ := (div_le_div_iff₀ (show (0:ℚ)<n by linarith) (show (0:ℚ)<5 by norm_num)).mpr
    (mul_le_mul_of_nonneg_left hn (show (0:ℚ)≤53/100 by norm_num))
  have F₁ := div_le_div_of_nonneg_right (sub_le_sub_left ht0 (1/2:ℚ)) (show (0:ℚ)≤1-c1Rho by norm_num [c1Rho])
  have E₁ : 0≤(53/100 : ℚ)/r := by positivity
  change 0<c1RowDeltaMin n j ∧ c1RowDeltaMin n j≤c1Delta r t ∧ c1Delta r t≤7/20
  unfold c1RowDeltaMin c1Delta
  refine ⟨?_,?_,?_⟩
  · norm_num [c1Rho] at F₀ ⊢
    linarith only [F₀,E₀]
  · linarith only [F,E]
  · norm_num [c1Rho] at F₁ ⊢
    linarith only [F₁,E₁]

private theorem c1_local_H_E_between {n k b : ℕ} (hn : 5≤n) :
    (0≤c1RowLocalH n k b ∧ c1RowLocalH n k b≤1/2) ∧
    (0≤c1RowLocalE n k b ∧ c1RowLocalE n k b≤1/2) := by
  by_cases h : b=14
  · simpa only [c1RowLocalH,c1RowLocalE,h,if_true] using
      (show (0≤c1RowBasicH n ∧ c1RowBasicH n≤1/2) ∧ (0≤c1RowBasicE n ∧ c1RowBasicE n≤1/2) from
        ⟨⟨(c1RowBasic_bounds hn).1.1.le,(c1RowBasic_bounds hn).1.2⟩,(c1RowBasic_bounds hn).2⟩)
  · simpa only [c1RowLocalH,c1RowLocalE,h,if_false] using
      ⟨c1ReplayRoot_between n 1 (k*b),c1ReplayRoot_between n 2 (k*b)⟩

theorem c1_local_monotonicity {r k : ℕ} (hr : 5≤r) (hk : k≤3)
    {H E : ℚ} (hH : 0<H) (hH' : H≤1/2) (hE : 0≤E) (hE' : E≤1/2) :
    0≤1+1/H-c1LeafFactorSum r k*E := by
  have W := mul_le_mul (c1_leaf_factor_sum_le hr k) hE' hE (show (0:ℚ)≤k by positivity)
  have K : (k : ℚ)≤3 := by exact_mod_cast hk
  have D := (le_div_iff₀ hH).mpr (show (2:ℚ)*H≤1 by linarith)
  linarith only [D,W,K]

/-- The arithmetic replay at the appropriate row forces the
support-degree restrictions in the actual tree, under failure of C1. -/
theorem c1_structure_of_replayed_row {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 5≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (ha : 29/100≤c1T G r) (hFail : c1Q G r≤1-c1Delta r (c1T G r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) :
    (∀ v∈supportVertices G,(leavesAt G Finset.univ v).card≤2) ∧
    (∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=2 → (c1SupportNeighbors G v).card=0) ∧
    (∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=1 → (c1SupportNeighbors G v).card≤2) := by
  let n := min r 160
  let t := c1T G r
  let Δ := c1Delta r t
  have hn : 5≤n := le_min hr (by decide)
  have hP := c1P_pos hG.isAcyclic (by omega) hm
  have hSize : 3≤Fintype.card V := by
    obtain ⟨S,hS⟩ := exists_maximalIn G Finset.univ
    have H := hm S hS
    rw [show (2*(r : ℤ)).toNat=2*r by omega] at H
    have K := Finset.card_le_univ S
    omega
  have tMax := c1T_le_row_tmax hG hr hm
  have tRho : t≤c1Rho := tMax.trans (by unfold c1RowTMax; split; exact le_rfl; exact min_le_left _ _)
  obtain ⟨j,hj,hj',ht0,ht1⟩ := c1_interval_grid_cover ha tRho
  have q₀ := c1_grid_no_skip_of_small_star hG hr hm ha hFail hj hj' ht0 ht1.le
  obtain ⟨hpos,hδ,δcap⟩ := c1_delta_row_bounds hr hj' ha ht1.le
  have Δpos : 0<Δ := hpos.trans_le hδ
  have hD (v : V) (hv : v∈supportVertices G) : Δ≤c1D G r v := by
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hv
    have E := (c1Sigma_le_Q (by omega) hP y).trans hFail
    rw [c1_d_leaf_support hP hy]
    exact le_sub_comm.mp E
  obtain ⟨⟨H₀,H₀'⟩,E₀,E₀'⟩ := c1RowBasic_bounds hn
  have C9 := c1_C9_transfer hr ht0 ha hδ Δpos.le δcap (c1RowReplay_C9 hReplay hj hj' q₀.1 q₀.2)
  apply c1_support_structure_of_tests hG hSize (by omega) hm
    (c1RowLocalH n) (c1RowLocalE n) hD H₀ (c1_local_monotonicity hr (by decide) H₀ H₀' E₀ E₀')
    (fun v _ => c1_row_basic_actual_ratios hG.isAcyclic hr hm v) C9
  · intro k v hk₀ hk₁ hv hk hCaps
    let b := min 14 (c1SupportNeighbors G v).card
    obtain ⟨⟨Hlo,Hhi⟩,Elo,Ehi⟩ := c1_local_H_E_between (k:=k) (b:=b) hn
    have L : c1D G r v≤c1RowLocalH n k b*c1Sigma G r v ∧
        c1E G r v≤c1RowLocalE n k b*c1D G r v := by
      by_cases h : b=14
      · simpa only [c1RowLocalH,c1RowLocalE,h,if_true] using c1_row_basic_actual_ratios hG.isAcyclic hr hm v
      · have hb : (c1SupportNeighbors G v).card=b := by dsimp [b] at h ⊢; omega
        have K := c1_isolated_link_le_support_neighbors hG (by omega) v (b:=k) (fun w hw => by
          by_cases hS : w∈supportVertices G
          · exact hCaps w (Finset.mem_inter.mpr ⟨hw,hS⟩)
          · by_contra! h
            exact hS (c1_mem_support_iff_card_pos.mpr (by omega)))
        change _≤k*(c1SupportNeighbors G v).card at K
        rw [hb] at K
        simpa only [c1RowLocalH,c1RowLocalE,h,if_false] using
          c1_row_link_actual_ratios hG.isAcyclic hr hm v K
    have HP : 0<c1RowLocalH n k b := by
      by_contra! h
      have K : c1RowLocalH n k b=0 := le_antisymm h Hlo
      rw [K,zero_mul] at L
      exact (not_lt_of_ge L.1) (Δpos.trans_le (hD v hv))
    exact ⟨HP,c1_local_monotonicity hr (by omega) HP Hhi Elo Ehi,L⟩
  · intro k b hb hk
    have hk₁ : k-1≤2 := by rcases hk with h|⟨h,_⟩|⟨h,_⟩ <;> omega
    obtain ⟨⟨Hlo,Hhi⟩,Elo,Ehi⟩ := c1_local_H_E_between (k:=k) (b:=b) hn
    let H := c1RowLocalH n k b
    let E := c1RowLocalE n k b
    let B₀ := ((List.range (k-1)).map (fun i => (c1RowLeafArr n)[i]!)).sum
    let F₀ := (c1RowLeafArr n)[k-1]!
    have hB := c1Row_leaf_sum_le hr (show k-1≤3 by omega)
    have hF := c1Row_leaf_factor_le hr hk₁
    have Bnon := c1Row_leaf_sum_nonneg hn (show k-1≤3 by omega)
    have Fnon := c1Row_leaf_factor_nonneg hn hk₁
    have W : B₀*E≤1 := by
      have W₀ : B₀≤2 := hB.trans ((c1_leaf_factor_sum_le hr _).trans (by exact_mod_cast hk₁))
      have K := mul_le_mul W₀ Ehi Elo (by norm_num : (0:ℚ)≤2)
      linarith only [K]
    have Hin : 0≤1/H := div_nonneg (by norm_num) Hlo
    have g0 : 0≤c1Hit b := by
      unfold c1Hit c1Survive
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
    have V := c1RowReplay_C10 hReplay hj hj' q₀.1 q₀.2 hb hk
    have U := c1_C10_transfer_general Bnon hB Fnon hF g0 hpos.le hδ ht0
      (show 0≤1+1/H+B₀ by linarith only [Hin,Bnon]) (show 0≤1+1/H-B₀*E by linarith only [Hin,W]) V
    simpa only [c1LocalSupportTest,c1Hit,c1Survive,mul_assoc] using U

#print axioms c1_structure_of_replayed_row
#print axioms c1_delta_row_bounds
#print axioms c1_local_monotonicity

end HTTrees.Exterior
