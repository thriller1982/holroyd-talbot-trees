module

public import HTTrees.C1GridSupportSkip
public import HTTrees.C1LowIsolateConsequences
public import HTTrees.C1ActualRatios
public import HTTrees.C1C13Transfer
public import HTTrees.C1FiniteGraphBudget
public import HTTrees.C1AdjustmentBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1_normalized_low_ratio {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r : ℕ} (hr : 4≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) (v : V)
    (hI : (isolatedOn G (outsideClosed G Finset.univ v)).card≤2) :
    c1E G r v≤c1SupportRatio (r : ℚ)*c1D G r v := by
  have E := forest_C1_iso_two_support_cap hG (Finset.mem_univ v) hr hm hI
  have Q := (div_lt_iff₀ (c1_first_raw_pos hG hr hm v).2).mp E
  simpa only [c1D,c1E,mul_div_assoc] using
    div_le_div_of_nonneg_right Q.le (c1P_pos hG (by omega) hm).le

theorem tree_has_leafAt_of_card {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 2≤Fintype.card V) : ∃ y s, LeafAt G y s := by
  let inst : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let instAdj : DecidableRel G.Adj := Classical.decRel _
  obtain ⟨y,hy⟩ := hG.exists_vert_degree_one_of_nontrivial
  have hc : (G.neighborFinset y).card=1 := hy
  obtain ⟨s,hs⟩ := Finset.card_eq_one.mp hc
  refine ⟨y,s,?_,?_⟩
  · have H : s∈G.neighborFinset y := by rw [hs]; simp
    simpa using H
  · intro w hw
    have H : w∈G.neighborFinset y := by simpa using hw
    rwa [hs,Finset.mem_singleton] at H

set_option maxHeartbeats 1100000 in
/-- The arithmetic replay and actual tree budgets reduce C1 to its clipping-order condition. -/
theorem c1_of_replay_and_C15 {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    {r : ℕ} (hr : 5≤r) (hm : MinRankOn G Finset.univ (2*r))
    (ha : 29/100≤c1T G r) (hReplay : c1ScalarRowReplay (min r 160)=true)
    (hOrder : let Δ := c1Delta r (c1T G r)
      let R := c1SupportRatio (r : ℚ)
      let m := (c1T G r+(1-R)*Δ)/2
      let A (v : V) := max (c1D G r v) (c1E G r v/R)
      c1Q G r≤1-Δ →
      ∀ v j, (∑ u∈clipClosed G v,min (A u) m)<2*m →
       G.Adj v j → m≤A j → ∀ w, G.Adj j w → w≠v → min (A w) m<min (A v) m) :
    1-c1Delta r (c1T G r)<c1Q G r := by
  by_contra! hFail
  let n := min r 160
  let t := c1T G r
  let Δ := c1Delta r t
  let R := c1SupportRatio (r : ℚ)
  let I (v : V) := (isolatedOn G (outsideClosed G Finset.univ v)).card
  let C := (Finset.univ : Finset V).filter (fun v => 2<I v)
  have hAdm : IsAdmissible G Finset.univ (2*(r : ℤ)) := by
    intro s hs
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm s hs
  have hp := c1P_pos hG.isAcyclic (by omega) hAdm
  have hn : 3≤Fintype.card V := by
    obtain ⟨S,hS⟩ := exists_maximalIn G Finset.univ
    have H := hm S hS
    have K := Finset.card_le_univ S
    omega
  obtain ⟨hTwo,hNo,hOne⟩ := c1_structure_of_replayed_row hG hr hAdm ha hFail hReplay
  have hI : ∀ v, v∈supportVertices G ∨ (∃ w,LeafAt G v w) → I v≤2 :=
    c1_low_isolates_on_support_or_leaf hG hn hTwo hNo hOne
  have hE : ∀ v, I v≤2 → c1E G r v≤R*c1D G r v :=
    fun v => c1_normalized_low_ratio hG.isAcyclic (by omega) hAdm v
  have hD (v : V) (hv : v∈supportVertices G) : Δ≤c1D G r v := by
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hv
    have E := (c1Sigma_le_Q (by omega) hp y).trans hFail
    rw [c1_d_leaf_support hp hy]
    exact le_sub_comm.mp E
  have tMax := c1T_le_row_tmax hG hr hAdm
  have tRho : t≤c1Rho := tMax.trans (by unfold c1RowTMax; split; exact le_rfl; exact min_le_left _ _)
  obtain ⟨i,hi,hi',ht₀,ht₁⟩ := c1_interval_grid_cover ha tRho
  obtain ⟨hskip₁,hskip₂⟩ := c1_grid_no_skip_of_small_star hG hr hAdm ha hFail hi hi' ht₀ ht₁.le
  obtain ⟨δpos,hδ,_⟩ := c1_delta_row_bounds hr hi' ha ht₁.le
  obtain ⟨y,s,hy⟩ := tree_has_leafAt_of_card hG (by omega)
  have hs : s∈supportVertices G := mem_supportVertices.mpr ⟨y,hy⟩
  have hskip₃ := c1_actual_support_prevents_skip hG.isAcyclic hr hAdm hy
    (hI s (Or.inl hs)) (hδ.trans (hD s hs))
  obtain ⟨Rpos,Rlo,Rhi,Rhalf⟩ := c1RowR_bracket hr
  have HR : 0<R := Rpos.trans_le Rlo
  have RH : R≤1/2 := Rhi.trans Rhalf
  have T1 : t≤1 := tRho.trans (by norm_num [c1Rho])
  have W0 := c1RowW_nonneg n i
  have δ0 : 0≤Δ := (δpos.trans_le hδ).le
  have hC (v : V) (hv : v∈C) : 3≤I v := by
    have E := (Finset.mem_filter.mp hv).2
    omega
  have hNon (v : V) (hv : v∈C) (w : V) : ¬ LeafAt G v w :=
    fun hl => (by have H := hC v hv; omega : ¬ I v≤2) (hI v (Or.inr ⟨w,hl⟩))
  have hB (v : V) : (leavesAt G Finset.univ v).card≤2 := by
    by_cases h : v∈supportVertices G
    · exact hTwo v h
    · exact (Nat.eq_zero_of_not_pos (fun p => h (c1_mem_support_iff_card_pos.mpr p))).le.trans (by decide)
  have hIex := c1_core_isolate_excess_leaves hG (by omega) root C hNon hB
  have hMass := tree_c1_leaf_mass_budget hG hn (by omega) hAdm δ0 HR.le RH hTwo hD
    (fun s hs => hE s (hI s (Or.inl hs)))
  have hLow (v : V) (hv : v∉C) :
      max (c1D G r v) (c1E G r v/R)=c1D G r v := by
    apply max_eq_left
    apply (div_le_iff₀ HR).mpr
    rw [mul_comm]
    apply hE
    by_contra! h
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hHigh (v : V) (hv : v∈C) :
      max (c1D G r v) (c1E G r v/R)-c1D G r v≤ (c1RowW n i/r)*((I v-2 : ℕ) : ℚ) := by
    by_cases h : r<160
    · have hδ' : c1RowDeltaMin r i≤Δ := by simpa only [min_eq_left h.le] using hδ
      simpa only [n,min_eq_left h.le] using
        c1_finite_adjustment_pointwise hG hr h hAdm (by omega) hTwo (hNon v hv) (hC v hv) hδ' hFail
    · have hR : 160≤r := by omega
      have Δlo : 1795/10000≤Δ := c1Delta_tail_lower (by exact_mod_cast hR) tRho
      have K := c1_tail_core_D_cap hG (by omega) hR hAdm hTwo (hNon v hv) (hC v hv) Δlo hFail
      have F := c1_tail_adjustment_pointwise hG hR hAdm (276/1000) v (by norm_num) K (hC v hv) (by norm_num)
      simpa only [n,min_eq_right hR,c1RowW,ite_true] using F
  have C13 := c1RowReplay_C13 hReplay hi hi' hskip₁ hskip₂ hskip₃
  obtain ⟨hm0,hmass,C13'⟩ := c1_C13_transfer hr hi ht₀ ht₁.le δpos.le hδ C13
  exact c1_contradiction_from_adjustment_and_C15 hG root (by omega) hm hp HR
    (RH.trans (by norm_num)) hFail C W0 T1 hm0 hmass hIex hMass hLow hHigh C13' (hOrder hFail)

#print axioms c1_of_replay_and_C15

end HTTrees.Exterior
