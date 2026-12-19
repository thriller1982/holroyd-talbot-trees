module

public import HTTrees.C1ClipCenterGraph

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

set_option maxHeartbeats 1300000 in
theorem tree_c1_order_from_row {G : SimpleGraph V} (hG : G.IsTree)
    {r i : ℕ} (hr : 5≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hAdm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (hSize : 3≤Fintype.card V)
    (hTwo : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card≤2)
    (hNo : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card=2 → (c1SupportNeighbors G s).card=0)
    (hOne : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card=1 → (c1SupportNeighbors G s).card≤2)
    (tpos : 0<c1T G r) (ht₀ : c1RowBottom i≤c1T G r) (ht₁ : c1T G r≤c1RowTop i)
    (hd₀ : 0≤c1RowDeltaMin (min r 160) i)
    (hd : c1RowDeltaMin (min r 160) i≤c1Delta r (c1T G r))
    (hq : c1Q G r≤1-c1Delta r (c1T G r))
    (hRows : ∀ b<16, c1ClipStart (c1RowClasses (min r 160) i) b
       (c1RowDeltaMin (min r 160) i) (c1RowBottom i) (c1RowRHigh (min r 160))
       (c1RowMLow (min r 160) i) (c1RowMHigh (min r 160) i)=true) :
    let R := c1SupportRatio (r : ℚ)
    let m := (c1T G r+(1-R)*c1Delta r (c1T G r))/2
    let A (u : V) := max (c1D G r u) (c1E G r u/R)
    ∀ v j, (∑ u∈clipClosed G v,min (A u) m)<2*m →
       G.Adj v j → m≤A j → ∀ w, G.Adj j w → w≠v → min (A w) m<min (A v) m := by
  classical
  let n := min r 160
  let t := c1T G r
  let Δ := c1Delta r t
  let R := c1SupportRatio (r : ℚ)
  let m := (t+(1-R)*Δ)/2
  let d := c1RowDeltaMin n i
  let A (u : V) := max (c1D G r u) (c1E G r u/R)
  let B (u : V) := min (A u) m
  let cs := c1RowClasses n i
  let Rh := c1RowRHigh n
  let mlo := c1RowMLow n i
  let mhi := c1RowMHigh n i
  let bc (u : V) := c1GraphClipClass G u
  change ∀ v j, (∑ u∈clipClosed G v,B u)<2*m → G.Adj v j → m≤A j →
    ∀ w, G.Adj j w → w≠v → B w<B v
  intro v j hSum hvj hAj w hjw hwv
  by_contra! hV
  let J := bc j
  let x := A v
  let q := c1D G r j
  have P := c1P_pos hG.isAcyclic (by omega) hAdm
  have D0 (u : V) : 0≤c1D G r u := (c1_normalized_vertex_nonneg hG.isAcyclic (by omega) hAdm u).2.1
  obtain ⟨Rpos,Rlo,Rhi,Rhalf⟩ := c1RowR_bracket hr
  have RP : 0<R := Rpos.trans_le Rlo
  obtain ⟨hml,hmh⟩ := c1RowM_bracket hr ht₀ ht₁ hd₀ hd
  have q' : c1Q G r≤1-d := hq.trans (sub_le_sub_left hd 1)
  have δ0 : 0≤Δ := hd₀.trans hd
  have hmpos : 0<m := div_pos (add_pos_of_pos_of_nonneg tpos
    (mul_nonneg (by linarith only [Rhi,Rhalf]) δ0)) (by norm_num)
  obtain ⟨hBV,h16⟩ := c1_deficiency_C16 hG (by omega) hm P RP hmpos hvj hAj hSum
  change B v<m at hBV
  change t<B v+c1E G r j+R*(m-B v) at h16
  have bx : B v=x := min_eq_left (by
    by_contra! H
    exact (not_lt_of_ge (min_eq_right H.le).ge) hBV)
  rw [bx] at h16 hBV hV
  have hx0 : 0≤x := (D0 v).trans (le_max_left _ _)
  have hxH : x<mhi := hBV.trans_le hmh
  have hxW : x≤A w := hV.trans (min_le_left _ _)
  have hD (s : V) (hs : s∈supportVertices G) : d≤c1D G r s := by
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hs
    have E := (c1Sigma_le_Q (by omega) P y).trans q'
    rw [c1_d_leaf_support P hy]
    exact le_sub_comm.mp E
  have spec := c1_clip_class_spec hG hr hAdm hSize hTwo hNo hOne hD
  have Bspec (u : V) : (0≤cs[bc u]!.H ∧ cs[bc u]!.H≤1/2) ∧ (0≤cs[bc u]!.E ∧ cs[bc u]!.E≤1/2) ∧
      1≤cs[bc u]!.tau ∧ c1D G r u≤cs[bc u]!.H*c1Sigma G r u ∧
      c1E G r u≤cs[bc u]!.E*c1D G r u ∧ A u≤cs[bc u]!.tau*c1D G r u := spec u
  obtain ⟨⟨Hj,_⟩,⟨Ej,_⟩,Tj,Dj,Ejj,Aj⟩ := Bspec j
  have Jpos : 0<cs[J]!.tau := (by norm_num : (0:ℚ)<1).trans_le Tj
  have jNL (u : V) : ¬ LeafAt G j u := fun h =>
    hwv ((h.2 _ hjw).trans (h.2 _ hvj.symm).symm)
  have ALo : mlo≤A j := hml.trans hAj
  have Start : q≤c1ClipInitialUpper cs J d := by
    unfold c1ClipInitialUpper
    by_cases h : J=15
    · rw [if_pos h]
      have S : j∈supportVertices G := by
        rcases c1GraphClipClass_eq_support.mp h with k|⟨u,hu⟩
        · exact k
        · exact False.elim (jNL u hu)
      obtain ⟨y,u,hy,_,hju,huy⟩ := c1_clip_support_selector (mem_supportVertices.mp S) hvj.symm hjw hwv.symm
      simpa only [sub_zero, mul_one] using
        c1_support_center_neighbor_cap (by omega) hy hju huy P Hj Dj (X:=0) (D0 u)
    · rw [if_neg h]
      have hc : J<15 := lt_of_le_of_ne (c1GraphClipClass_le G j) h
      have K : J≤(c1SupportNeighbors G j).card :=
        (c1_clip_core_class_eq hc).trans_le (min_le_right _ _)
      exact Dj.trans (mul_le_mul_of_nonneg_left
        (c1_sigma_support_subset_bound hG (by omega) hAdm jNL K q') Hj)
  have Lower (U : ℚ) (hU : q≤U) : c1ClipRawLower cs J (c1RowBottom i) Rh mhi U≤x :=
    (c1_deficiency_lower_update RP.le Rhi (Rhalf.trans_lt (by norm_num)) Ej ht₀ hBV.le hmh hU Ejj h16).le
  have Cand (L : ℚ) (hL : L≤x) :
      ((c1ClipCandidates cs J d mlo L).isEmpty && !(J == 15) && (J == 0 || decide (mhi≤d)))=false := by
    by_cases js : J=15
    · simp [js]
    · have jc : J<15 := lt_of_le_of_ne (c1GraphClipClass_le G j) js
      by_cases h : J=0 ∨ mhi≤d
      · have hv : bc v<15 := by
          apply lt_of_le_of_ne (c1GraphClipClass_le G v)
          intro H
          rcases h with h|h
          · have HH := c1_clip_core_support_pos jc hvj.symm H
            exact False.elim ((Nat.ne_of_gt HH) h)
          · have vs := (Finset.mem_inter.mp (c1_clip_core_neighbor_support jc hvj.symm H)).2
            exact (not_lt_of_ge (h.trans ((hD v vs).trans (le_max_left _ _)))) hxH
        obtain ⟨⟨H,_⟩,_,T,D,_,F⟩ := Bspec v
        have K := c1_clip_graph_keep_candidate hG (by omega) hAdm hv hvj.symm hD H
            ((by norm_num : (0:ℚ)≤1).trans T) Jpos (ALo.trans Aj) D F hL
        change bc v∈c1ClipCandidates cs J d mlo L at K
        have L' : (c1ClipCandidates cs J d mlo L).isEmpty=false := by
          cases E : c1ClipCandidates cs J d mlo L with
          | nil => rw [E] at K; exact False.elim (List.not_mem_nil K)
          | cons u us => rfl
        simp [L']
      · have E : (J == 0 || decide (mhi≤d))=false := by
          apply Bool.eq_false_iff.mpr
          intro H
          exact h (by simpa [beq_iff_eq] using H)
        simp [E]
  have Upper (L : ℚ) (hL : L≤x) : q≤c1ClipRawUpper cs J d mlo L (decide (mhi≤d)) :=
    c1_clip_center_upper_graph hG hr hAdm hvj.symm hjw hwv.symm q' hD hTwo hNo hOne hD hSize
      ALo hL (hL.trans hxW) hxH
  have F := c1_clip_replay_no_feasible hx0 hxH Jpos.le ALo Aj Start Lower Cand Upper
  have Jlt : J<16 := (c1GraphClipClass_le G j).trans_lt (by decide)
  rw [hRows J Jlt] at F
  contradiction

set_option maxHeartbeats 1300000 in
/-- C1 for a finite tree, conditional only on the exact certificate for its scalar row. -/
theorem tree_C1_of_certified_row {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    {r : ℕ} (hr : 5≤r) (hm : MinRankOn G Finset.univ (2*r))
    (ha : 29/100≤c1T G r) (hReplay : c1ScalarRowReplay (min r 160)=true) :
    1-c1Delta r (c1T G r)<c1Q G r := by
  refine c1_of_replay_and_C15 hG root hr hm ha hReplay ?_
  dsimp only
  intro hFail
  have hAdm : IsAdmissible G Finset.univ (2*(r : ℤ)) := by
    intro s hs
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm s hs
  have hSiz : 3≤Fintype.card V := by
    obtain ⟨S,hS⟩ := exists_maximalIn G Finset.univ
    have H := hm S hS
    have K := Finset.card_le_univ S
    omega
  have hp := c1P_pos hG.isAcyclic (by omega) hAdm
  obtain ⟨hTwo,hNo,hOne⟩ := c1_structure_of_replayed_row hG hr hAdm ha hFail hReplay
  have tMax := c1T_le_row_tmax hG hr hAdm
  have tRho : c1T G r≤c1Rho := tMax.trans (by unfold c1RowTMax; split; exact le_rfl; exact min_le_left _ _)
  obtain ⟨i,hi,hi',ht₀,ht₁⟩ := c1_interval_grid_cover ha tRho
  obtain ⟨s₁,s₂⟩ := c1_grid_no_skip_of_small_star hG hr hAdm ha hFail hi hi' ht₀ ht₁.le
  obtain ⟨δpos,hδ,_⟩ := c1_delta_row_bounds hr hi' ha ht₁.le
  obtain ⟨y,s,hy⟩ := tree_has_leafAt_of_card hG (by omega)
  have ss : s∈supportVertices G := mem_supportVertices.mpr ⟨y,hy⟩
  have S : c1Delta r (c1T G r)≤c1D G r s := by
    have E := (c1Sigma_le_Q (by omega) hp y).trans hFail
    rw [c1_d_leaf_support hp hy]
    exact le_sub_comm.mp E
  have hI := c1_low_isolates_on_support_or_leaf hG hSiz hTwo hNo hOne s (Or.inl ss)
  have s₃ := c1_actual_support_prevents_skip hG.isAcyclic hr hAdm hy hI (hδ.trans S)
  have tp : 0<c1T G r := (by norm_num : (0:ℚ)<29/100).trans_le ha
  exact tree_c1_order_from_row hG hr hm hAdm hSiz hTwo hNo hOne tp ht₀ ht₁.le δpos.le hδ hFail
    (fun b hb => c1RowReplay_C15 hReplay hi hi' s₁ s₂ s₃ hb)

#print axioms tree_C1_of_certified_row
#print axioms tree_c1_order_from_row

end HTTrees.Exterior
