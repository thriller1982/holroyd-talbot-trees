module

public import HTTrees.C1ClipCandidatesGraph

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1_clip_core_neighbor_support {G : SimpleGraph V} {j u : V}
    (hj : c1GraphClipClass G j<15) (hju : G.Adj j u) (hu : c1GraphClipClass G u=15) :
    u∈c1SupportNeighbors G j := by
  refine Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr hju,?_⟩
  rcases c1GraphClipClass_eq_support.mp hu with hs|⟨w,hw⟩
  · exact hs
  · have E := hw.2 j hju.symm
    subst w
    exact False.elim (c1_clip_core_not_support hj (mem_supportVertices.mpr ⟨u,hw⟩))

theorem c1_clip_core_support_pos {G : SimpleGraph V} {j u : V}
    (hj : c1GraphClipClass G j<15) (hju : G.Adj j u) (hu : c1GraphClipClass G u=15) :
    0<c1GraphClipClass G j := by
  rw [c1_clip_core_class_eq hj]
  exact lt_min (by decide) (Finset.card_pos.mpr ⟨u,c1_clip_core_neighbor_support hj hju hu⟩)

theorem c1_clip_support_selector {G : SimpleGraph V} {j v w : V}
    (hy : ∃ y, LeafAt G y j) (hjv : G.Adj j v) (hjw : G.Adj j w) (hvw : v≠w) :
    ∃ y u, LeafAt G y j ∧ (u=v ∨ u=w) ∧ G.Adj j u ∧ u≠y := by
  obtain ⟨y,hY⟩ := hy
  by_cases h : v=y
  · exact ⟨y,w,hY,Or.inr rfl,hjw,fun e => hvw (h.trans e.symm)⟩
  · exact ⟨y,v,hY,Or.inl rfl,hjv,h⟩

set_option maxHeartbeats 1200000 in
theorem c1_clip_center_upper_graph {G : SimpleGraph V} (hG : G.IsTree)
    {r i : ℕ} (hr : 5≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    {j v w : V} (hjv : G.Adj j v) (hjw : G.Adj j w) (hvw : v≠w)
    {d mlo mhi L : ℚ} (hq : c1Q G r≤1-d)
    (hd : ∀ s∈supportVertices G,d≤c1D G r s)
    (hTwo : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card≤2)
    (hNo : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card=2 → (c1SupportNeighbors G s).card=0)
    (hOne : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card=1 → (c1SupportNeighbors G s).card≤2)
    (hdrow : ∀ s∈supportVertices G,c1RowDeltaMin (min r 160) i≤c1D G r s)
    (hSize : 3≤Fintype.card V) :
    let R := c1SupportRatio (r : ℚ)
    let A (u : V) := max (c1D G r u) (c1E G r u/R)
    let cs := c1RowClasses (min r 160) i
    let J := c1GraphClipClass G j
    mlo≤A j → L≤A v → L≤A w → A v<mhi →
    c1D G r j≤c1ClipRawUpper cs J d mlo L (decide (mhi≤d)) := by
  classical
  let R := c1SupportRatio (r : ℚ)
  let A (u : V) := max (c1D G r u) (c1E G r u/R)
  let cs := c1RowClasses (min r 160) i
  let Bc (u : V) := c1GraphClipClass G u
  let J := Bc j
  let cand := c1ClipCandidates cs J d mlo L
  let B := cand.foldl (fun a z => max a cs[z]!.tau) 1
  let X := L/B
  let C := cand.foldl (fun a z => max a cs[z]!.E) (if 0<J then cs[15]!.E else 0)
  change mlo≤A j → L≤A v → L≤A w → A v<mhi → _
  intro hAj hLv hLw hMv
  have P := c1P_pos hG.isAcyclic (by omega) hm
  have Spec := c1_clip_class_spec hG hr hm hSize hTwo hNo hOne hdrow
  have Vspec (u : V) : (0≤cs[Bc u]!.H ∧ cs[Bc u]!.H≤1/2) ∧
      (0≤cs[Bc u]!.E ∧ cs[Bc u]!.E≤1/2) ∧ 1≤cs[Bc u]!.tau ∧
      c1D G r u≤cs[Bc u]!.H*c1Sigma G r u ∧ c1E G r u≤cs[Bc u]!.E*c1D G r u ∧
      A u≤cs[Bc u]!.tau*c1D G r u := Spec u
  have D0 (u : V) : 0≤c1D G r u := (c1_normalized_vertex_nonneg hG.isAcyclic (by omega) hm u).2.1
  obtain ⟨⟨Hj,_⟩,_,Tj,Dj,_,Aj⟩ := Vspec j
  have Tjpos : 0<cs[J]!.tau := (by norm_num : (0:ℚ)<1).trans_le Tj
  have Hkeep (u : V) (hu : Bc u<15) (hju : G.Adj j u) (hLu : L≤A u) : Bc u∈cand := by
    obtain ⟨⟨H,_⟩,_,τ,D,_,F⟩ := Vspec u
    exact c1_clip_graph_keep_candidate hG (by omega) hm hu hju hd H
      ((by norm_num : (0:ℚ)≤1).trans τ) Tjpos (hAj.trans Aj) D F hLu
  have Sτ : cs[15]!.tau=1 := by rw [show cs[15]! = c1RowSupportCase (min r 160) from c1RowClasses_support _ _]; rfl
  have B1 : 1≤B := c1_foldl_max_init 1 cand _
  have Bpos : 0<B := (by norm_num : (0:ℚ)<1).trans_le B1
  have XD (u : V) (hju : G.Adj j u) (hLu : L≤A u) : X≤c1D G r u := by
    have H : cs[Bc u]!.tau≤B := by
      by_cases h : Bc u<15
      · exact c1_foldl_max_mem 1 cand _ (Hkeep u h hju hLu)
      · have E : Bc u=15 := le_antisymm (c1GraphClipClass_le G u) (by omega)
        rw [E,Sτ]
        exact B1
    exact (div_le_iff₀ Bpos).mpr (hLu.trans ((Vspec u).2.2.2.2.2.trans (by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right H (D0 u))))
  have Xv := XD v hjv hLv
  have Xw := XD w hjw hLw
  have jNL (u : V) : ¬ LeafAt G j u := by
    intro hy
    exact hvw ((hy.2 _ hjv).trans (hy.2 _ hjw).symm)
  by_cases js : J=15
  · have S : j∈supportVertices G := by
      rcases c1GraphClipClass_eq_support.mp js with hs|⟨z,hz⟩
      · exact hs
      · exact False.elim (jNL z hz)
    obtain ⟨y,u,hy,hu,hju,huy⟩ := c1_clip_support_selector (mem_supportVertices.mp S) hjv hjw hvw
    have Q : X≤c1D G r u := by rcases hu with rfl|rfl; exact Xv; exact Xw
    unfold c1ClipRawUpper
    change c1D G r j≤(if (J==15) then cs[J]!.H*(1-X)/(1+cs[J]!.H) else _)
    rw [if_pos (by simp [js])]
    exact c1_support_center_neighbor_cap (by omega) hy hju huy P Hj Dj Q
  · have jcore : J<15 := lt_of_le_of_ne (c1GraphClipClass_le G j) js
    have jCount : J≤(c1SupportNeighbors G j).card := (c1_clip_core_class_eq jcore).trans_le (min_le_right _ _)
    have Ccap : C≤1/2 := by
      apply c1_foldl_max_upper
      · split
        · rw [show cs[15]! = c1RowSupportCase (min r 160) from c1RowClasses_support _ _]
          exact (min_le_left _ _).trans (c1ReplayRoot_between _ _ _).2
        · norm_num
      · intro b hb
        have hb' := List.mem_range.mp (List.mem_filter.mp hb).1
        rw [show cs[b]! = c1RowCase (min r 160) i b from c1RowClasses_core _ _ hb']
        change c1RowLocalE _ _ b≤1/2
        unfold c1RowLocalE
        split
        · exact (c1RowBasic_bounds (le_min hr (by decide))).2.2
        · exact (c1ReplayRoot_between _ _ _).2
    have Cv : cs[Bc v]!.E≤C := by
      by_cases hv : Bc v<15
      · exact c1_foldl_max_mem _ cand _ (Hkeep v hv hjv hLv)
      · have E : Bc v=15 := le_antisymm (c1GraphClipClass_le G v) (by omega)
        have K := c1_clip_core_support_pos jcore hjv E
        rw [E]
        exact (show cs[15]!.E=(if 0<J then cs[15]!.E else 0) by rw [if_pos K]).le.trans (c1_foldl_max_init _ cand _)
    have S₂ := c1_center_two_neighbor_cap (Ccap.trans (by norm_num)) Xv Xw
      ((Vspec v).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right Cv (D0 v)))
      (c1_normalized_two_neighbor_loss hG (by omega) hm hjv hjw hvw)
    have vCore (h : mhi≤d ∨ J=0) : Bc v<15 := by
      apply lt_of_le_of_ne (c1GraphClipClass_le G v)
      intro K
      rcases h with h|h
      · have vs := (Finset.mem_inter.mp (c1_clip_core_neighbor_support jcore hjv K)).2
        exact (not_lt_of_ge (h.trans ((hd v vs).trans (le_max_left _ _)))) hMv
      · have W := c1_clip_core_support_pos jcore hjv K
        exact False.elim ((Nat.ne_of_gt W) h)
    have S₁ : c1Sigma G r j≤1-(c1Hit J*d+(if (decide (mhi≤d) || J==0) then c1Survive J*X else 0)) := by
      by_cases h : mhi≤d ∨ J=0
      · have z : v∉c1SupportNeighbors G j := fun hv => c1_clip_core_not_support (vCore h) (Finset.mem_inter.mp hv).2
        have H : J≤((c1SupportNeighbors G j).erase v).card := by rwa [Finset.erase_eq_of_notMem z]
        have W := c1_support_plus_subset hG (by omega) hm jNL hjv H hd
        have K := mul_le_mul_of_nonneg_left Xv (show 0≤c1Survive J by unfold c1Survive; positivity)
        rw [if_pos (by simpa only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] using h)]
        linarith only [W,K]
      · have W := c1_sigma_support_subset_bound hG (by omega) hm jNL jCount hq
        rw [if_neg (by simpa only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] using h),add_zero]
        exact W
    have S₃ : 0<J → c1Sigma G r j≤1-(d+2*X/3) := by
      intro Jpos
      obtain ⟨s,hs⟩ := Finset.card_pos.mp (Jpos.trans_le jCount)
      have HS := Finset.mem_inter.mp hs
      have hS (z : V) (hz : z∈({s} : Finset V)) :
          G.Adj j z ∧ (∃ y,LeafAt G y z ∧ y≠j) ∧ d≤c1D G r z := by
        have hz' := Finset.mem_singleton.mp hz
        subst z
        obtain ⟨y,hy⟩ := mem_supportVertices.mp HS.2
        exact ⟨mem_fractionalNeighbors.mp HS.1,⟨y,hy,fun h => jNL _ (h ▸ hy)⟩,hd s HS.2⟩
      obtain ⟨u,hu,hju,hus⟩ : ∃ u, (u=v ∨ u=w) ∧ G.Adj j u ∧ u≠s := by
        by_cases H : v=s
        · exact ⟨w,Or.inr rfl,hjw,fun e => hvw (H.trans e.symm)⟩
        · exact ⟨v,Or.inl rfl,hjv,H⟩
      have Q : X≤c1D G r u := by rcases hu with rfl|rfl; exact Xv; exact Xw
      have W := c1_normalized_support_plus_hit hG (by omega) hm P {s} hju
        (by simpa using hus) hS
      norm_num at W
      linarith only [Q,W]
    unfold c1ClipRawUpper
    rw [if_neg (by simpa only [beq_iff_eq] using js)]
    apply Dj.trans
    apply mul_le_mul_of_nonneg_left _ Hj
    change c1Sigma G r j≤1-(if 0<J then max (max _ ((2-C)*X)) (d+2*X/3) else max _ ((2-C)*X))
    split
    · rename_i h
      apply le_sub_comm.mp
      exact max_le (max_le (le_sub_comm.mp S₁) (le_sub_comm.mp S₂)) (le_sub_comm.mp (S₃ h))
    · apply le_sub_comm.mp
      exact max_le (le_sub_comm.mp S₁) (le_sub_comm.mp S₂)

#print axioms c1_clip_center_upper_graph

end HTTrees.Exterior
