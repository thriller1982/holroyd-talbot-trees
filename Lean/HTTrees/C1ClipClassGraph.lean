module

public import HTTrees.C1ClipRow
public import HTTrees.C1RowReduction
public import HTTrees.C1CenterBounds

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1_clip_real_mult {G : SimpleGraph V} (hG : G.IsTree)
    {r i : ℕ} (hr : 5≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (hn : 2≤Fintype.card V)
    (hTwo : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card≤2)
    (hNo : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card=2 → (c1SupportNeighbors G s).card=0)
    (hd : ∀ s∈supportVertices G,c1RowDeltaMin (min r 160) i≤c1D G r s)
    (s : V) :
    (leavesAt G Finset.univ s).card≤c1RowMult (min r 160) i := by
  let n := min r 160
  let d := c1RowDeltaMin n i
  let H := c1ReplayRoot n 1 0
  by_cases hs : s∈supportVertices G
  · have hb := hTwo s hs
    by_cases h : 1<d*(2+1/H)
    · change _≤ if 1<d*(2+1/H) then 1 else 2
      rw [if_pos h]
      by_contra! hC
      have hB : (leavesAt G Finset.univ s).card=2 := by omega
      have hC₀ := hNo s hs hB
      have hI : (isolatedOn G (outsideClosed G Finset.univ s)).card≤0 := by
        have L := c1_isolated_link_le_support_neighbors hG hn s (b:=2) (fun w _ => by
          by_cases h : w∈supportVertices G
          · exact hTwo w h
          · exact (Nat.eq_zero_of_not_pos (fun p => h (c1_mem_support_iff_card_pos.mpr p))).le.trans (by decide))
        change _≤2*(c1SupportNeighbors G s).card at L
        simpa [hC₀] using L
      obtain ⟨y,hy,z,hz,hne⟩ := Finset.one_lt_card.mp (show 1<(leavesAt G Finset.univ s).card by omega)
      have leaf (w : V) (hw : w∈leavesAt G Finset.univ s) : LeafAt G w s := by
        obtain ⟨_,hAdj,hOnly⟩ := mem_leavesAt.mp hw
        exact ⟨hAdj,fun v hv => hOnly v (Finset.mem_univ _) hv⟩
      have hY := leaf y hy
      have hZ := leaf z hz
      have P := c1P_pos hG.isAcyclic (by omega) hm
      have S : 0≤c1Sigma G r s := (c1_normalized_vertex_nonneg hG.isAcyclic (by omega) hm s).1
      have D : 0<c1D G r s := div_pos (c1_first_raw_pos hG.isAcyclic (by omega) hm s).2 P
      have E : c1D G r s≤H*c1Sigma G r s := (c1_row_link_actual_ratios hG.isAcyclic hr hm s hI).1
      have Hpos : 0<H := by
        by_contra! T
        exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg T S).trans' E)) D
      have DZ := (le_max_left (c1D G r s) _).trans (c1_d_of_leaf_bounds hG.isAcyclic (by omega) hm P hZ)
      have Q := c1_support_center_neighbor_cap (by omega) hY hZ.1.symm hne.symm P Hpos.le E DZ
      have W := (le_div_iff₀ (by linarith : 0<1+H)).mp Q
      have W' : c1D G r s*(2+1/H)≤1 := by
        have A : 0<c1D G r s := D
        have K := (div_mul_cancel₀ (1:ℚ) Hpos.ne')
        apply le_of_mul_le_mul_right _ Hpos
        calc
          c1D G r s*(2+1/H)*H = c1D G r s*(1+H)+H*c1D G r s := by
            rw [mul_assoc,add_mul,K]
            ring
          _ ≤ 1*H := by linarith only [W]
      have N := div_nonneg (by norm_num : (0:ℚ)≤1) Hpos.le
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right (hd s hs) (by linarith only [N])).trans W')) h
    · change _≤ if 1<d*(2+1/H) then 1 else 2
      rwa [if_neg h]
  · have E : (leavesAt G Finset.univ s).card=0 :=
      Nat.eq_zero_of_not_pos (fun p => hs (c1_mem_support_iff_card_pos.mpr p))
    rw [E]
    exact Nat.zero_le _

noncomputable def c1GraphClipClass (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact if v∈supportVertices G ∨ (∃ w,LeafAt G v w) then 15 else min 14 (c1SupportNeighbors G v).card

theorem c1GraphClipClass_le (G : SimpleGraph V) (v : V) : c1GraphClipClass G v≤15 := by
  unfold c1GraphClipClass
  split
  · exact le_rfl
  · exact (min_le_left _ _).trans (by decide)

theorem c1GraphClipClass_eq_support {G : SimpleGraph V} {v : V} :
    c1GraphClipClass G v=15 ↔ v∈supportVertices G ∨ ∃ w,LeafAt G v w := by
  unfold c1GraphClipClass
  split
  · rename_i h
    exact iff_of_true rfl h
  · rename_i h
    have E := min_le_left 14 (c1SupportNeighbors G v).card
    exact iff_of_false (by omega) h

theorem c1_clip_class_spec {G : SimpleGraph V} (hG : G.IsTree)
    {r i : ℕ} (hr : 5≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (hn : 3≤Fintype.card V)
    (hTwo : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card≤2)
    (hNo : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card=2 → (c1SupportNeighbors G s).card=0)
    (hOne : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card=1 → (c1SupportNeighbors G s).card≤2)
    (hd : ∀ s∈supportVertices G,c1RowDeltaMin (min r 160) i≤c1D G r s)
    (v : V) :
    let cs := c1RowClasses (min r 160) i
    let J := cs[c1GraphClipClass G v]!
    let R := c1SupportRatio (r : ℚ)
    (0≤J.H ∧ J.H≤1/2) ∧ (0≤J.E ∧ J.E≤1/2) ∧ 1≤J.tau ∧
    c1D G r v≤J.H*c1Sigma G r v ∧ c1E G r v≤J.E*c1D G r v ∧
    max (c1D G r v) (c1E G r v/R)≤J.tau*c1D G r v := by
  classical
  let n := min r 160
  let R := c1SupportRatio (r : ℚ)
  let m := c1RowMult n i
  have hn' : 5≤n := le_min hr (by decide)
  obtain ⟨Rpos,Rlo,Rhi,Rhalf⟩ := c1RowR_bracket hr
  have RP : 0<R := Rpos.trans_le Rlo
  have d0 := (c1_normalized_vertex_nonneg hG.isAcyclic (by omega) hm v).2.1
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ 
  by_cases hv : v∈supportVertices G ∨ ∃ w,LeafAt G v w
  · have B := c1GraphClipClass_eq_support.mpr hv
    have I := c1_low_isolates_on_support_or_leaf hG hn hTwo hNo hOne v hv
    have L := c1_row_link_actual_ratios hG.isAcyclic hr hm v I
    have K := c1_normalized_low_ratio hG.isAcyclic (by omega) hm v I
    have E₀ := c1ReplayRoot_between n 2 2
    have H₀ := c1ReplayRoot_between n 1 2
    have ρ : 0≤c1RowRHigh n := (RP.trans_le Rhi).le
    have E : c1E G r v≤min (c1ReplayRoot n 2 2) (c1RowRHigh n)*c1D G r v := by
      rcases le_total (c1ReplayRoot n 2 2) (c1RowRHigh n) with H|H
      · rw [min_eq_left H]
        exact L.2
      · rw [min_eq_right H]
        exact K.trans (mul_le_mul_of_nonneg_right Rhi d0)
    rw [B,c1RowClasses_support]
    exact ⟨H₀,⟨le_min E₀.1 ρ,(min_le_left _ _).trans E₀.2⟩,le_rfl,L.1,E,by
      change max (c1D G r v) (c1E G r v/R)≤1*c1D G r v
      rw [one_mul]
      exact max_le le_rfl ((div_le_iff₀ RP).mpr (by simpa only [mul_comm] using K))⟩
  · have B : c1GraphClipClass G v=min 14 (c1SupportNeighbors G v).card := by
      unfold c1GraphClipClass
      exact if_neg hv
    let b := min 14 (c1SupportNeighbors G v).card
    have b15 : b<15 := (min_le_left _ _).trans_lt (by decide)
    have hBounds : (0≤c1RowLocalH n m b ∧ c1RowLocalH n m b≤1/2) ∧
        (0≤c1RowLocalE n m b ∧ c1RowLocalE n m b≤1/2) := by
      by_cases h : b=14
      · simpa only [c1RowLocalH,c1RowLocalE,h,ite_true] using
          And.intro ⟨(c1RowBasic_bounds hn').1.1.le,(c1RowBasic_bounds hn').1.2⟩ (c1RowBasic_bounds hn').2
      · simpa only [c1RowLocalH,c1RowLocalE,h,ite_false] using
          And.intro (c1ReplayRoot_between n 1 (m*b)) (c1ReplayRoot_between n 2 (m*b))
    have L : c1D G r v≤c1RowLocalH n m b*c1Sigma G r v ∧ c1E G r v≤c1RowLocalE n m b*c1D G r v := by
      by_cases h : b=14
      · simpa only [c1RowLocalH,c1RowLocalE,h,ite_true] using c1_row_basic_actual_ratios hG.isAcyclic hr hm v
      · have hb : b=(c1SupportNeighbors G v).card := by
          unfold b at *
          omega
        have I := c1_isolated_link_le_support_neighbors hG (by omega) v
          (b:=m) (fun w _ => c1_clip_real_mult hG hr hm (by omega) hTwo hNo hd w)
        change _≤m*(c1SupportNeighbors G v).card at I
        rw [← hb] at I
        simpa only [c1RowLocalH,c1RowLocalE,h,ite_false] using c1_row_link_actual_ratios hG.isAcyclic hr hm v I
    have QT : c1RowLocalE n m b/R≤max 1 (c1RowLocalE n m b/c1RowRLow n) :=
      (div_le_div_of_nonneg_left hBounds.2.1 Rpos Rlo).trans (le_max_right _ _)
    change c1GraphClipClass G v=b at B
    rw [B,c1RowClasses_core n i b15]
    exact ⟨hBounds.1,hBounds.2,le_max_left _ _,L.1,L.2,
      c1_adjusted_le_tau d0 RP L.2 (le_max_left _ _) QT⟩

#print axioms c1_clip_real_mult
#print axioms c1_clip_class_spec

end HTTrees.Exterior
