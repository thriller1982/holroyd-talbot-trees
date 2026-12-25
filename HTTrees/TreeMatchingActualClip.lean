module

public import HTTrees.TreeMatchingSecondClip

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

noncomputable def matchingTerminalCount (G : SimpleGraph V) (v : V) : ℕ :=
  (fractionalNeighbors G v∩matchingTerminalSupports G).card

noncomputable def matchingReserved (G : SimpleGraph V) (r : ℕ) (δ : ℚ) (v : V) : ℚ :=
  min ((matchingTerminalCount G v : ℚ)*matchingG (c1T G r))
    (max (matchingAdjusted G r v-c1E G r v-(1-templateR)*δ) 0)

noncomputable def matchingUnreserved (G : SimpleGraph V) (r : ℕ) (δ : ℚ) (v : V) : ℚ :=
  matchingAdjusted G r v-matchingReserved G r δ v

theorem matching_terminal_count_le (v : V) :
    matchingTerminalCount G v≤(c1SupportNeighbors G v).card := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨wv,wt⟩ := Finset.mem_inter.mp hw
  exact Finset.mem_inter.mpr ⟨wv,(Finset.mem_filter.mp wt).1⟩

theorem matching_noncore_neighbors (v w : V) (hv : v∈matchingCore G) (a : G.Adj v w) :
    w∉matchingCore G ↔ w∈supportVertices G := by
  rw [matching_core_mem,not_and_or,not_not,not_not]
  refine ⟨?_,Or.inl⟩
  rintro (H|L)
  · exact H
  · obtain ⟨s,hs⟩ := matching_leaves_mem.mp L
    have H := hs.2 v a.symm
    subst s
    exact ((matching_core_mem.mp hv).1 (mem_supportVertices.mpr ⟨w,hs⟩)).elim

theorem matching_actual_second_clip (hG : G.IsTree) (hn : 3≤Fintype.card V)
    (root : V) {r : ℕ} (hr : 62≤r) (hm : MinRankOn G Finset.univ (2*r))
    {δ : ℚ} (hδ : (17745/100000:ℚ)<δ) (hδ' : δ≤matchingDeltaStar (c1T G r))
    (hQ : c1Q G r≤1-δ)
    (ht : (372/1000:ℚ)≤c1T G r) (ht' : c1T G r≤templateR)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3) :
    (2*r:ℚ)*matchingB (c1T G r) δ≤
      ((Finset.univ \ matchingCore G).card:ℚ)*(matchingB (c1T G r) δ/2)+
      ∑ v∈matchingCore G,matchingUnreserved G r δ v := by
  classical
  have ha : IsAdmissible G Finset.univ (2*(r:ℤ)) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  let t := c1T G r
  let g := matchingG t
  let d := c1D G r
  let e := c1E G r
  let W := matchingUnreserved G r δ
  obtain ⟨g0,g1,_,_,_,_,_⟩ := matching_second_weight_scalar ht ht' hδ hδ'
  have gn : 0≤g := by linarith only [g0]
  have dp : 0≤δ := by linarith only [hδ]
  have P := c1P_pos hG.isAcyclic (by omega : 0<r) ha
  have d0 (v : V) : 0≤d v :=
    div_nonneg (vertexMomentL_coeffNN hG.isAcyclic (Finset.mem_univ v) (by omega) ha coeffNN_X) P.le
  have e0 (v : V) : 0≤e v :=
    div_nonneg (vertexMomentL_coeffNN hG.isAcyclic (Finset.mem_univ v) (by omega) ha (coeffNN_X.mul coeffNN_X)) P.le
  have Wf (v : V) := matching_reservation_preserves_floor (d0 v) (e0 v)
    (le_max_left (d v) (e v/templateR)) (le_max_right (d v) (e v/templateR)) dp
    (show (0:ℚ)≤matchingTerminalCount G v by positivity) gn
  have Out (v : V) (hv : v∉matchingCore G) : ∃ w∉matchingCore G,G.Adj v w := by
    rw [matching_core_mem,not_and_or,not_not,not_not] at hv
    rcases hv with s|L
    · obtain ⟨w,hw⟩ := mem_supportVertices.mp s
      exact ⟨w,fun Q => (matching_core_mem.mp Q).2 (matching_leaves_mem.mpr ⟨v,hw⟩),hw.1.symm⟩
    · obtain ⟨w,hw⟩ := matching_leaves_mem.mp L
      exact ⟨w,fun Q => (matching_core_mem.mp Q).1 (mem_supportVertices.mpr ⟨v,hw⟩),hw.1⟩
  have D (v : V) : δ≤∑ w∈fractionalNeighbors G v,d w := by
    have u := (c1Sigma_le_Q (by omega) P v).trans hQ
    have L := (c1_normalized_C5 hG (by omega) hm P v).1
    linarith only [u,L]
  have E (v : V) : t≤d v+∑ w∈fractionalNeighbors G v,e w := by
    have L := (c1_normalized_C5 hG (by omega) hm P v).2
    linarith only [L]
  have S (s : V) (hs : s∈supportVertices G) : d s+e s≤t ∧ e s≤templateR*d s := by
    obtain ⟨y,hy⟩ := mem_supportVertices.mp hs
    have I := matching_low_isolates_on_support_or_leaf hG (b:=3) hn (fun w _=>hTwo w)
      hNo (by decide) (fun w hw _=>hDeg w hw) s (Or.inl hs)
    have I9 : matchingLinkIsolates G s≤9 := I.trans (by decide)
    have R := matching_weights_ratio_bound hG.isAcyclic hr ha I9 (j:=2) (i:=9) (x:=templateR)
      (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
    exact ⟨matching_leaf_support_sum hG (by omega) ha hy,(show e s<templateR*d s from R).le⟩
  have M (v : V) (hv : v∈matchingCore G) : e v≤t-matchingB t δ/2 :=
    (matching_second_core_weights hG hn hr ha hδ hδ' hQ ht ht' hTwo hNo hDeg hv).1
  have W0 (v : V) (_ : v∈matchingCore G) (hv : (fractionalNeighbors G v∩supportVertices G).card=0) :
      d v≤W v := by
    have H := matching_terminal_count_le (G:=G) v
    change matchingTerminalCount G v≤(fractionalNeighbors G v∩supportVertices G).card at H
    rw [hv] at H
    have J : matchingTerminalCount G v=0 := by omega
    unfold W matchingUnreserved matchingReserved
    rw [J,Nat.cast_zero,zero_mul,min_eq_left (le_max_right _ _),sub_zero]
    exact le_max_left _ _
  have W1 (v : V) (_ : v∈matchingCore G) (hv : (fractionalNeighbors G v∩supportVertices G).card=1) :
      d v-g≤W v := by
    have H := matching_terminal_count_le (G:=G) v
    change matchingTerminalCount G v≤(fractionalNeighbors G v∩supportVertices G).card at H
    rw [hv] at H
    have J : (matchingTerminalCount G v:ℚ)≤1 := by exact_mod_cast H
    have S := (Wf v).2.2
    have K := mul_le_mul_of_nonneg_right J gn
    have L : d v≤matchingAdjusted G r v := le_max_left _ _
    change matchingReserved G r δ v≤(matchingTerminalCount G v:ℚ)*g at S
    unfold W matchingUnreserved
    linarith only [S,K,L]
  have Q := matching_second_core_clipping hG root hm (matchingCore G) (supportVertices G) d e W
    (show 0<t by linarith only [ht]) dp gn g1 d0 e0 (fun v _ => (Wf v).1)
    Out (fun v hv w a => matching_noncore_neighbors v w hv a) (fun v _=>D v) (fun v _=>E v) S M W0 W1
  simpa only [Nat.cast_mul,Nat.cast_ofNat,t,W] using Q

#print axioms matching_actual_second_clip

end HTTrees.Exterior
