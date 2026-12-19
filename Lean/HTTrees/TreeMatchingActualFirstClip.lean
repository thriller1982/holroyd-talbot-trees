module

public import HTTrees.TreeMatchingActualFirstOrder

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

set_option maxHeartbeats 1500000 in
theorem matching_actual_first_clip (hG : G.IsTree) (hn : 3≤Fintype.card V)
    (root : V) {r : ℕ} (hr : 62≤r) (hm : MinRankOn G Finset.univ (2*r))
    {δ : ℚ} (hδ : (1989/10000:ℚ)<δ) (hδ' : δ≤matchingDeltaStar (c1T G r))
    (hQ : c1Q G r≤1-δ)
    (ht : (362/1000:ℚ)≤c1T G r) (ht' : c1T G r≤372/1000)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3) :
    (2*r:ℚ)*matchingB (c1T G r) δ≤
      ((Finset.univ \ matchingCore G).card:ℚ)*(matchingB (c1T G r) δ/2)+
      ∑ v∈matchingCore G,matchingFirstCoreWeight G r v := by
  classical
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ha : IsAdmissible G Finset.univ (2*(r:ℤ)) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  let t := c1T G r
  let d := c1D G r
  let e := c1E G r
  let W := matchingFirstCoreWeight G r
  have dp : 0≤δ := by linarith only [hδ]
  have P := c1P_pos hG.isAcyclic (by omega : 0<r) ha
  have d0 (v : V) : 0≤d v :=
    div_nonneg (vertexMomentL_coeffNN hG.isAcyclic (Finset.mem_univ v) (by omega) ha coeffNN_X) P.le
  have e0 (v : V) : 0≤e v :=
    div_nonneg (vertexMomentL_coeffNN hG.isAcyclic (Finset.mem_univ v) (by omega) ha (coeffNN_X.mul coeffNN_X)) P.le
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
  have H0 : 0≤matchingH0 t δ := by
    have hdU : δ≤22545/100000 := by
      unfold matchingDeltaStar at hδ'
      linarith only [ht,hδ']
    unfold matchingH0
    norm_num [templateR]
    linarith only [ht,hdU]
  have z0 : 0≤matchingLambda*matchingH0 t δ/2 := by
    exact div_nonneg (mul_nonneg (by norm_num [matchingLambda,templateR]) H0) (by norm_num)
  have Wn (v : V) (_ : v∈matchingCore G) : 0≤W v := by
    unfold W matchingFirstCoreWeight
    split
    · exact (d0 v).trans (le_max_left _ _)
    · exact le_rfl
  have Wf (v : V) (_ : v∈matchingCore G) (H : ∃ w∈matchingCore G,G.Adj v w) :
      e v+(1-templateR)*min (d v) δ≤W v := by
    have L := (matching_reservation_preserves_floor (d0 v) (e0 v)
      (le_max_left (d v) (e v/templateR)) (le_max_right (d v) (e v/templateR)) dp
      (k:=0) (g:=0) (by norm_num) (by norm_num)).1
    unfold W matchingFirstCoreWeight
    rw [ite_eq_left H]
    simpa only [zero_mul,min_eq_left (le_max_right _ (0:ℚ)),sub_zero,matchingAdjusted,d,e] using L
  have localCore (v : V) (hv : v∈matchingCore G)
      (hb : (fractionalNeighbors G v∩supportVertices G).card≤1) :
      ∃ w∈matchingCore G,G.Adj v w := by
    obtain ⟨u,hu⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
    have nL : ¬LeafAt G v u := fun h => (matching_core_mem.mp hv).2 (matching_leaves_mem.mpr ⟨u,h⟩)
    have H : ¬∀ w,G.Adj v w → w=u := fun J=> nL ⟨hu,J⟩
    push Not at H
    obtain ⟨w,hw,ne⟩ := H
    by_cases U : u∈matchingCore G
    · exact ⟨u,U,hu⟩
    by_cases W : w∈matchingCore G
    · exact ⟨w,W,hw⟩
    have A : u∈fractionalNeighbors G v∩supportVertices G :=
      Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr hu,(matching_noncore_neighbors v u hv hu).mp U⟩
    have B : w∈fractionalNeighbors G v∩supportVertices G :=
      Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr hw,(matching_noncore_neighbors v w hv hw).mp W⟩
    have C := Finset.one_lt_card.mpr ⟨w,B,u,A,ne⟩
    omega
  have W0 (v : V) (hv : v∈matchingCore G) (h : (fractionalNeighbors G v∩supportVertices G).card≤1) :
      d v≤W v := by
    unfold W matchingFirstCoreWeight
    rw [ite_eq_left (localCore v hv h)]
    exact le_max_left _ _
  have Q := matching_first_core_clipping_of_order hG root hm (matchingCore G) (supportVertices G) d e W
    (show 0<t by linarith only [ht]) dp (g:=0) (by norm_num) z0 d0 e0 Wn Wf
    Out (fun v hv w a => matching_noncore_neighbors v w hv a) (fun v _=>D v) (fun v _=>E v) S
    (fun v hv c => W0 v hv (by omega)) (fun v hv c => by rw [sub_zero]; exact W0 v hv (by omega))
    (by
      dsimp only
      intro v j hv c H a cap w b ne
      apply matching_first_actual_order hG hn hr hm hδ hδ' hQ ht ht' hTwo hNo hDeg hv c a _ cap w b ne
      rwa [show 2*(matchingB t δ/2)=matchingB t δ by ring] at H)
  simpa only [Nat.cast_mul,Nat.cast_ofNat,t,W] using Q

#print axioms matching_actual_first_clip

end HTTrees.Exterior
