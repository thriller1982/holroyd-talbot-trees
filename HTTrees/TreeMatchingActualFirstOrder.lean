module

public import HTTrees.TreeMatchingFirstClip

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

noncomputable def matchingFirstCoreWeight (G : SimpleGraph V) (r : ℕ) (v : V) : ℚ := by
  classical
  exact if ∃ w∈matchingCore G,G.Adj v w then matchingAdjusted G r v else 0

noncomputable def matchingFirstRaw (G : SimpleGraph V) (r : ℕ) (B : ℚ) (v : V) : ℚ :=
  if v∈matchingCore G then matchingFirstCoreWeight G r v else B/2

set_option maxHeartbeats 1500000 in
theorem matching_first_actual_order (hG : G.IsTree) (hn : 3≤Fintype.card V)
    {r : ℕ} (hr : 62≤r) (hm : MinRankOn G Finset.univ (2*r)) {δ : ℚ}
    (hd : (1989/10000:ℚ)<δ) (hd' : δ≤matchingDeltaStar (c1T G r))
    (hQ : c1Q G r≤1-δ) (ht : (362/1000:ℚ)≤c1T G r) (ht' : c1T G r≤372/1000)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3)
    {v j : V} (hv : v∈matchingCore G) (hV : (c1SupportNeighbors G v).card=0)
    (a : G.Adj v j) :
    let B := matchingB (c1T G r) δ
    let A := matchingFirstRaw G r B
    (∑ u∈clipClosed G v,min (A u) (B/2))<B →
      B/2≤A j → ∀ w,G.Adj j w → w≠v → min (A w) (B/2)<min (A v) (B/2) := by
  classical
  let B := matchingB (c1T G r) δ
  let A := matchingFirstRaw G r B
  change _ → _ → _
  intro H cap w b ne
  have ha : IsAdmissible G Finset.univ (2*(r:ℤ)) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  let U := fractionalNeighbors G v
  have J (u : V) (hu : u∈U) : u∈matchingCore G := by
    apply not_not.mp
    intro N
    have S := (matching_noncore_neighbors v u hv (mem_fractionalNeighbors.mp hu)).mp N
    have M : u∈c1SupportNeighbors G v := Finset.mem_inter.mpr ⟨hu,S⟩
    rw [Finset.card_eq_zero.mp hV] at M
    exact Finset.notMem_empty _ M
  have jU := mem_fractionalNeighbors.mpr a
  have jc := J j jU
  have rv : A v=matchingAdjusted G r v := by
    unfold A matchingFirstRaw matchingFirstCoreWeight
    rw [ite_eq_left hv,ite_eq_left (show ∃ u∈matchingCore G,G.Adj v u from ⟨j,jc,a⟩)]
  have ru (u : V) (hu : u∈U) : A u=matchingAdjusted G r u := by
    unfold A matchingFirstRaw matchingFirstCoreWeight
    rw [ite_eq_left (J u hu),ite_eq_left (show ∃ z∈matchingCore G,G.Adj u z from ⟨v,hv,(mem_fractionalNeighbors.mp hu).symm⟩)]
  have P := c1P_pos hG.isAcyclic (by omega : 0<r) ha
  have d0 (u : V) : 0≤c1D G r u :=
    div_nonneg (vertexMomentL_coeffNN hG.isAcyclic (Finset.mem_univ u) (by omega) ha coeffNN_X) P.le
  have Bp : 0<B := by unfold B matchingB; nlinarith only [ht,hd,mul_nonneg (show 0≤1-templateR by norm_num [templateR]) (show 0≤δ by linarith only [hd])]
  have uv : v∉U := fun h=>(mem_fractionalNeighbors.mp h).ne rfl
  have jC : j∈clipClosed G v := mem_clipClosed.mpr (Or.inr a)
  have noCap (u : V) (hu : u∈(clipClosed G v).erase j) : A u<B/2 := by
    by_contra! h
    have Q := Finset.single_le_sum (f:=fun u=>min (A u) (B/2))
      (s:=(clipClosed G v).erase j) (fun u hu=>le_min (by
        rcases mem_clipClosed.mp (Finset.mem_erase.mp hu).2 with e|e
        · subst u; rw [rv]; exact (d0 v).trans (le_max_left _ _)
        · rw [ru u (mem_fractionalNeighbors.mpr e)]; exact (d0 u).trans (le_max_left _ _)) (by positivity)) hu
    have K := Finset.sum_erase_add (clipClosed G v) (fun u=>min (A u) (B/2)) jC
    rw [min_eq_right cap] at K
    rw [min_eq_right h] at Q
    linarith only [Q,K,H]
  have v0 := noCap v (Finset.mem_erase.mpr ⟨a.ne,mem_clipClosed.mpr (Or.inl rfl)⟩)
  let q := ∑ u∈U.erase j,A u
  have Hq : A v+q<B/2 := by
    rw [clipClosed,Finset.sum_insert uv,min_eq_left v0.le,
      ← Finset.sum_erase_add U (fun u=>min (A u) (B/2)) jU,min_eq_right cap] at H
    have L : (∑ u∈U.erase j,min (A u) (B/2))=q := by
      exact Finset.sum_congr rfl fun u hu=>min_eq_left (noCap u
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1,mem_clipClosed.mpr
          (Or.inr (mem_fractionalNeighbors.mp (Finset.mem_erase.mp hu).2))⟩)).le
    rw [L] at H
    linarith only [H]
  have q0 : 0≤q := Finset.sum_nonneg fun u hu=>by
    rw [ru u (Finset.mem_erase.mp hu).2]
    exact (d0 u).trans (le_max_left _ _)
  have Q : ∑ u∈U.erase j,c1E G r u ≤ templateR*q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u hu
    rw [ru u (Finset.mem_erase.mp hu).2]
    have E : c1E G r u/templateR≤matchingAdjusted G r u := le_max_right _ _
    have R : c1E G r u≤matchingAdjusted G r u*templateR := (div_le_iff₀ (by norm_num [templateR])).mp E
    simpa only [mul_comm] using R
  have T := (c1_normalized_C5 hG (by omega) hm P v).2
  change _ ≤ ∑ u∈U,c1E G r u at T
  rw [← Finset.sum_erase_add U _ jU] at T
  have L : c1T G r≤A v+c1E G r j+templateR*q := by
    have E : c1D G r v≤A v := rv ▸ le_max_left _ _
    linarith only [T,Q,E]
  have BB := (matching_first_B_bound ht ht' hd').1
  have EJ : (1119/10000:ℚ)<c1E G r j := by
    have F := mul_le_mul_of_nonneg_right (show templateR≤1 by norm_num [templateR]) q0
    linarith only [F,L,Hq,ht,BB]
  obtain ⟨jbig,jsmall⟩ := matching_first_core_neighbor_e_bounds hG hn hr ha hd hQ hTwo hNo hDeg jc
  have jb : (c1SupportNeighbors G j).card≤1 := by by_contra! h; exact (not_lt_of_ge (jbig h)) EJ
  have Vx := (matching_first_order_numeric ht BB (jsmall jb).2 Hq q0 L).1
  have floor (u : V) : 2*templateR*matchingAdjusted G r u≤c1D G r u := by
    unfold matchingAdjusted
    rcases le_total (c1D G r u) (c1E G r u/templateR) with H|H
    · rw [max_eq_right H]
      have E := (matching_weight_halves hG.isAcyclic (by omega) ha u).2
      have R : 2*templateR*(c1E G r u/templateR)=2*c1E G r u := by
        field_simp [show templateR≠0 by norm_num [templateR]]
      rw [R]
      linarith only [E]
    · rw [max_eq_left H]
      nlinarith only [d0 u,show 2*templateR≤1 by norm_num [templateR],mul_nonneg (d0 u) (show 0≤1-2*templateR by norm_num [templateR])]
  have dV : (182/1000:ℚ)<c1D G r v := by
    rw [rv] at Vx
    have Q := mul_lt_mul_of_pos_left Vx (show 0<2*templateR by norm_num [templateR])
    exact (by norm_num [templateR] : (182/1000:ℚ)<2*templateR*(235/1000)).trans (Q.trans_le (floor v))
  obtain ⟨j0,small⟩ := matching_first_large_neighbor_exclusion hG hn hr ha hd hQ hTwo hNo hDeg jc hv a.symm EJ dV
  have wc : w∈matchingCore G := by
    by_contra h
    have S := (matching_noncore_neighbors j w jc b).mp h
    have M : w∈c1SupportNeighbors G j := Finset.mem_inter.mpr ⟨mem_fractionalNeighbors.mpr b,S⟩
    rw [Finset.card_eq_zero.mp j0] at M
    exact Finset.notMem_empty _ M
  have rw' : A w=matchingAdjusted G r w := by
    unfold A matchingFirstRaw matchingFirstCoreWeight
    rw [ite_eq_left wc,ite_eq_left (show ∃ z∈matchingCore G,G.Adj w z from ⟨j,jc,b.symm⟩)]
  rw [min_eq_left v0.le]
  apply (min_le_left _ _).trans_lt
  change A w<A v
  rw [rw']
  have F := floor w
  have N := small w b ne
  norm_num [templateR] at F
  linarith only [Vx,F,N]

#print axioms matching_first_actual_order

end HTTrees.Exterior
