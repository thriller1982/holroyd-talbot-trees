module

public import HTTrees.TreeMatchingCoreGraphBounds

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem matching_second_weight_scalar {t δ : ℚ}
    (ht : 372/1000≤t) (ht' : t≤templateR) (hd : (17745/100000:ℚ)<δ)
    (hd' : δ≤matchingDeltaStar t) :
    let B := matchingB t δ
    let H := matchingH0 t δ
    let g := matchingG t
    g>219/100000 ∧ g≤matchingLambda*H/2 ∧
    ((388/1000)^2)*(1-δ)≤t-B/2 ∧
    ((404/1000)*(398/1000))*(1-(5/3)*δ)≤t-B/2 ∧
    ((404/1000)*(398/1000))*(1-matchingNewCoeff 4*δ)≤H-g/matchingLambda ∧
    (1-matchingNewCoeff 10*δ)/4≤H-g/matchingLambda ∧
    H-g/matchingLambda≤t-B/2 := by
  dsimp only
  have gd : (219/100000:ℚ)<matchingG t := by
    unfold matchingG
    apply lt_min (by norm_num)
    norm_num [matchingDeltaStar,templateR]
    linarith only [ht]
  have gu : matchingG t≤5/1000 := min_le_left _ _
  have gℓ : matchingG t≤matchingLambda*(t-(1+2*templateR)*matchingDeltaStar t) := min_le_right _ _
  have p : 0<matchingLambda := by norm_num [matchingLambda,templateR]
  have E : matchingG t/matchingLambda ≤ t-(1+2*templateR)*matchingDeltaStar t :=
    (div_le_iff₀ p).mpr (by simpa only [mul_comm] using gℓ)
  have K := (div_le_div_iff_of_pos_right p).mpr gu
  have L := (div_lt_div_iff_of_pos_right p).mpr gd
  refine ⟨gd,?_,?_,?_,?_,?_,?_⟩
  · norm_num [matchingLambda,matchingH0,matchingDeltaStar,templateR] at *
    linarith only [ht,ht',hd',gu]
  · norm_num [matchingB,matchingDeltaStar,templateR] at *
    linarith only [ht,ht',hd']
  · norm_num [matchingB,matchingDeltaStar,templateR] at *
    linarith only [ht,ht',hd']
  · by_cases T : t≤3735/10000
    · norm_num [matchingNewCoeff,matchingH0,matchingLambda,matchingDeltaStar,templateR] at *
      linarith only [ht,T,hd',E]
    · norm_num [matchingNewCoeff,matchingH0,matchingLambda,matchingDeltaStar,templateR] at *
      linarith only [T,ht',hd',K]
  · by_cases T : t≤3735/10000
    · norm_num [matchingNewCoeff,matchingH0,matchingLambda,matchingDeltaStar,templateR] at *
      linarith only [ht,T,hd',E]
    · norm_num [matchingNewCoeff,matchingH0,matchingLambda,matchingDeltaStar,templateR] at *
      linarith only [T,ht',hd',K]
  · norm_num [matchingNewCoeff,matchingH0,matchingB,matchingLambda,matchingDeltaStar,templateR] at *
    linarith only [L,hd,ht']

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem matching_second_core_weights (hG : G.IsTree) (hn : 3≤Fintype.card V)
    {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) {δ : ℚ}
    (hδ : (17745/100000:ℚ)<δ) (hδ' : δ≤matchingDeltaStar (c1T G r))
    (hQ : c1Q G r≤1-δ)
    (ht : (372/1000:ℚ)≤c1T G r) (ht' : c1T G r≤templateR)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3)
    {v : V} (hv : v∈matchingCore G) :
    c1E G r v≤c1T G r-matchingB (c1T G r) δ/2 ∧
      (4≤(c1SupportNeighbors G v).card →
        c1E G r v≤matchingH0 (c1T G r) δ-matchingG (c1T G r)/matchingLambda) := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨_,_,A,B,C,D,E⟩ := matching_second_weight_scalar ht ht' hδ hδ'
  let b := (c1SupportNeighbors G v).card
  have P := c1P_pos hG.isAcyclic (by omega : 0<r) hm
  have sl := (c1Sigma_le_Q (by omega) P v).trans hQ
  have I := c1_isolated_link_le_support_neighbors hG (by omega) v (b:=2) (fun w _=>hTwo w)
  change matchingLinkIsolates G v≤2*b at I
  have nn : 0≤c1Sigma G r v :=
    div_nonneg (vertexMomentL_coeffNN hG.isAcyclic (Finset.mem_univ v) (by omega) hm coeffNN_one) P.le
  have ratSmall : b≤1 → c1E G r v≤(388/1000)^2*(1-δ) := by
    intro K
    have I3 : matchingLinkIsolates G v≤3 := by omega
    have I9 : matchingLinkIsolates G v≤9 := by omega
    have D := matching_weights_ratio_bound hG.isAcyclic hr hm I3 (j:=1) (x:=templateR)
      (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
    have E := matching_weights_ratio_bound hG.isAcyclic hr hm I9 (j:=2) (x:=templateR)
      (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
    change c1D G r v < templateR*c1Sigma G r v at D
    change c1E G r v < templateR*c1D G r v at E
    have H := mul_le_mul_of_nonneg_left D.le (show 0≤templateR by norm_num [templateR])
    norm_num [templateR] at H E
    nlinarith only [H,E,sl,nn]
  have ratMid : b≤9 → c1E G r v≤((404/1000)*(398/1000))*c1Sigma G r v := by
    intro K
    have I18 : matchingLinkIsolates G v≤18 := by omega
    have D := matching_weights_ratio_bound hG.isAcyclic hr hm I18 (j:=1) (x:=404/1000)
      (Or.inl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩)
    have E := matching_weights_ratio_bound hG.isAcyclic hr hm I18 (j:=2) (x:=398/1000)
      (Or.inr ⟨rfl,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩)
    change c1D G r v < (404/1000)*c1Sigma G r v at D
    change c1E G r v < (398/1000)*c1D G r v at E
    linarith only [D,E]
  have high : 4≤b → c1E G r v≤matchingH0 (c1T G r) δ-matchingG (c1T G r)/matchingLambda := by
    intro h4
    by_cases h9 : b≤9
    · have S := (matching_core_sigma_bound hG hr hm hQ hTwo hNo hDeg hv h4).2 (by decide)
      exact (ratMid h9).trans ((mul_le_mul_of_nonneg_left S (by norm_num)).trans C)
    · have S := (matching_core_sigma_bound hG hr hm hQ hTwo hNo hDeg hv
        (show 10≤b by omega)).2 (by decide)
      obtain ⟨D',E'⟩ := matching_weight_halves hG.isAcyclic (by omega) hm v
      exact (show c1E G r v≤(1-matchingNewCoeff 10*δ)/4 by linarith only [D',E',S]).trans D
  refine ⟨?_,high⟩
  by_cases K : b≤1
  · exact (ratSmall K).trans A
  by_cases H4 : 4≤b
  · exact (high H4).trans E
  have S := (matching_core_sigma_bound hG hr hm hQ hTwo hNo hDeg hv (show 2≤b by omega)).1
  norm_num [matchingOldCoeff] at S
  exact (ratMid (by omega)).trans (by linarith only [S,B])

#print axioms matching_second_weight_scalar
#print axioms matching_second_core_weights

end HTTrees.Exterior
