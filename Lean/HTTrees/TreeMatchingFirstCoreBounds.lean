module

public import HTTrees.TreeMatchingCoreWeights
public import HTTrees.TreeTerminalWeight
public import HTTrees.C1CenterBounds

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

theorem matching_first_B_bound {t δ : ℚ} (ht : (362/1000:ℚ)≤t) (ht' : t≤372/1000)
    (hd : δ≤matchingDeltaStar t) :
    matchingB t δ≤50005/100000 ∧ (1119/10000:ℚ)<t-matchingB t δ/2 := by
  have B : matchingB t δ≤50005/100000 := by
    unfold matchingB
    norm_num [matchingDeltaStar,templateR] at hd ⊢
    linarith only [ht,hd]
  exact ⟨B,by linarith only [ht,B]⟩

theorem matching_first_many_terminal_bonus {t δ e : ℚ} {k : ℕ}
    (ht : (362/1000:ℚ)≤t) (hδ : δ≤matchingDeltaStar t)
    (h : (t≤368/1000 ∧ k=6 ∧ e≤415/10000) ∨ (368/1000≤t ∧ k=5 ∧ e≤6/100)) :
    (3/1000:ℚ)≤matchingLambda*max (matchingH0 t δ-e) 0 := by
  have L := mul_le_mul_of_nonneg_left (le_max_left (matchingH0 t δ-e) (0:ℚ))
    (show 0≤matchingLambda by norm_num [matchingLambda,templateR])
  apply le_trans _ L
  rcases h with ⟨H,_,E⟩|⟨H,_,E⟩ <;>
    norm_num [matchingH0,matchingLambda,matchingDeltaStar,templateR] at * <;>
    linarith only [ht,hδ,H,E]

theorem matching_first_isolated_terminal_bonus {t δ e A k : ℚ}
    (ht : (362/1000:ℚ)≤t) (hd : δ≤22545/100000)
    (hE : e/templateR≤A) (hA : 0≤A)
    (hk : 0≤k) (hk' : k≤6) :
    (3/1000)*k≤A+k*matchingLambda*max (matchingH0 t δ-e) 0 := by
  have hH : (49/1000:ℚ)<matchingH0 t δ := by
    unfold matchingH0
    norm_num [templateR]
    linarith only [ht,hd]
  have lr : 0≤matchingLambda := by norm_num [matchingLambda,templateR]
  by_cases h : e≤42/1000
  · have E : (3/1000:ℚ)≤matchingLambda*(matchingH0 t δ-e) := by
      norm_num [matchingLambda,templateR]
      linarith only [h,hH]
    have T := mul_le_mul_of_nonneg_left (E.trans (mul_le_mul_of_nonneg_left (le_max_left (matchingH0 t δ-e) (0:ℚ)) lr)) hk
    linarith only [hA,T,mul_comm (3/1000:ℚ) k,mul_assoc k matchingLambda (max (matchingH0 t δ-e) 0)]
  · have B : (18/1000:ℚ)≤A := by
      have P := (div_le_iff₀ (show 0<templateR by norm_num [templateR])).mp hE
      norm_num [templateR] at P
      linarith only [h,P]
    have Q := mul_le_mul_of_nonneg_left hk' (show (0:ℚ)≤3/1000 by norm_num)
    have E := mul_nonneg (mul_nonneg hk lr) (le_max_right (matchingH0 t δ-e) 0)
    linarith only [B,Q,E]

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem matching_first_core_neighbor_e_bounds (hG : G.IsTree) (hn : 3≤Fintype.card V)
    {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) {δ : ℚ}
    (hδ : (1989/10000:ℚ)<δ) (hQ : c1Q G r≤1-δ)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3)
    {v : V} (hv : v∈matchingCore G) :
    (2≤(c1SupportNeighbors G v).card → c1E G r v≤1119/10000) ∧
    ((c1SupportNeighbors G v).card≤1 → c1E G r v≤templateR^2*c1Sigma G r v ∧ c1E G r v≤121/1000) := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let b := (c1SupportNeighbors G v).card
  have P := c1P_pos hG.isAcyclic (by omega : 0<r) hm
  have sl := (c1Sigma_le_Q (by omega) P v).trans hQ
  have I := c1_isolated_link_le_support_neighbors hG (by omega) v (b:=2) (fun w _=>hTwo w)
  change matchingLinkIsolates G v≤2*b at I
  constructor
  · intro h2
    by_cases h6 : b≤6
    · have I18 : matchingLinkIsolates G v≤18 := by omega
      have D := matching_weights_ratio_bound hG.isAcyclic hr hm I18 (j:=1) (x:=404/1000)
        (Or.inl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩)
      have E := matching_weights_ratio_bound hG.isAcyclic hr hm I18 (j:=2) (x:=398/1000)
        (Or.inr ⟨rfl,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩)
      change c1D G r v < (404/1000)*c1Sigma G r v at D
      change c1E G r v < (398/1000)*c1D G r v at E
      have S := (matching_core_sigma_bound hG hr hm hQ hTwo hNo hDeg hv h2).1
      norm_num [matchingOldCoeff] at S
      linarith only [D,E,S,hδ]
    · have S := (matching_core_sigma_bound hG hr hm hQ hTwo hNo hDeg hv (show 7≤b by omega)).1
      obtain ⟨D,E⟩ := matching_weight_halves hG.isAcyclic (by omega) hm v
      norm_num [matchingOldCoeff] at S
      linarith only [D,E,S,hδ]
  · intro h1
    have I3 : matchingLinkIsolates G v≤3 := by omega
    have I9 : matchingLinkIsolates G v≤9 := by omega
    have D := matching_weights_ratio_bound hG.isAcyclic hr hm I3 (j:=1) (x:=templateR)
      (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
    have E := matching_weights_ratio_bound hG.isAcyclic hr hm I9 (j:=2) (x:=templateR)
      (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
    change c1D G r v < templateR*c1Sigma G r v at D
    change c1E G r v < templateR*c1D G r v at E
    have H := mul_le_mul_of_nonneg_left D.le (show 0≤templateR by norm_num [templateR])
    have R : c1E G r v≤templateR^2*c1Sigma G r v := by
      rw [pow_two,mul_assoc]
      exact E.le.trans H
    exact ⟨R,by norm_num [templateR] at R; linarith only [R,sl,hδ]⟩

#print axioms matching_first_core_neighbor_e_bounds
#print axioms matching_first_many_terminal_bonus
#print axioms matching_first_isolated_terminal_bonus

end HTTrees.Exterior
