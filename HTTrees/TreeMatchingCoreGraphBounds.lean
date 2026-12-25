module

public import HTTrees.TreeMatchingGraphHits
public import HTTrees.TreeMatchingExcessBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

def matchingOldCoeff (k : ℕ) : ℚ := 3*(1-(2/3:ℚ)^k)
def matchingNewCoeff (k : ℕ) : ℚ := (1401/401)*(1-(1000/1401:ℚ)^k)

theorem matching_core_sigma_bound (hG : G.IsTree) [Nontrivial V]
    {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) {δ : ℚ}
    (hQ : c1Q G r≤1-δ)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3)
    {v : V} (hv : v∈matchingCore G) {k : ℕ} (hk : k≤(c1SupportNeighbors G v).card) :
    c1Sigma G r v≤1-matchingOldCoeff k*δ ∧
      (k≤10 → c1Sigma G r v≤1-matchingNewCoeff k*δ) := by
  classical
  have P := c1P_pos hG.isAcyclic (by omega : 0<r) hm
  obtain ⟨S,hS,cS⟩ := Finset.exists_subset_card_eq hk
  have F (w : V) (hw : w∈S) :
      G.Adj v w ∧ (∃ y, LeafAt G y w ∧ y≠v) ∧ δ*c1P G r≤vertexMomentL G Finset.univ w r X := by
    obtain ⟨a,b⟩ := Finset.mem_inter.mp (hS hw)
    obtain ⟨y,hy⟩ := mem_supportVertices.mp b
    have H := (c1Sigma_le_Q (by omega) P y).trans hQ
    have W := c1_d_leaf_support P hy
    refine ⟨mem_fractionalNeighbors.mp a,⟨y,hy,?_⟩,(le_div_iff₀ P).mp (show δ≤c1D G r w by linarith only [H,W])⟩
    intro E
    exact (matching_core_mem.mp hv).2 (matching_leaves_mem.mpr ⟨w,E ▸ hy⟩)
  have book {a : ℚ} (E : a*(δ*c1P G r)≤momentL G Finset.univ r X-vertexMomentL G Finset.univ v r 1) :
      c1Sigma G r v≤1-a*δ := by
    have H := div_le_div_of_nonneg_right E P.le
    rw [sub_div,← mul_assoc,mul_div_assoc] at H
    change a*δ*(c1P G r/c1P G r)≤c1P G r/c1P G r-c1Sigma G r v at H
    rw [div_self P.ne',mul_one] at H
    linarith only [H]
  constructor
  · have H := tree_neighbor_support_moment_lower hG (by omega) hm S (δ*c1P G r) F
    rw [cS] at H
    exact book H
  · intro k10
    have H := matching_neighbor_support_moment_lower hG hr hm S (by omega) (δ*c1P G r) hTwo hNo hDeg F
    rw [cS] at H
    exact book H

theorem matching_weight_halves (hG : G.IsAcyclic) {r : ℕ} (hr : 4≤r)
    (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) (v : V) :
    c1D G r v≤(1/2)*c1Sigma G r v ∧ c1E G r v≤(1/2)*c1D G r v := by
  have P := c1P_pos hG (by omega : 0<r) hm
  have D := div_le_div_of_nonneg_right (forest_link_first_moment_le_half hG (Finset.mem_univ v)
    (by omega) hm) P.le
  rw [mul_div_assoc] at D
  change 2*c1D G r v≤c1Sigma G r v at D
  have E := (forest_C1_link_means hG (Finset.mem_univ v) hr hm).2.2
  obtain ⟨Xpos,_⟩ := matching_second_link_order hG (Finset.mem_univ v) hr hm
  have H := div_le_div_of_nonneg_right ((div_le_iff₀ Xpos).mp E) P.le
  rw [mul_div_assoc] at H
  exact ⟨by linarith only [D], H⟩

theorem matching_core_large_isolate_cap (hG : G.IsTree) (hn : 3≤Fintype.card V)
    {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) {δ : ℚ}
    (hδ : (17745/100000:ℚ)<δ) (hQ : c1Q G r≤1-δ)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3)
    (v : V) (hi : 10≤matchingLinkIsolates G v) : c1D G r v≤218/1000 := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hv : v∈matchingCore G := by
    apply matching_core_mem.mpr
    constructor
    · intro h
      have I := matching_low_isolates_on_support_or_leaf hG (b:=3) hn (fun w _=>hTwo w)
        hNo (by decide) (fun w hw _=>hDeg w hw) v (Or.inl h)
      change matchingLinkIsolates G v≤3 at I
      omega
    · intro h
      have I := matching_low_isolates_on_support_or_leaf hG (b:=3) hn (fun w _=>hTwo w)
        hNo (by decide) (fun w hw _=>hDeg w hw) v (Or.inr (matching_leaves_mem.mp h))
      change matchingLinkIsolates G v≤3 at I
      omega
  let b := (c1SupportNeighbors G v).card
  have E := c1_isolated_link_le_support_neighbors hG (by omega) v (b:=2) (fun w _=>hTwo w)
  change matchingLinkIsolates G v≤2*b at E
  by_cases K : b≤9
  · have H := (matching_core_sigma_bound hG hr hm hQ hTwo hNo hDeg hv (k:=5) (by change 5≤b; omega)).1
    have hi18 : matchingLinkIsolates G v≤18 := by omega
    have Y := matching_weights_ratio_bound hG.isAcyclic hr hm hi18 (j:=1) (x:=404/1000)
      (Or.inl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩)
    change c1D G r v < (404/1000)*c1Sigma G r v at Y
    norm_num [matchingOldCoeff] at H
    linarith only [Y,H,hδ]
  · have H := (matching_core_sigma_bound hG hr hm hQ hTwo hNo hDeg hv (k:=10)
      (by change 10≤b; omega)).2 (by decide)
    have Y := (matching_weight_halves hG.isAcyclic (by omega) hm v).1
    norm_num [matchingNewCoeff] at H
    linarith only [Y,H,hδ]

/-- M5 for the actual tree, without an unproved local cap. -/
theorem matching_excess_budget (hG : G.IsTree) (hn : 3≤Fintype.card V)
    (root : V) {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ)))
    {δ : ℚ} (hδ : (17745/100000:ℚ)<δ) (hQ : c1Q G r≤1-δ)
    (ht : (362/1000:ℚ)≤c1T G r) (ht' : c1T G r≤templateR)
    (hTwo : ∀ v,(leavesAt G Finset.univ v).card≤2)
    (hNo : ∀ v∈supportVertices G,(leavesAt G Finset.univ v).card=2 → (c1SupportNeighbors G v).card=0)
    (hDeg : ∀ v∈supportVertices G,(c1SupportNeighbors G v).card≤3) :
    ∑ v, (matchingAdjusted G r v-c1D G r v)≤10/100 :=
  matching_excess_budget_of_cap hG hn root hr hm hδ hQ ht ht' hTwo hNo hDeg
    (matching_core_large_isolate_cap hG hn hr hm hδ hQ hTwo hNo hDeg)

#print axioms matching_core_sigma_bound
#print axioms matching_excess_budget

end HTTrees.Exterior
