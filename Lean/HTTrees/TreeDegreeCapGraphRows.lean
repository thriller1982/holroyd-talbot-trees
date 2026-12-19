module

public import HTTrees.TreeDegreeCapScalar

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

/-- S4 graph-side slope and mass rows, with normalized link weights. -/
theorem degree_graph_rows {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (hn : 3≤Fintype.card V) {r : ℕ} (hr : 62≤r)
    (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) {δ : ℚ}
    (hd : (17745/100000:ℚ)<δ) (hQ : c1Q G r≤1-δ) (hQ' : c1Q G r≤82/100)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3) (v : V) :
    let Y := c1Sigma G r v
    let y := c1LinkMean G Finset.univ r 1 v
    (0≤Y ∧ 0≤y ∧ y≤1/2 ∧ Y≤c1Q G r ∧ c1D G r v=Y*y) ∧
    ((Y≤82/100 ∧ y≤templateR-(115/1000)/(r:ℚ)) ∨
      (Y≤705/1000 ∧ y≤40/100) ∨ (Y≤54/100 ∧ y≤1/2)) := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let Y := c1Sigma G r v
  let y := c1LinkMean G Finset.univ r 1 v
  let I := matchingLinkIsolates G v
  let b := (c1SupportNeighbors G v).card
  change _ ∧ _
  let J := outsideClosed G Finset.univ v
  let H := forestH G J ((2*r-1:ℕ):ℤ)
  have PP := c1P_pos hG.isAcyclic (by omega : 0<r) hm
  have P₀ : 0<vertexMomentL G Finset.univ v r 1 := by
    have hj : IsAdmissible G J ((2*r-1:ℕ):ℤ) := by
      rw [show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]
      exact hm.outsideClosed (Finset.mem_univ _)
    rw [vertexMomentL_eq_phi G Finset.univ v (by omega),one_mul]
    exact phi_forest_positive hG.isAcyclic hj (by omega)
  obtain ⟨y0,y1,_⟩ := c1_link_mean_constraints hG.isAcyclic (Finset.mem_univ v)
    (by omega : 4≤r) (Or.inl (rfl : (1:ℕ)=1)) hm
  have Y0 : 0≤Y := div_nonneg P₀.le PP.le
  have Qb : Y≤c1Q G r := c1Sigma_le_Q (by omega) PP v
  have Dy : c1D G r v=Y*y := by
    unfold Y y c1D c1Sigma c1LinkMean
    rw [if_pos rfl]
    field_simp [P₀.ne',PP.ne']
  refine ⟨⟨Y0,y0,y1,Qb,Dy⟩,?_⟩
  have I2 := c1_isolated_link_le_support_neighbors hG (by omega) v (b:=2) (fun w _=>hTwo w)
  change I≤2*b at I2
  by_cases small : I≤3
  · have K := forest_vertexMean_link hG.isAcyclic (D:=Finset.univ) (by omega : 28≤r)
      hm (Finset.mem_univ v) small
    exact Or.inl ⟨Qb.trans hQ', (div_le_iff₀ P₀).mpr (show _≤(templateR-(115/1000)/(r:ℚ))*_ from K)⟩
  have core : v∈matchingCore G := by
    rw [matching_core_mem]
    constructor
    · intro H
      exact small (matching_low_isolates_on_support_or_leaf hG (b:=3) hn (fun w _=>hTwo w)
        hNo (by decide) (fun w hw _=>hDeg w hw) v (Or.inl H))
    · intro H
      exact small (matching_low_isolates_on_support_or_leaf hG (b:=3) hn (fun w _=>hTwo w)
        hNo (by decide) (fun w hw _=>hDeg w hw) v (Or.inr (matching_leaves_mem.mp H)))
  by_cases middle : I≤10
  · have K := (matching_core_sigma_bound hG hr hm hQ hTwo hNo hDeg core (k:=2) (by change 2≤b; omega)).1
    have D := matching_weights_ratio_bound hG.isAcyclic hr hm middle (j:=1) (x:=40/100)
      (Or.inl ⟨rfl,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))⟩)
    change c1D G r v < (40/100)*Y at D
    rw [Dy] at D
    have PY : 0<Y := div_pos P₀ PP
    apply Or.inr ∘ Or.inl
    norm_num [matchingOldCoeff] at K
    exact ⟨by linarith only [K,hd],((mul_lt_mul_iff_right₀ PY).mp (by simpa only [mul_comm] using D)).le⟩
  · have K := (matching_core_sigma_bound hG hr hm hQ hTwo hNo hDeg core (k:=5) (by change 5≤b; omega)).1
    norm_num [matchingOldCoeff] at K
    exact Or.inr (Or.inr ⟨by linarith only [K,hd], y1⟩)

#print axioms degree_graph_rows

end HTTrees.Exterior
