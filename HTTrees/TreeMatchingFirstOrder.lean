module

public import HTTrees.TreeMatchingFirstCoreBounds
public import HTTrees.TreeMatchingActualClip
public import HTTrees.C1SupportHitBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}

theorem matching_first_order_numeric {t B x e q : ℚ}
    (ht : (362/1000:ℚ)≤t) (hB : B≤50005/100000)
    (he : e≤121/1000) (hq : x+q<B/2) (h0 : 0≤q)
    (H : t≤x+e+templateR*q) :
    (235/1000:ℚ)<x ∧ (1119/10000:ℚ)<e := by
  norm_num [templateR] at H
  exact ⟨by linarith only [ht,hB,he,hq,H],by linarith only [ht,hB,hq,h0,H]⟩

/-- Under a large second weight at j, a large first weight on one
adjacent core vertex forces every other adjacent first weight to
be small. This is the ordered-raising criterion at a foreign cap. -/
theorem matching_first_large_neighbor_exclusion (hG : G.IsTree) (hn : 3≤Fintype.card V)
    {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) {δ : ℚ}
    (hδ : (1989/10000:ℚ)<δ) (hQ : c1Q G r≤1-δ)
    (hTwo : ∀ w,(leavesAt G Finset.univ w).card≤2)
    (hNo : ∀ w∈supportVertices G,(leavesAt G Finset.univ w).card=2 → (c1SupportNeighbors G w).card=0)
    (hDeg : ∀ w∈supportVertices G,(c1SupportNeighbors G w).card≤3)
    {j v : V} (hj : j∈matchingCore G) (hv : v∈matchingCore G)
    (adj : G.Adj j v) (E : (1119/10000:ℚ)<c1E G r j) (D : (182/1000:ℚ)<c1D G r v) :
    (c1SupportNeighbors G j).card=0 ∧
      ∀ w, G.Adj j w → w≠v → c1D G r w≤182/1000 := by
  classical
  let b := (c1SupportNeighbors G j).card
  obtain ⟨lo,hi⟩ := matching_first_core_neighbor_e_bounds hG hn hr hm hδ hQ hTwo hNo hDeg hj
  have B : b≤1 := by
    by_contra! h
    exact (not_lt_of_ge (lo (show 2≤b by omega))) E
  obtain ⟨R,_⟩ := hi B
  have Z : b=0 := by
    by_contra! h
    obtain ⟨s,hs⟩ := Finset.card_pos.mp (by omega : 0<b)
    obtain ⟨a,ws⟩ := Finset.mem_inter.mp hs
    have jS := mem_fractionalNeighbors.mp a
    have vs : v∉supportVertices G := (matching_core_mem.mp hv).1
    have nvs : v≠s := fun e => vs (e.symm ▸ ws)
    obtain ⟨y,hy⟩ := mem_supportVertices.mp ws
    have jy : y≠j := fun e => (matching_core_mem.mp hj).2 (e ▸ matching_leaves_mem.mpr ⟨s,hy⟩)
    have P := c1P_pos hG.isAcyclic (by omega : 0<r) hm
    have ys := c1_d_leaf_support P hy
    have star := (c1Sigma_le_Q (by omega) P y).trans hQ
    have hS (w : V) (hw : w∈({s}:Finset V)) :
        G.Adj j w ∧ (∃ z, LeafAt G z w ∧ z≠j) ∧ δ*c1P G r≤vertexMomentL G Finset.univ w r PowerSeries.X := by
      obtain rfl := Finset.mem_singleton.mp hw
      exact ⟨jS,⟨y,hy,jy⟩,(le_div_iff₀ P).mp (show δ≤c1D G r w by linarith only [ys,star])⟩
    have Gm := tree_neighbor_support_plus_moment_lower hG (by omega) hm {s} (δ*c1P G r) adj
      (by simpa using nvs) hS
    have T : (δ+(2/3)*c1D G r v)*c1P G r≤(1-c1Sigma G r j)*c1P G r := by
      rw [add_mul,mul_assoc,sub_mul,one_mul]
      unfold c1D c1Sigma
      rw [div_mul_cancel₀ _ P.ne',div_mul_cancel₀ _ P.ne']
      norm_num at Gm
      change _ ≤ (momentL G Finset.univ r) PowerSeries.X - _
      linarith only [Gm]
    have Q := (mul_le_mul_iff_left₀ P).mp T
    norm_num [templateR] at R
    linarith only [R,Q,E,D,hδ]
  refine ⟨Z,?_⟩
  intro w a ne
  by_contra! W
  have H := c1_normalized_two_neighbor_loss hG (by omega) hm adj a (Ne.symm ne)
  have L := c1_center_two_neighbor_cap (C:=1/2) (X:=182/1000) (by norm_num) D.le W.le
    (matching_weight_halves hG.isAcyclic (by omega) hm v).2 H
  norm_num [templateR] at R L
  linarith only [R,L,E]

#print axioms matching_first_order_numeric
#print axioms matching_first_large_neighbor_exclusion

end HTTrees.Exterior
