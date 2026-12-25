module

public import HTTrees.TreeSupportQLower
public import HTTrees.TreeBranchMomentBounds
public import HTTrees.C1TotalVertexMoment
public import HTTrees.C1ClosedBudget
public import HTTrees.C1SupportHitBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

private theorem c1_sum_div (D : Finset V) (f : V → ℚ) (a : ℚ) :
    (∑ v∈D,f v)/a=∑ v∈D,f v/a := by simp only [div_eq_mul_inv,Finset.sum_mul]

noncomputable def c1P (G : SimpleGraph V) (r : ℕ) : ℚ := momentL G Finset.univ r X
noncomputable def c1T (G : SimpleGraph V) (r : ℕ) : ℚ := momentL G Finset.univ r (X*X)/c1P G r
noncomputable def c1Q (G : SimpleGraph V) (r : ℕ) : ℚ := (maxStar G r : ℚ)/c1P G r
noncomputable def c1Sigma (G : SimpleGraph V) (r : ℕ) (v : V) : ℚ := vertexMomentL G Finset.univ v r 1/c1P G r
noncomputable def c1D (G : SimpleGraph V) (r : ℕ) (v : V) : ℚ := vertexMomentL G Finset.univ v r X/c1P G r
noncomputable def c1E (G : SimpleGraph V) (r : ℕ) (v : V) : ℚ := vertexMomentL G Finset.univ v r (X*X)/c1P G r

theorem c1P_pos {G : SimpleGraph V} (hG : G.IsAcyclic) {r : ℕ} (hr : 0<r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) : 0<c1P G r :=
  (show (0:ℚ)<((2*r-1).choose (r-1) : ℚ) by
    exact_mod_cast Nat.choose_pos (show r-1≤2*r-1 by omega)).trans_le
      (forestNormalization_ge_choose hG hr hm)

theorem c1Sigma_le_Q {G : SimpleGraph V} {r : ℕ} (hr : 0<r) (hP : 0<c1P G r) (v : V) :
    c1Sigma G r v≤c1Q G r :=
  div_le_div_of_nonneg_right (vertexMomentL_one_le_star G Finset.univ v hr) hP.le

theorem c1_sum_d {G : SimpleGraph V} {r : ℕ} (hr : 0<r) (hP : 0<c1P G r) :
    ∑ v,c1D G r v=((r-1 : ℕ) : ℚ)+c1T G r := by
  simp only [c1D,← c1_sum_div]
  rw [forest_sum_vertex_first_moments G Finset.univ hr,add_div]
  change ((r-1 : ℕ) : ℚ)*c1P G r/c1P G r+c1T G r=_
  rw [mul_div_assoc,div_self (ne_of_gt hP),mul_one]

theorem c1_normalized_C5 {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 0<r) (hm : MinRankOn G Finset.univ (2*r))
    (hP : 0<c1P G r) (v : V) :
    1-c1Sigma G r v≤∑ u∈fractionalNeighbors G v,c1D G r u ∧
    c1T G r-c1D G r v≤∑ u∈fractionalNeighbors G v,c1E G r u := by
  classical
  have E : (branchOrderedNeighbors hG v).toFinset=fractionalNeighbors G v := by
    ext u
    simp [mem_branchOrderedNeighbors_iff]
  have F := tree_branch_moment_upper hG v hr hm coeffNN_one
  have H := tree_branch_moment_upper hG v hr hm coeffNN_X
  rw [mul_one,E] at F
  rw [E] at H
  constructor
  · have L := div_le_div_of_nonneg_right F hP.le
    rw [sub_div,c1_sum_div] at L
    change c1P G r/c1P G r-c1Sigma G r v≤_ at L
    rwa [div_self (ne_of_gt hP)] at L
  · have L := div_le_div_of_nonneg_right H hP.le
    rw [sub_div,c1_sum_div] at L
    exact L

theorem c1_d_leaf_support {G : SimpleGraph V} {r : ℕ} (hP : 0<c1P G r) {u y : V}
    (hy : LeafAt G y u) :
    c1D G r u=1-c1Sigma G r y := by
  have fy : y∈leavesAt G Finset.univ u := mem_leavesAt.mpr ⟨Finset.mem_univ _,hy.1,fun v _ => hy.2 v⟩
  have H := forest_leaf_star_eq fy (Finset.mem_univ u) r
  have E := congrArg (fun z : ℚ => z/c1P G r) H
  change c1Sigma G r y=(c1P G r-vertexMomentL G Finset.univ u r X)/c1P G r at E
  rw [sub_div,div_self (ne_of_gt hP)] at E
  dsimp only [c1D]
  linarith only [E]

theorem c1_closed_budget_of_small_stars {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 0<r) (hm : MinRankOn G Finset.univ (2*r))
    (hP : 0<c1P G r) {Δ R : ℚ} (hR : 0<R) (hR' : R≤1) (hq : c1Q G r≤1-Δ) :
    (∀ v, c1T G r+(1-R)*Δ≤∑ u∈clipClosed G v,max (c1D G r u) (c1E G r u/R)) ∧
    (∀ u y, LeafAt G y u → Δ≤c1D G r u) := by
  have Q (v : V) := (c1Sigma_le_Q hr hP v).trans hq
  have H (v : V) := c1_normalized_C5 hG hr hm hP v
  refine ⟨fun v => c1_closed_adjusted_budget _ _ hR hR' (fun u => ?_) (fun u => (H u).2) v,?_⟩
  · exact (show Δ≤1-c1Sigma G r u by linarith only [Q u]).trans (H u).1
  · intro u y hy
    rw [c1_d_leaf_support hP hy]
    linarith only [Q y]

#print axioms c1_sum_d
#print axioms c1_normalized_C5
#print axioms c1_closed_budget_of_small_stars

end HTTrees.Exterior
