module

public import HTTrees.C1CoreIsolateBudget

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1TreeLeaves_card (G : SimpleGraph V) :
    (c1TreeLeaves G).card=∑ s∈supportVertices G,(leavesAt G Finset.univ s).card := by
  rw [c1TreeLeaves,Finset.card_biUnion (leavesAt_pairwise_disjoint G Finset.univ)]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) fun w _ hw => Nat.eq_zero_of_not_pos
    (fun h => hw (c1_mem_support_iff_card_pos.mpr h))

theorem c1_support_blocks_disjoint {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 3≤Fintype.card V) :
    (↑(supportVertices G) : Set V).PairwiseDisjoint
      (fun v => insert v (leavesAt G Finset.univ v)) := by
  intro u hu w hw hne
  apply Finset.disjoint_left.mpr
  intro z hzU hzW
  have E {p y : V} (h : y∈leavesAt G Finset.univ p) : LeafAt G y p := by
    obtain ⟨_,ha,hU⟩ := mem_leavesAt.mp h
    exact ⟨ha,fun q hq => hU q (Finset.mem_univ _) hq⟩
  rcases Finset.mem_insert.mp hzU with eU|hU
  · rcases Finset.mem_insert.mp hzW with eW|hW
    · exact hne (eU.symm.trans eW)
    · obtain ⟨y,hy⟩ := mem_supportVertices.mp hu
      exact (leaf_pairs_disjoint hG.connected hn hne hy (E hW)).2.1 eU.symm
  · rcases Finset.mem_insert.mp hzW with eW|hW
    · obtain ⟨y,hy⟩ := mem_supportVertices.mp hw
      exact (leaf_pairs_disjoint hG.connected hn hne (E hU) hy).2.2.1 eW
    · exact Finset.disjoint_left.mp (leavesAt_pairwise_disjoint G Finset.univ
        (Finset.mem_univ u) (Finset.mem_univ w) hne) hU hW

theorem c1_leaf_d_second {G : SimpleGraph V} {r : ℕ} (hP : 0<c1P G r) {u y : V}
    (hy : LeafAt G y u) :
    c1D G r y=c1T G r-c1E G r u := by
  have fy : y∈leavesAt G Finset.univ u := mem_leavesAt.mpr ⟨Finset.mem_univ _,hy.1,fun v _ => hy.2 v⟩
  have H := forest_leaf_moment_split fy (Finset.mem_univ u) r (X : ℚ⟦X⟧)
  have E := congrArg (fun z : ℚ => z/c1P G r) H
  rw [add_div] at E
  change c1T G r=c1D G r y+c1E G r u at E
  linarith only [E]

theorem tree_c1_leaf_mass_budget {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 3≤Fintype.card V) {r : ℕ} (hr : 0<r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) {Δ R : ℚ}
    (hΔ : 0≤Δ) (hR : 0≤R) (hR' : R≤1/2)
    (hB : ∀ s∈supportVertices G,(leavesAt G Finset.univ s).card≤2)
    (hD : ∀ s∈supportVertices G,Δ≤c1D G r s)
    (hE : ∀ s∈supportVertices G,c1E G r s≤R*c1D G r s) :
    ((c1TreeLeaves G).card : ℚ)*(c1T G r+(1/2-R)*Δ)≤((r-1 : ℕ) : ℚ)+c1T G r := by
  classical
  have hP := c1P_pos hG.isAcyclic hr hm
  let L (s : V) := leavesAt G Finset.univ s
  let S := supportVertices G
  let T (s : V) := insert s (L s)
  have localH (s : V) (hs : s∈S) :
      ((L s).card : ℚ)*(c1T G r+(1/2-R)*Δ)≤∑ v∈T s,c1D G r v := by
    have hnS : s∉L s := fun h => (mem_leavesAt.mp h).2.1.ne rfl
    have E₀ : ∑ v∈L s,c1D G r v=∑ _v∈L s,(c1T G r-c1E G r s) := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨_,ha,hu⟩ := mem_leavesAt.mp hv
      exact c1_leaf_d_second hP ⟨ha,fun z hz => hu z (Finset.mem_univ _) hz⟩
    dsimp only [T]
    rw [Finset.sum_insert hnS,E₀,Finset.sum_const,nsmul_eq_mul]
    let k : ℚ := (L s).card
    have hk0 : 0≤k := by positivity
    have hk2 : k≤2 := by dsimp only [k,L]; exact_mod_cast hB s hs
    have hKR := mul_le_mul hR' hk2 hk0 (by norm_num : (0 : ℚ)≤1/2)
    have F := mul_le_mul_of_nonneg_left (hE s hs) hk0
    have H := mul_le_mul_of_nonneg_left (hD s hs) (show 0≤1-k*R by nlinarith only [hKR])
    have Z := mul_nonneg (show 0≤1-k/2 by linarith) hΔ
    change k*(c1T G r+(1/2-R)*Δ)≤c1D G r s+k*(c1T G r-c1E G r s)
    nlinarith only [F,H,Z]
  have hD0 (v : V) : 0≤c1D G r v := div_nonneg
    (vertexMomentL_coeffNN hG.isAcyclic (Finset.mem_univ v) hr hm coeffNN_X) hP.le
  calc
    _ = ∑ s∈S,((L s).card : ℚ)*(c1T G r+(1/2-R)*Δ) := by
      rw [c1TreeLeaves_card,Nat.cast_sum,Finset.sum_mul]
    _ ≤∑ s∈S,∑ v∈T s,c1D G r v := Finset.sum_le_sum localH
    _ = ∑ v∈S.biUnion T,c1D G r v :=
      (Finset.sum_biUnion (c1_support_blocks_disjoint hG hn)).symm
    _ ≤∑ v,c1D G r v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => hD0 v)
    _ = _ := c1_sum_d hr hP

#print axioms c1TreeLeaves_card
#print axioms tree_c1_leaf_mass_budget

end HTTrees.Exterior
