module

public import HTTrees.C1GridGraphAdapters
public import HTTrees.C1GridAdjustment

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1_actual_support_prevents_skip {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r j : ℕ} (hr : 5≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    {v y : V} (hy : LeafAt G y v)
    (hI : (isolatedOn G (outsideClosed G Finset.univ v)).card≤2)
    (hd : c1RowDeltaMin (min r 160) j≤c1D G r v) :
    c1RowDeltaMin (min r 160) j*(1+c1ReplayRoot (min r 160) 1 2)≤c1ReplayRoot (min r 160) 1 2 := by
  let H := c1ReplayRoot (min r 160) 1 2
  have H0 : 0≤H := (c1ReplayRoot_between _ _ _).1
  have L := (c1_row_link_actual_ratios hG hr hm v hI).1
  have hp := c1P_pos hG (by omega) hm
  have hl : y∈leavesAt G Finset.univ v := mem_leavesAt.mpr ⟨Finset.mem_univ _,hy.1,fun u _ => hy.2 u⟩
  have E := forest_support_moment_le_leaf hG hl (Finset.mem_univ v) (by omega) hm coeffNN_one
  have F : c1Sigma G r v≤c1Sigma G r y := div_le_div_of_nonneg_right E hp.le
  have d := c1_d_leaf_support hp hy
  have Q : c1Sigma G r v≤1-c1D G r v := by linarith only [F,d]
  have U := mul_le_mul_of_nonneg_left Q H0
  have V := mul_le_mul_of_nonneg_right hd (show 0≤1+H by linarith)
  change c1D G r v≤H*c1Sigma G r v at L
  change _*(1+H)≤H
  linarith only [L,U,V]

#print axioms c1_actual_support_prevents_skip

end HTTrees.Exterior
