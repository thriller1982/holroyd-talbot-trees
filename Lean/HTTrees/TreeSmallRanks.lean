module

public import HTTrees.TreeSmallFirstLarge
public import HTTrees.C1ScalarCheckedEarly
public import HTTrees.C1ScalarCheckedSix
public import HTTrees.C1ScalarCheckedSeven
public import HTTrees.C1PreparedRank8
public import HTTrees.C1PreparedRank9
public import HTTrees.C1PreparedRank10
public import HTTrees.C1PreparedRank11
public import HTTrees.C1PreparedRank12
public import HTTrees.C1PreparedRank13
public import HTTrees.C1PreparedRank14
public import HTTrees.C1PreparedRank15
public import HTTrees.C1PreparedRank16
public import HTTrees.C1PreparedRank17
public import HTTrees.C1PreparedRank18
public import HTTrees.C1PreparedRank19
public import HTTrees.C1PreparedRank20
public import HTTrees.C1PreparedRank21

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic

theorem c1_small_rows_replay {r : ℕ} (h₀ : 5≤r) (h₁ : r≤21) :
    c1ScalarRowReplay (min r 160)=true := by
  rw [min_eq_left (by omega : r≤160)]
  interval_cases r
  · exact c1_rank5_replay_kernel
  · exact c1_rank6_replay_kernel
  · exact c1_rank7_replay_kernel
  · exact c1_rank8_replay_prepared
  · exact c1_rank9_replay_prepared
  · exact c1_rank10_replay_prepared
  · exact c1_rank11_replay_prepared
  · exact c1_rank12_replay_prepared
  · exact c1_rank13_replay_prepared
  · exact c1_rank14_replay_prepared
  · exact c1_rank15_replay_prepared
  · exact c1_rank16_replay_prepared
  · exact c1_rank17_replay_prepared
  · exact c1_rank18_replay_prepared
  · exact c1_rank19_replay_prepared
  · exact c1_rank20_replay_prepared
  · exact c1_rank21_replay_prepared

theorem rankLETwentyOne_fin_le_maxStar {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {r : ℕ} (hr : 1≤r) (hr' : r≤21) (hm : 2*r≤mu G)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F) :
    F.card≤maxStar G r := by
  by_cases H : r≤3
  · exact rankLEThree_le_maxStar hG hr hm H hF hI
  let k := r-2
  have E : k+2=r := by dsimp [k]; omega
  have hrange : InRange G r := inRange_iff.mpr ⟨hr,hm⟩
  have hm' : MinRankOn G Finset.univ (2*k+4) := by
    intro S hS
    rw [show 2*k+4=2*r by omega]
    exact hrange.2 S (maximalIn_univ_iff.mp hS)
  rw [← E] at hF ⊢
  exact tree_small_rank_excluded hG (by omega) (by omega) hm'
    (fun h => c1_small_rows_replay h (by omega)) hF hI

#print axioms rankLETwentyOne_fin_le_maxStar

end HTTrees.Exterior
