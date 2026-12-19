module

public import HTTrees.TreeSmallFiniteRanks
public import HTTrees.TreeLargeCounterexampleWindow

@[expose] public section

namespace HTTrees

/-- Assembly of the finite-tree maximum-star bound through rank 61.
The only remaining input is the collection of exact scalar C1 rows 22–61. -/
theorem rank_capped_of_replay_le_maxStar {R : ℕ} (hR : R≤61)
    (hReplay : ∀ r : ℕ, 22≤r → r≤R → ForestAnalytic.c1ScalarRowReplay r=true)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 1≤r) (hr' : r≤R) (hm : 2*r≤mu G)
    {F : Finset (Finset V)} (hF : UniformIndependent G r F) (hI : Intersecting F) :
    F.card≤maxStar G r := by
  by_cases H : r≤21
  · exact rankLETwentyOne_le_maxStar hG hr H hm hF hI
  apply tree_range_transfer_from_fin (fun r => 22≤r ∧ r≤R) _ hG
    (inRange_iff.mpr ⟨hr,hm⟩) ⟨by omega,hr'⟩ hF hI
  intro n r G F ht hg hr hF hI
  apply Exterior.tree_rank22_through61_le_maxStar ht hr.1 (hr.2.trans hR)
    (fun A hA => hg.2 A (maximalIn_univ_iff.mp hA)) _ hF hI
  rw [min_eq_left (show r≤160 by omega)]
  exact hReplay r hr.1 hr.2

theorem rankLESixtyOne_of_replay_le_maxStar
    (hReplay : ∀ r : ℕ, 22≤r → r≤61 → ForestAnalytic.c1ScalarRowReplay r=true)
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 1≤r) (hr' : r≤61) (hm : 2*r≤mu G)
    {F : Finset (Finset V)} (hF : UniformIndependent G r F) (hI : Intersecting F) :
    F.card≤maxStar G r := rank_capped_of_replay_le_maxStar le_rfl hReplay hG hr hr' hm hF hI

#print axioms rank_capped_of_replay_le_maxStar
#print axioms rankLESixtyOne_of_replay_le_maxStar

end HTTrees
