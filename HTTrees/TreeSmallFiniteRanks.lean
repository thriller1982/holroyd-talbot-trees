module

public import HTTrees.TreeSmallRanks
public import HTTrees.TreeRangeTransfer

@[expose] public section

namespace HTTrees

/-- The finite-tree maximum-star bound, inclusive of the minimum-maximal
rank boundary, for every rank from one through twenty-one. -/
theorem rankLETwentyOne_le_maxStar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : 1≤r) (hr' : r≤21) (hm : 2*r≤mu G)
    {F : Finset (Finset V)} (hF : UniformIndependent G r F) (hI : Intersecting F) :
    F.card≤maxStar G r := by
  apply tree_range_transfer_from_fin (fun r => r≤21) _ hG (inRange_iff.mpr ⟨hr,hm⟩) hr' hF hI
  intro n r G F ht hg hr hF hI
  obtain ⟨hr₁,hr₂⟩ := inRange_iff.mp hg
  exact Exterior.rankLETwentyOne_fin_le_maxStar ht hr₁ hr hr₂ hF hI

#print axioms rankLETwentyOne_le_maxStar

end HTTrees
