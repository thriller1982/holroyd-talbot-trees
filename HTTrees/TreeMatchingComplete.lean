module

public import HTTrees.TreeMatchingFirstRange
public import HTTrees.TreeMatchingSecondRange

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

/-- M1: the high-rank window forces four disjoint edges on support vertices. -/
theorem matching_four_support_edges {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (root : Fin n) (hr : 62≤r) (hm : MinRankOn G Finset.univ (2*r))
    (ht : (362/1000:ℚ)≤c1T G r) (ht' : c1T G r≤templateR-(35/100)/(r:ℚ))
    (hQ : c1Q G r ≤ (145/100*c1T G r+75625/1000000)/(7753125/10000000)+(48/100)/(r:ℚ)) :
    ∃ M, MatchingOn G (supportVertices G) M ∧ M.card=4 := by
  by_cases H : c1T G r≤372/1000
  · exact matching_four_edges_first_range hG root hr hm ht H ht' hQ
  · exact matching_four_edges_second_range hG root hr hm (le_of_not_ge H) ht' hQ

theorem tree_large_counterexample_has_four_support_edges {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (r22 : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hcell : c1ScalarRowReplay (min r 160)=true) (root : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hBad : (maxStar G r : ℚ)<F.card) :
    ∃ M, MatchingOn G (supportVertices G) M ∧ M.card=4 := by
  obtain ⟨r62,L,U,_,_,_,Q,_⟩ :=
    tree_large_counterexample_window hG r22 hm hcell root hF hI hBad
  have P : (0:ℚ)≤r := by positivity
  have B : (44/100:ℚ)/(r:ℚ)≤(48/100)/(r:ℚ) := div_le_div_of_nonneg_right (by norm_num) P
  exact matching_four_support_edges hG root r62 hm L.le U (Q.le.trans (add_le_add le_rfl B))

#print axioms matching_four_support_edges
#print axioms tree_large_counterexample_has_four_support_edges

end HTTrees.Exterior
