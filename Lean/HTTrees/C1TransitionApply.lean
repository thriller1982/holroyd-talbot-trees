module

public import HTTrees.C1ClipApply
public import HTTrees.TreeSupportQLower

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem tree_transition_of_certified_C1_row {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (root : Fin n) {k : ℕ} (hk : 3≤k) (hm : MinRankOn G Finset.univ (2*k+4))
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G (k+2) F) (hI : Intersecting F)
    (hSM : (maxStar G (k+2) : ℚ)<F.card)
    (hReplay : c1ScalarRowReplay (min (k+2) 160)=true) :
    TreeTransitionConsequence G k F.card (maxStar G (k+2)) (standardTransitionError k) := by
  apply tree_transition_of_C1 hG hk hm hF hI hSM
  intro ha
  have hm' : MinRankOn G Finset.univ (2*(k+2)) := by rwa [show 2*(k+2)=2*k+4 by omega]
  have C := tree_C1_of_certified_row hG root (show 5≤k+2 by omega) hm'
    ((by norm_num : (29/100:ℚ)≤32/100).trans ha) hReplay
  unfold c1Delta at C
  have h : 1-c1Rho=(61234/100000 : ℚ) := by norm_num [c1Rho]
  rw [h, div_div] at C
  change 1-(1/2-c1T G (k+2))/(61234/100000)+53/(100*(k+2 : ℕ))≤c1Q G (k+2)
  linarith only [C]

#print axioms tree_transition_of_certified_C1_row

end HTTrees.Exterior
