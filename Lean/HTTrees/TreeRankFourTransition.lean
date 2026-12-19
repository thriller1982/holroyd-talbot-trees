module

public import HTTrees.TreeRankFourMoments
public import HTTrees.TreeSupportQLower

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem tree_rankFour_momentBounds {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hm : MinRankOn G Finset.univ 8) :
    let P := momentL G Finset.univ 4 X
    let a := momentL G Finset.univ 4 (X*X)/P
    let Q := (maxStar G 4 : ℚ)/P
    0<P ∧ 0≤a ∧ a≤transitionSmallA 4 ∧
    1/(1+a+4/(27*((4:ℚ)-1)))≤Q ∧
    (29/100≤a → 1-(1/2-a)/(61234/100000)+53/(100*4)≤Q) := by
  let P := momentL G Finset.univ 4 X
  let a := momentL G Finset.univ 4 (X*X)/P
  have HRange : InRange G 4 := ⟨by decide,fun S hS => hm S (maximalIn_univ_iff.mpr hS)⟩
  have Hn := IsTree_four_mul_le_card hG HRange
  obtain ⟨_,P0,U⟩ := tree_rankFour_normalization hG Hn
  have hAdm : IsAdmissible G Finset.univ 8 := by
    intro S hS
    exact hm S hS
  have a0 : 0≤a := by
    apply div_nonneg _ P0.le
    rw [momentL_eq_phi]
    exact phi_nonneg _ _ ((coeffNN_X.mul coeffNN_X).mul (coeffNN_forestH hG.isAcyclic hAdm))
  refine ⟨P0,a0,by simpa [transitionSmallA] using U,tree_Q_lower hG (r:=4) (by decide) hm,?_⟩
  change 29/100≤a → _
  intro H
  exact False.elim ((by norm_num : ¬ (29/100:ℚ)≤76/274) (H.trans U))

theorem tree_rankFour_transition {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hm : MinRankOn G Finset.univ 8)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G 4 F) (hI : Intersecting F)
    (hSM : (maxStar G 4 : ℚ)<F.card) :
    TreeTransitionConsequence G 2 F.card (maxStar G 4) (standardTransitionError 2) := by
  rcases tree_transition_unless_single_large hG (k:=2) (by decide) hm hF hI hSM with T|⟨U,v,hU,hUf,hUi,hL⟩
  · exact T
  have E : U⊆degreeFaces G Finset.univ 4 := by
    intro A hA
    exact mem_degreeFaces.mpr ⟨Finset.subset_univ _,(hUf A hA).2,(hUf A hA).1⟩
  obtain ⟨_,a0,aU,q0,q1⟩ := tree_rankFour_momentBounds hG hm
  have C := forest_single_large_small_excluded hG.isAcyclic (v:=v) (r:=4) (by decide)
    (by decide) hm E hUi (by rwa [hU]) a0 aU q0 q1
  exact ((not_lt_of_ge C) hL).elim

#print axioms tree_rankFour_transition

end HTTrees.Exterior
