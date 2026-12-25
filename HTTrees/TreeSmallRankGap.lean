module

public import HTTrees.TreeRankFourTransition
public import HTTrees.C1ClipApply

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem tree_small_rank_template_gap {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {r d mode : ℕ} (hr : 4≤r) (hr' : r≤21) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : 5≤r → c1ScalarRowReplay (min r 160)=true)
    (v : Fin n) (hd : 1≤d) (hd' : d≤r)
    (hmode : mode<3) (hmode0 : mode=0 → d=r) :
    let P := momentL G Finset.univ r X
    let Y := vertexMomentL G Finset.univ v r 1/P
    let Q := (maxStar G r : ℚ)/P
    let M := forestTemplateNumerator G Finset.univ v r d/P
    (mode=2 → Y≤45/100) →
    (transitionSmallError r mode : ℚ) <
       (Q-M)*(if mode=1 then transitionP r*transitionEta r else transitionP r) := by
  let P := momentL G Finset.univ r X
  let Q := (maxStar G r : ℚ)/P
  let a := momentL G Finset.univ r (X*X)/P
  let Y := vertexMomentL G Finset.univ v r 1/P
  let M := forestTemplateNumerator G Finset.univ v r d/P
  change (mode=2 → Y≤45/100) → _
  intro hSmall
  have hAdm : IsAdmissible G Finset.univ (2*(r : ℤ)) := by
    intro S hS
    exact (show (2*(r : ℤ)).toNat=2*r by omega).symm ▸ hm S hS
  have Ppos : 0<P := c1P_pos hG.isAcyclic (by omega) hAdm
  have Y0 : 0≤Y := (c1_normalized_vertex_nonneg hG.isAcyclic (by omega) hAdm v).1
  have YQ : Y≤Q := c1Sigma_le_Q (by omega) Ppos v
  have Q0 := tree_Q_lower hG (by omega : 2≤r) hm
  have facts : 0≤a ∧ a≤transitionSmallA r ∧
      (29/100≤a → 1-(1/2-a)/(61234/100000)+53/(100*r)≤Q) := by
    by_cases h : r=4
    · subst r
      exact ⟨(tree_rankFour_momentBounds hG hm).2.1,(tree_rankFour_momentBounds hG hm).2.2.1,
        (tree_rankFour_momentBounds hG hm).2.2.2.2⟩
    · have R : 5≤r := by omega
      obtain ⟨⟨a0,a1⟩,_⟩ := tree_main_moments_bounds hG R hm
      refine ⟨a0,by simpa [transitionSmallA,h] using a1,?_⟩
      intro ha
      have C := tree_C1_of_certified_row hG v R hm ha (hReplay R)
      unfold c1Delta at C
      rw [show 1-c1Rho=(61234/100000:ℚ) by norm_num [c1Rho],div_div] at C
      change 1-(1/2-c1T G r)/(61234/100000)+53/(100*r)≤c1Q G r
      linarith only [C]
  exact forest_transition_small_gap hG.isAcyclic (Finset.mem_univ v) hr hr' hd hd' hAdm hmode hmode0
    Ppos Q facts.1 facts.2.1 Q0 facts.2.2 Y0 (fun _ => YQ) hSmall

#print axioms tree_small_rank_template_gap

end HTTrees.Exterior
