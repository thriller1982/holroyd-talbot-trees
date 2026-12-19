module

public import HTTrees.TreeLargeTemplateRestrictions
public import HTTrees.TreeLargeOrderBound
public import HTTrees.TreeSmallCentralClosing
public import HTTrees.C1TransitionApply

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

theorem tree_large_counterexample_window {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {r : ℕ} (hr : 22≤r) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true) (v : Fin n)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F)
    (hSM : (maxStar G r : ℚ)<F.card) :
    let a := c1T G r
    let Q := c1Q G r
    62≤r ∧ (362/1000:ℚ)<a ∧ a≤templateR-(35/100)/(r:ℚ) ∧
      (774/1000:ℚ)<templateQ0 a+(53/100)/(r:ℚ) ∧ templateQ0 a+(53/100)/(r:ℚ)≤Q ∧
      Q<82/100 ∧ Q<(145/100*a+75625/1000000)/(7753125/10000000)+(44/100)/(r:ℚ) ∧
      (n:ℚ)<4441/1000*(r:ℚ) := by
  let k := r-2
  have E : k+2=r := by dsimp [k]; omega
  have hm' : MinRankOn G Finset.univ (2*k+4) := by rwa [show 2*k+4=2*r by omega]
  have hR : InRange G r := ⟨by omega,fun A hA => hm A (maximalIn_univ_iff.mpr hA)⟩
  have hn : 4*r≤n := by simpa only [Fintype.card_fin] using IsTree_four_mul_le_card hG hR
  have hT := tree_transition_of_certified_C1_row (k:=k) hG v (by dsimp [k]; omega) hm'
    (by rwa [E]) hI (by rwa [E]) (by rwa [E])
  have W : ∃ d v, 1≤d ∧
      (maxStar G r : ℚ)-2*standardTransitionError (r-2)/((r-2 : ℕ)/(n : ℚ)) <
        forestTemplateNumerator G Finset.univ v r d := by
    rcases hT with O|⟨d,v,h0,h1,H⟩
    · let v : Fin n := ⟨0,by omega⟩
      refine ⟨r,v,by omega,?_⟩
      rw [forest_full_template_eq_F _ _ (by omega)]
      have A : (0:ℚ)<(k:ℚ)/(n:ℚ) := div_pos (by exact_mod_cast (show 0<k by dsimp [k]; omega))
        (by exact_mod_cast (show 0<n by omega))
      have B : (k:ℚ)/(n:ℚ)≤1 := (div_le_iff₀ (by exact_mod_cast (show 0<n by omega))).mpr
        (by simpa only [one_mul] using (show (k:ℚ)≤n by exact_mod_cast (show k≤n by dsimp [k]; omega)))
      have C : 2*standardTransitionError k≤2*standardTransitionError k/((k:ℚ)/(n:ℚ)) := by
        apply (le_div_iff₀ A).mpr
        exact (mul_le_mul_of_nonneg_left B (by unfold standardTransitionError; positivity)).trans_eq (mul_one _)
      change (F.card : ℚ)≤momentL G Finset.univ (k+2) momentF+2*standardTransitionError k at O
      change (maxStar G r : ℚ)-2*standardTransitionError k/((k:ℚ)/(n:ℚ))<_
      rw [E] at O
      linarith only [O,hSM,C]
    · refine ⟨d,v,h0,?_⟩
      change (maxStar G (k+2) : ℚ)-2*standardTransitionError k/((k:ℚ)/(n:ℚ)) <
        momentL G Finset.univ (k+2) ((1-momentX^d)*momentF)+
          momentL G (outsideClosed G Finset.univ v) (k+1) (momentX^d) at H
      rw [← vertexMomentL_eq_link_moment] at H
      change _ < forestTemplateNumerator G Finset.univ v (k+2) d at H
      rw [E] at H
      exact H
  obtain ⟨d,v,hd,h⟩ := W
  obtain ⟨r62,a0,a1,q0,q1,q2,q3⟩ := tree_large_template_R1_except_order hG hr hd hm hReplay v h
  exact ⟨r62,a0,a1,q0,q1,q2,q3,tree_large_order_bound_M2 r62 hG hm a0.le⟩

theorem tree_rank22_through61_le_maxStar {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {r : ℕ} (hr : 22≤r) (hr' : r≤61) (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : c1ScalarRowReplay (min r 160)=true)
    {F : Finset (Finset (Fin n))} (hF : UniformIndependent G r F) (hI : Intersecting F) :
    F.card≤maxStar G r := by
  by_contra! h
  have E := tree_large_counterexample_window hG hr hm hReplay ⟨0,by
    have H := hm.le_domain_card
    simp only [Finset.card_univ,Fintype.card_fin] at H
    omega⟩ hF hI (by exact_mod_cast h)
  exact (not_le_of_gt (show r<62 by omega)) E.1

#print axioms tree_large_counterexample_window
#print axioms tree_rank22_through61_le_maxStar

end HTTrees.Exterior
