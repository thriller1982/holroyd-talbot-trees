module

public import HTTrees.TreeMatchingOuterMass
public import HTTrees.TreeTerminalSupportBound

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

theorem matching_four_edges_second_range {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (root : Fin n) (hr : 62≤r) (hm : MinRankOn G Finset.univ (2*r))
    (ht : (372/1000:ℚ)≤c1T G r) (ht' : c1T G r≤templateR-(35/100)/(r:ℚ))
    (hQ : c1Q G r ≤ (145/100*c1T G r+75625/1000000)/(7753125/10000000)+(48/100)/(r:ℚ)) :
    ∃ M, MatchingOn G (supportVertices G) M ∧ M.card=4 := by
  classical
  let t := c1T G r
  let δ := matchingDelta (r:ℚ) t
  let B := matchingB t δ
  let ξ := (n:ℚ)-4*r
  let X := ξ/(r:ℚ)
  let α := matchingRawAlpha (r:ℚ) ξ δ
  let g := matchingG t
  let C := matchingCore G
  let T := matchingTerminalSupports G
  let D := c1DoubleSupports G
  let A := matchingAdjusted G r
  let Z := matchingReserved G r δ
  let W := matchingUnreserved G r δ
  have rq : (62:ℚ)≤r := by exact_mod_cast hr
  have rp : (0:ℚ)<r := by linarith
  have t0 : (362/1000:ℚ)≤t := by linarith only [ht]
  have t1 : t≤templateR := ht'.trans (sub_le_self _ (by positivity))
  obtain ⟨dl,dm,du⟩ := matching_delta_bounds rq t0 ht'
  have δ0 : 0≤δ := by linarith only [dl]
  have Q : c1Q G r≤1-δ := by unfold δ matchingDelta matchingDeltaStar; linarith only [hQ]
  have ha : IsAdmissible G Finset.univ (2*(r:ℤ)) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  obtain ⟨l2,iso,deg,_⟩ := matching_support_sharp_caps hG hr ha dl (dm.trans du.le) Q t0
  rcases (matching_support_sparse_or_four hG hr ha t0 ht' hQ).2.2 with M|⟨sp,_⟩
  · exact M
  exfalso
  have hn : 4*r≤n := by
    have hR : InRange G r := ⟨by omega,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
    have H := IsTree_four_mul_le_card hG hR
    simpa only [Fintype.card_fin] using H
  have n31 : 31≤Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have n3 : 3≤Fintype.card (Fin n) := by omega
  have hn' := (tree_large_order_bound_M2 hr hG hm t0).le
  have xi0 : 0≤ξ := by
    have H : (4:ℚ)*r≤n := by exact_mod_cast hn
    dsimp [ξ]
    linarith only [H]
  have X0 : 0≤X := div_nonneg xi0 rp.le
  have g0 : 0≤g := by
    have H := (matching_second_weight_scalar ht t1 dl dm).1
    change (219/100000:ℚ)<g at H
    linarith only [H]
  have al0 : 0≤α := by unfold α matchingRawAlpha; positivity
  have clip := matching_actual_second_clip hG n3 root hr hm dl dm Q ht t1 l2 iso deg
  have outer := matching_second_outer_mass hG hr ha hn hn' δ0 (dm.trans du.le) Q t0 l2 iso deg
  have M7 (v : Fin n) (hv : v∈C) := (matching_second_core_weights hG n3 hr ha dl dm Q ht t1 l2 iso deg hv).2
  have res := matching_terminal_reserve_sum dm g0 M7
  have m3 := matching_terminal_support_bound hG hm l2 n31 sp
  simp only [Fintype.card_fin] at m3
  have tier : 2*(r:ℚ)-2*ξ-17≤(T.card:ℚ)+(3/2)*D.card := by
    have H : ((subsetEdges G (supportVertices G)).card:ℚ)≤9 := by exact_mod_cast sp
    change 2*(r:ℚ)-2*ξ+1-2*(subsetEdges G (supportVertices G)).card≤(T.card:ℚ)+(3/2)*D.card at m3
    linarith only [m3,H]
  have TB := mul_le_mul_of_nonneg_right tier (add_nonneg al0 g0)
  have excess := matching_excess_budget hG n3 root hr ha dl Q t0 t1 l2 iso deg
  have PP := c1P_pos hG.isAcyclic (by omega : 0<r) ha
  have Sd := c1_sum_d (by omega : 0<r) PP
  rw [Finset.sum_sub_distrib,Sd,Nat.cast_sub (by omega : 1≤r)] at excess
  push_cast at excess
  have Aeq : (∑ v,A v)=(∑ v∈Finset.univ \ C,A v)+(∑ v∈C,W v)+(∑ v∈C,Z v) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ C)]
    have E : (∑ v∈C,W v)=(∑ v∈C,A v)-(∑ v∈C,Z v) := by
      change (∑ v∈C,(A v-Z v))=(∑ v∈C,A v)-(∑ v∈C,Z v)
      rw [Finset.sum_sub_distrib]
    rw [E]
    ring
  change 2*(r:ℚ)*B≤((Finset.univ \ C).card:ℚ)*(B/2)+∑ v∈C,W v at clip
  let L : ℚ := ∑ s∈T,matchingBonus t δ (c1E G r (matchingTerminalCore G s))
  change ((Finset.univ \ C).card:ℚ)*(B/2)+(T.card:ℚ)*α+L+(3/2)*D.card*(α+g)≤∑ v∈Finset.univ \ C,A v at outer
  change (T.card:ℚ)*g≤L+∑ v∈C,Z v at res
  change (∑ v,A v)-((r:ℚ)-1+t)≤10/100 at excess
  have H : 2*(r:ℚ)*B+(2*r-2*ξ-17)*(α+g)≤(r:ℚ)-1+t+10/100 := by
    nlinarith only [clip,outer,res,TB,excess,Aeq]
  have Xeq : (r:ℚ)*X=ξ := by dsimp [X]; field_simp [rp.ne']
  have αeq : α=matchingAlpha (r:ℚ) t X := by
    unfold α matchingRawAlpha matchingAlpha X
    change ((5/100)*ξ+43/100)/(r:ℚ)*δ=δ*((5/100)*(ξ/(r:ℚ))+(43/100)/(r:ℚ))
    ring
  have Budget : 2*(r:ℚ)*B+(2*r-2*r*X-17)*(matchingAlpha (r:ℚ) t X+g)≤(r:ℚ)-1+t+10/100 := by
    rw [mul_assoc (2:ℚ) (r:ℚ) X,Xeq,← αeq]
    exact H
  by_cases K : t≤380/1000
  · have U := tree_large_order_bound_M2_mid hr hG hm ht
    have XU : X≤269/1000 := (div_le_iff₀ rp).mpr (by dsimp [ξ]; linarith only [U])
    exact matching_second_range_budget_impossible rq ht' X0 XU (Or.inl ⟨ht,K,rfl⟩) Budget
  · have U := tree_large_order_bound_M2_high hr hG hm (le_of_not_ge K)
    have XU : X≤131/1000 := (div_le_iff₀ rp).mpr (by dsimp [ξ]; linarith only [U])
    exact matching_second_range_budget_impossible rq ht' X0 XU (Or.inr ⟨le_of_not_ge K,t1,rfl⟩) Budget

#print axioms matching_four_edges_second_range

end HTTrees.Exterior
