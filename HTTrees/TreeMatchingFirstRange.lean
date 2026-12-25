module

public import HTTrees.TreeMatchingFirstOuterMass
public import HTTrees.TreeMatchingActualFirstClip
public import HTTrees.TreeTerminalSupportBound

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

theorem matching_four_edges_first_range {n r : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (root : Fin n) (hr : 62≤r) (hm : MinRankOn G Finset.univ (2*r))
    (ht : (362/1000:ℚ)≤c1T G r) (htU : c1T G r≤372/1000) (ht' : c1T G r≤templateR-(35/100)/(r:ℚ))
    (hQ : c1Q G r ≤ (145/100*c1T G r+75625/1000000)/(7753125/10000000)+(48/100)/(r:ℚ)) :
    ∃ M, MatchingOn G (supportVertices G) M ∧ M.card=4 := by
  classical
  let t := c1T G r
  let δ := matchingDelta (r:ℚ) t
  let B := matchingB t δ
  let ξ := (n:ℚ)-4*r
  let X := ξ/(r:ℚ)
  let α := matchingRawAlpha (r:ℚ) ξ δ
  let k : ℕ := if t≤368/1000 then 6 else 5
  let C := matchingCore G
  let T := matchingTerminalSupports G
  let D := c1DoubleSupports G
  let A := matchingAdjusted G r
  let W := matchingFirstCoreWeight G r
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
  have dstrong : (1989/10000:ℚ)<δ := by
    have H : (48/100:ℚ)/(r:ℚ)≤(48/100)/62 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) rq
    unfold δ matchingDelta matchingDeltaStar
    change t≤372/1000 at htU
    linarith only [H,htU]
  rcases (matching_support_sparse_or_four hG hr ha t0 ht' hQ).2.2 with M|⟨sp,b3⟩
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
  have al0 : 0≤α := by unfold α matchingRawAlpha; positivity
  have K : (t≤368/1000 ∧ k=6) ∨ (368/1000≤t ∧ k=5) := by
    by_cases H : t≤368/1000
    · exact Or.inl ⟨H,if_pos H⟩
    · exact Or.inr ⟨le_of_not_ge H,if_neg H⟩
  have k3 : 3≤k := by rcases K with ⟨_,h⟩|⟨_,h⟩ <;> omega
  have clip := matching_actual_first_clip hG n3 root hr hm dstrong dm Q ht htU l2 iso deg
  have outer := matching_first_outer_mass hG hr ha hn hn' δ0 (dm.trans du.le) Q ht dm K l2 iso deg
  have m3 := matching_terminal_support_bound hG hm l2 n31 sp
  simp only [Fintype.card_fin] at m3
  have tier : 2*(r:ℚ)-2*ξ-5≤(T.card:ℚ)+(3/2)*D.card := by
    have H : ((subsetEdges G (supportVertices G)).card:ℚ)≤3 := by exact_mod_cast b3 htU
    change 2*(r:ℚ)-2*ξ+1-2*(subsetEdges G (supportVertices G)).card≤(T.card:ℚ)+(3/2)*D.card at m3
    linarith only [m3,H]
  let R := matchingRareTerminal G k
  let Gd := T \ R
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have miss := matching_rare_terminal_count hG root hm k3
  simp only [Fintype.card_fin] at miss
  change (R.card:ℚ)≤2*((k:ℚ)-1)*ξ at miss
  have card : Gd.card+R.card=T.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have cq : (Gd.card:ℚ)+R.card=T.card := by exact_mod_cast card
  have t2 : max (2*(r:ℚ)-2*(k:ℚ)*ξ-5) 0≤(Gd.card:ℚ)+(3/2)*D.card := by
    apply max_le _ (by positivity)
    nlinarith only [cq,miss,tier]
  have TB := mul_le_mul_of_nonneg_right tier al0
  have TG := mul_le_mul_of_nonneg_left t2 (show (0:ℚ)≤3/1000 by norm_num)
  have excess := matching_excess_budget hG n3 root hr ha dl Q t0 t1 l2 iso deg
  have PP := c1P_pos hG.isAcyclic (by omega : 0<r) ha
  have Sd := c1_sum_d (by omega : 0<r) PP
  rw [Finset.sum_sub_distrib,Sd,Nat.cast_sub (by omega : 1≤r)] at excess
  push_cast at excess
  change (∑ v,A v)-((r:ℚ)-1+t)≤10/100 at excess
  have core : (∑ v∈C,W v)≤∑ v∈C,A v := by
    apply Finset.sum_le_sum
    intro v hv
    unfold W matchingFirstCoreWeight
    split
    · exact le_rfl
    · exact (show 0≤c1D G r v from div_nonneg
        (vertexMomentL_coeffNN hG.isAcyclic (Finset.mem_univ v) (by omega) ha coeffNN_X) PP.le).trans (le_max_left _ _)
  have Aeq : (∑ v,A v)=(∑ v∈Finset.univ \ C,A v)+(∑ v∈C,A v) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ C)]
  change 2*(r:ℚ)*B≤((Finset.univ \ C).card:ℚ)*(B/2)+∑ v∈C,W v at clip
  change ((Finset.univ \ C).card:ℚ)*(B/2)+(T.card:ℚ)*α+(Gd.card:ℚ)*(3/1000)
      +(3/2)*D.card*(α+3/1000)≤∑ v∈Finset.univ \ C,A v at outer
  have H : 2*(r:ℚ)*B+(2*r-2*ξ-5)*α+(3/1000)*max (2*r-2*(k:ℚ)*ξ-5) 0≤(r:ℚ)-1+t+10/100 := by
    nlinarith only [clip,outer,core,TB,TG,excess,Aeq]
  have Xeq : (r:ℚ)*X=ξ := by dsimp [X]; field_simp [rp.ne']
  have αeq : α=matchingAlpha (r:ℚ) t X := by
    unfold α matchingRawAlpha matchingAlpha X
    change ((5/100)*ξ+43/100)/(r:ℚ)*δ=δ*((5/100)*(ξ/(r:ℚ))+(43/100)/(r:ℚ))
    ring
  have XU : X≤441/1000 := (div_le_iff₀ rp).mpr (by dsimp [ξ]; linarith only [hn'])
  have Budget : 2*(r:ℚ)*B+(2*r-2*r*X-5)*matchingAlpha (r:ℚ) t X+
      (3/1000)*max (2*r-2*(k:ℚ)*r*X-5) 0≤(r:ℚ)-1+t+10/100 := by
    rw [mul_assoc (2:ℚ) (r:ℚ) X,Xeq,← αeq,
      show 2*(k:ℚ)*r*X=2*(k:ℚ)*ξ by rw [mul_assoc (2*(k:ℚ)) (r:ℚ) X,Xeq]]
    exact H
  have K' : (t≤368/1000 ∧ (k:ℚ)=6) ∨ (t≤372/1000 ∧ (k:ℚ)=5) := by
    rcases K with ⟨ht,h⟩|⟨_,h⟩
    · exact Or.inl ⟨ht,by exact_mod_cast h⟩
    · exact Or.inr ⟨htU,by exact_mod_cast h⟩
  exact matching_first_range_budget_impossible rq ht htU X0 XU K' Budget

#print axioms matching_four_edges_first_range

end HTTrees.Exterior
