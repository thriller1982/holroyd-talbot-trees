module

public import HTTrees.ForestLowEdgeCoefficients
public import HTTrees.TreeSmallNormalization
public import HTTrees.ForestTransitionSmallBound
public import HTTrees.C1NormalizedMoments

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem tree_delete_forest_coeff_order {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 4≤r) (hn : 4*r≤Fintype.card V) (v : V) :
    let H := forestH G (Finset.univ.erase v) ((2*r-1 : ℕ) : ℤ)
    (1≤coeff 1 H ∧ coeff 1 H≤coeff 2 H) ∧ (5≤r → coeff 2 H≤coeff 3 H) := by
  let D := (Finset.univ : Finset V).erase v
  let m := 2*r-1
  have E : D.card=Fintype.card V-1 := by simp [D]
  have hw : (domainEdges G D).card≤2*(D.card-m)-2 := by
    have H := domainEdges_le hG.isAcyclic (D:=D)
    dsimp [m]
    omega
  refine ⟨forestH_low_coeffs_monotone_two (G:=G) (D:=D) (m:=m) (by omega) (by dsimp [m]; omega)
    (by omega),?_⟩
  intro h
  exact forestH_low_coeffs_monotone_three (G:=G) (D:=D) (m:=m) (by omega)
    (by dsimp [m]; omega) hw

theorem vertexMomentL_one_le_choose (G : SimpleGraph V) (D : Finset V) (v : V)
    {r : ℕ} (hr : 0<r) :
    vertexMomentL G D v r 1≤((outsideClosed G D v).card.choose (r-1) : ℚ) := by
  have F : vertexMomentL G D v r 1=((degreeFaces G (outsideClosed G D v) (r-1)).card : ℚ) := by
    change coeff r (X*independenceSeries G (outsideClosed G D v) X*momentSubst 1)=_
    rw [map_one,mul_one,← show r-1+1=r by omega,coeff_succ_X_mul,coeff_independenceSeries_X_rat,Nat.add_sub_cancel]
  rw [F]
  exact_mod_cast (show (degreeFaces G (outsideClosed G D v) (r-1)).card≤
      (outsideClosed G D v).card.choose (r-1) by
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card
    intro s hs
    have H := mem_degreeFaces.mp hs
    exact Finset.mem_powersetCard.mpr ⟨H.1,H.2.2⟩)

set_option maxHeartbeats 1300000 in
theorem tree_small_link_order_of_large_star {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 4≤r) (hr' : r≤21) (hn : 4*r≤Fintype.card V)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) (v : V)
    (hY : (45/100:ℚ)≤vertexMomentL G Finset.univ v r 1/momentL G Finset.univ r X) :
    let J := outsideClosed G Finset.univ v
    (2*r-1)+4≤J.card ∧ (5≤r → (2*r-1)+5≤J.card) := by
  let J := outsideClosed G Finset.univ v
  let P := momentL G Finset.univ r X
  have HP : 0<P := by
    have Hp := forestNormalization_ge_choose (G:=G) (D:=Finset.univ) (r:=r) hG.isAcyclic (by omega) hm
    have H : (0:ℚ)<((2*r-1).choose (r-1) : ℚ) := by
      exact_mod_cast Nat.choose_pos (show r-1≤2*r-1 by omega)
    exact H.trans_le Hp
  have C := tree_small_normalization hG hr hn hm
  have chk := transitionSmall_rankCheck hr hr'
  have P₀ := transitionP_pos_of_rank_check chk
  have hp : transitionP r≤P := by
    have R : (4:ℚ)≤r := by exact_mod_cast hr
    have dpos : (0:ℚ)<4*r-4 := by linarith
    have H := (div_le_iff₀ dpos).mp C
    have K : (4*(r : ℚ))≤Fintype.card V := by exact_mod_cast hn
    have E := mul_le_mul_of_nonneg_left (sub_le_sub_right K (4:ℚ)) P₀.le
    exact (mul_le_mul_iff_right₀ dpos).mp (by simpa only [mul_comm] using E.trans H)
  have H : (45/100:ℚ)*P≤vertexMomentL G Finset.univ v r 1 := (le_div_iff₀ HP).mp hY
  have Y : (45/100:ℚ)*transitionP r≤(J.card.choose (r-1) : ℚ) :=
    ((mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℚ)≤45/100)).trans H).trans
      (vertexMomentL_one_le_choose G Finset.univ v (r:=r) (by omega))
  have L (h5 : 5≤r) : (2*r-1)+5≤J.card := by
    unfold transitionSmallRankCheck at chk
    have ar := (of_decide_eq_true (Bool.and_eq_true_iff.mp chk).1).2 h5
    rw [transitionFastChoose_eq] at ar
    by_contra! lower
    have c := Nat.choose_le_choose (r-1) (show J.card≤2*r+3 by omega)
    exact (not_lt_of_ge (Y.trans (by exact_mod_cast c))) ar
  refine ⟨?_,L⟩
  by_cases h : 5≤r
  · exact (show 2*r-1+4≤2*r-1+5 by omega).trans (L h)
  · have R : r=4 := by omega
    subst r
    have F : (120:ℚ)<45/100*transitionP 4 := by decide +kernel
    change 7+4≤J.card
    by_contra! lower
    have c := Nat.choose_le_choose 3 (show J.card≤10 by omega)
    have c' : (J.card.choose 3 : ℚ)≤120 := by exact_mod_cast c
    exact (not_lt_of_ge (Y.trans c')) F

theorem tree_large_star_link_forest_coeff_order {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 5≤r) (hr' : r≤21) (hn : 4*r≤Fintype.card V)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) (v : V)
    (hY : (45/100:ℚ)≤vertexMomentL G Finset.univ v r 1/momentL G Finset.univ r X) :
    let H := forestH G (outsideClosed G Finset.univ v) ((2*r-1 : ℕ) : ℤ)
    1≤coeff 1 H ∧ coeff 1 H≤coeff 2 H := by
  let J := outsideClosed G Finset.univ v
  let m := 2*r-1
  have J5 := (tree_small_link_order_of_large_star hG (by omega) hr' hn hm v hY).2 hr
  have hRank : MinRankOn G J m := by
    have H : IsAdmissible G J (2*(r : ℤ)-1) := hm.outsideClosed (Finset.mem_univ _)
    change MinRankOn G J (2*(r : ℤ)-1).toNat at H
    rwa [show (2*(r : ℤ)-1).toNat=m by dsimp [m]; omega] at H
  exact forestH_low_coeffs_monotone_two (G:=G) (D:=J) (m:=m) (by dsimp [m]; omega)
    J5 (forest_domainEdges_small_h hG.isAcyclic hRank)

#print axioms tree_delete_forest_coeff_order
#print axioms tree_large_star_link_forest_coeff_order

end HTTrees.Exterior
