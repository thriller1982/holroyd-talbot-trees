module

public import HTTrees.ForestTripleUpper
public import HTTrees.TreeSmallCrossCycles

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem tree_rankFour_link_forest_coeff_order {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 16≤Fintype.card V) (hm : IsAdmissible G Finset.univ 8) (v : V)
    (hY : (45/100:ℚ)≤vertexMomentL G Finset.univ v 4 1/momentL G Finset.univ 4 X) :
    let H := forestH G (outsideClosed G Finset.univ v) 7
    4≤coeff 1 H ∧ coeff 1 H≤coeff 2 H := by
  let J := outsideClosed G Finset.univ v
  let P := momentL G Finset.univ 4 X
  have P₀ : (0:ℚ)<transitionP 4 := by decide +kernel
  have hm' : IsAdmissible G Finset.univ (2*(4 : ℤ)) := hm
  have hn' : 4*4≤Fintype.card V := hn
  have c := tree_small_normalization (r:=4) hG (by decide) hn' hm'
  have hp : transitionP 4≤P := by
    have H := (div_le_iff₀ (by norm_num : (0:ℚ)<4*4-4)).mp c
    have K : (16:ℚ)≤Fintype.card V := by exact_mod_cast hn
    have E := mul_le_mul_of_nonneg_left (sub_le_sub_right K (4:ℚ)) P₀.le
    apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℚ)<12)).mp
    simpa only [P,mul_comm,show (16:ℚ)-4=12 by norm_num,show (4:ℚ)*4-4=12 by norm_num] using E.trans H
  have ppos : 0<P := P₀.trans_le hp
  have hy : (45/100:ℚ)*transitionP 4≤((degreeFaces G J 3).card : ℚ) := by
    have E := (le_div_iff₀ ppos).mp hY
    have F : vertexMomentL G Finset.univ v 4 1=((degreeFaces G J 3).card : ℚ) := by
      change coeff 4 (X*independenceSeries G J X*momentSubst 1)=_
      rw [map_one,mul_one,← show 3+1=4 by decide,coeff_succ_X_mul,coeff_independenceSeries_X_rat]
    rw [← F]
    exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℚ)≤45/100)).trans E
  have hJ : 11≤J.card := (tree_small_link_order_of_large_star (r:=4) hG (by decide) (by decide) hn' hm' v hY).1
  have rankJ : MinRankOn G J 7 := hm.outsideClosed (Finset.mem_univ _)
  have E := forest_domainEdges_small_h hG.isAcyclic rankJ
  by_cases hh : 12≤J.card
  · refine ⟨?_,(forestH_low_coeffs_monotone_two (by decide : 2≤7) hh E).2⟩
    change 4≤coeff 1 (forestH G J 7)
    rw [← show ((7:ℕ):ℤ)=7 from rfl,forestH_coeff_at_one G J (by decide : 1≤7)]
    have H : (12:ℚ)≤J.card := by exact_mod_cast hh
    norm_num
    linarith
  have j11 : J.card=11 := by omega
  have hEdge : (domainEdges G J).card≤6 := by
    by_contra! h
    have e7 : (domainEdges G J).card=7 := by omega
    have T := degreeFaces_three_upper_with_edge_pairs G J
    rw [j11,e7] at T
    have B : (degreeFaces G J 3).card≤123 := by
      rw [show (11:ℕ).choose 3=165 by decide,show (7:ℕ).choose 2=21 by decide] at T
      omega
    have F : (123:ℚ)<45/100*transitionP 4 := by decide +kernel
    exact (not_lt_of_ge (hy.trans (by exact_mod_cast B))) F
  have hc : ((domainEdges G J).card : ℚ)≤6 := by exact_mod_cast hEdge
  change 4≤coeff 1 (forestH G J 7) ∧ coeff 1 (forestH G J 7)≤coeff 2 (forestH G J 7)
  rw [← show ((7:ℕ):ℤ)=7 from rfl,forestH_coeff_at_one G J (by decide : 1≤7),
    forestH_coeff_at_two_edges G J (by decide : 2≤7),j11]
  norm_num
  linarith

theorem tree_rankFour_link_cycle_coeff_order {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 16≤Fintype.card V) (hm : IsAdmissible G Finset.univ 8) (v : V)
    (hY : (45/100:ℚ)≤vertexMomentL G Finset.univ v 4 1/momentL G Finset.univ 4 X)
    {C : Finset V} (hC : Independent G C) (a : V→CovectorField V)
    (ha : ∀ x∉C,a x=0) (hN : ∀ x∈outsideClosed G Finset.univ v∩C,a x≠0) :
    let S := dimensionNormalize 6 (cycleSeries G (outsideClosed G Finset.univ v) a)
    4≤coeff 1 S ∧ coeff 1 S≤coeff 2 S := by
  let D := outsideClosed G Finset.univ v
  have rD : MinRankOn G D (6+1) := hm.outsideClosed (Finset.mem_univ _)
  have H := tree_rankFour_link_forest_coeff_order hG hn hm v hY
  dsimp only at H
  have hom (i : ℕ) (hi : i≤1) : 0≤coeff i (dimensionNormalize (6+1) (homologySeries G D a)) :=
    forestHomology_normalized_prefix_nonneg hG.isAcyclic (A:=Finset.univ) (Finset.subset_univ D)
      rD (by rw [Finset.card_univ]; omega) hC a ha hN (by omega)
  refine ⟨?_,normalized_cycle_monotone_of_forestH (m:=6) D a H.2 (hom 1 (by decide))⟩
  let T := dimensionNormalize (6+1) (homologySeries G D a)
  have hz : coeff 0 (ratio*T)=0 := by rw [ratio,mul_assoc,coeff_zero_X_mul]
  have E := coeff_ratio_mul_succ T 0
  rw [hz] at E
  simp only [zero_add] at E
  have K : 0≤coeff 1 (ratio*T) := E.symm ▸ hom 0 (by decide)
  rw [normalized_cycle_eq_forestH_add,map_add]
  exact H.1.trans (le_add_of_nonneg_right K)

#print axioms tree_rankFour_link_cycle_coeff_order

end HTTrees.Exterior
