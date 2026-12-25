module

public import HTTrees.TreeSmallCrossCoefficients
public import HTTrees.CycleCoefficientMonotone

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem tree_delete_cycle_coeff_order {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 4≤r) (hn : 4*r≤Fintype.card V) (hm : MinRankOn G Finset.univ (2*r))
    (v : V) {C : Finset V} (hC : Independent G C) (a : V→CovectorField V)
    (ha : ∀ x∉C,a x=0) (hN : ∀ x∈Finset.univ.erase v∩C,a x≠0) :
    let S := dimensionNormalize (2*r-2) (cycleSeries G (Finset.univ.erase v) a)
    (1≤coeff 1 S ∧ coeff 1 S≤coeff 2 S) ∧ (5≤r → coeff 2 S≤coeff 3 S) := by
  let D := (Finset.univ : Finset V).erase v
  let m := 2*r-2
  have E : m+1=2*r-1 := by dsimp [m]; omega
  have rD : MinRankOn G D (m+1) := by simpa only [D,E] using hm.erase v
  have H := tree_delete_forest_coeff_order hG hr hn v
  dsimp only at H
  rw [← E] at H
  have hom (i : ℕ) (hi : i≤2) : 0≤coeff i (dimensionNormalize (m+1) (homologySeries G D a)) :=
    forestHomology_normalized_prefix_nonneg hG.isAcyclic (A:=Finset.univ) (Finset.subset_univ D)
      rD (by rw [Finset.card_univ]; omega) hC a ha hN (by omega)
  exact ⟨⟨normalized_cycle_first_ge_one D a H.1.1 (hom 0 (by decide)),
    normalized_cycle_monotone_of_forestH D a H.1.2 (hom 1 (by decide))⟩,
    fun h => normalized_cycle_monotone_of_forestH D a (H.2 h) (hom 2 (by decide))⟩

theorem tree_large_star_link_cycle_coeff_order {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 5≤r) (hr' : r≤21) (hn : 4*r≤Fintype.card V)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ))) (v : V)
    (hY : (45/100:ℚ)≤vertexMomentL G Finset.univ v r 1/momentL G Finset.univ r X)
    {C : Finset V} (hC : Independent G C) (a : V→CovectorField V)
    (ha : ∀ x∉C,a x=0) (hN : ∀ x∈outsideClosed G Finset.univ v∩C,a x≠0) :
    let S := dimensionNormalize (2*r-2) (cycleSeries G (outsideClosed G Finset.univ v) a)
    1≤coeff 1 S ∧ coeff 1 S≤coeff 2 S := by
  let D := outsideClosed G Finset.univ v
  let m := 2*r-2
  have E : m+1=2*r-1 := by dsimp [m]; omega
  have rD : MinRankOn G D (m+1) := by
    have H := hm.outsideClosed (Finset.mem_univ v)
    change MinRankOn G D (2*(r : ℤ)-1).toNat at H
    simpa only [E,show (2*(r : ℤ)-1).toNat=2*r-1 by omega] using H
  have H := tree_large_star_link_forest_coeff_order hG hr hr' hn hm v hY
  dsimp only at H
  rw [← E] at H
  have hom (i : ℕ) (hi : i≤1) : 0≤coeff i (dimensionNormalize (m+1) (homologySeries G D a)) :=
    forestHomology_normalized_prefix_nonneg hG.isAcyclic (A:=Finset.univ) (Finset.subset_univ D)
      rD (by rw [Finset.card_univ]; omega) hC a ha hN (by omega)
  exact ⟨normalized_cycle_first_ge_one D a H.1 (hom 0 (by decide)),
    normalized_cycle_monotone_of_forestH D a H.2 (hom 1 (by decide))⟩

#print axioms tree_delete_cycle_coeff_order
#print axioms tree_large_star_link_cycle_coeff_order

end HTTrees.Exterior
