module

public import HTTrees.TreeLargeCounterexampleWindow
public import HTTrees.SpectralMomentTotals

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem forest_sum_vertex_zeroth_moments {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) (r : ℕ) :
    ∑ v∈D, vertexMomentL G D v r 1 = (r:ℚ)*momentL G D r 1 := by
  change (∑ v∈D, coeff r (X*independenceSeries G (outsideClosed G D v) X*momentSubst 1)) =
    (r:ℚ)*coeff r (independenceSeries G D X*momentSubst 1)
  simp only [map_one,mul_one,← map_sum,independenceSeries_link_sum_euler,
    coeff_X_mul_forest_derivative]
  ring

/-- M2 gives a stronger size bound than needed in G5. Summing the
stars controls the normalized zeroth moment without another contraction. -/
theorem spectral_graph_G5_upper {n r : ℕ} (hr : 0<r) {G : SimpleGraph (Fin n)}
    (hG : G.IsTree) (hm : MinRankOn G Finset.univ (2*r))
    (hP : 0<c1P G r) (hQ : c1Q G r ≤ 1) (hn : (n:ℚ)<4441/1000*(r:ℚ)) :
    let η := (n:ℚ)/(r:ℚ)-4
    let b := momentL G Finset.univ r 1/c1P G r
    0 ≤ η ∧ η ≤ 45/100 ∧ b ≤ 46/10 := by
  intro η b
  have rpos : (0:ℚ)<r := by exact_mod_cast hr
  have hR : InRange G r := ⟨hr,fun A hA=>hm A (maximalIn_univ_iff.mpr hA)⟩
  have hn0 : 4*r≤n := by simpa only [Fintype.card_fin] using IsTree_four_mul_le_card hG hR
  have hn1 : (4:ℚ)*r≤n := by exact_mod_cast hn0
  have E : (4:ℚ) ≤ n/(r:ℚ) := (le_div_iff₀ rpos).mpr hn1
  have F : (n:ℚ)/r < 4441/1000 := (div_lt_iff₀ rpos).mpr hn
  refine ⟨by dsimp [η]; linarith only [E], by dsimp [η]; linarith only [F], ?_⟩
  have q : (maxStar G r:ℚ)≤c1P G r := by
    simpa only [one_mul] using (div_le_iff₀ hP).mp hQ
  have U : (r:ℚ)*momentL G Finset.univ r 1≤(n:ℚ)*c1P G r := by
    rw [← forest_sum_vertex_zeroth_moments]
    calc
      _ ≤ ∑ _v∈(Finset.univ : Finset (Fin n)), c1P G r :=
        Finset.sum_le_sum fun v _=> (vertexMomentL_one_le_star G Finset.univ v hr).trans q
      _ = _ := by simp
  have H : b ≤ (n:ℚ)/r := by
    apply (le_div_iff₀ rpos).mpr
    change momentL G Finset.univ r 1/c1P G r*(r:ℚ) ≤ (n:ℚ)
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hP).mpr (by simpa only [mul_comm _ (r:ℚ)] using U)
  linarith only [H,F]

#print axioms spectral_graph_G5_upper
end HTTrees.Exterior
