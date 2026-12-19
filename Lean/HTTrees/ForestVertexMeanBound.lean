module

public import HTTrees.VertexMeanBounds
public import HTTrees.ForestIsolatedRank

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

theorem forest_vertexMean_A {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r : ℕ}
    (hr : 5≤ r) (hm : IsAdmissible G D (2*r)) (hD : 4*r≤D.card) :
    momentL G D r (X^2) ≤ (38766/100000-(35/100)/(r : ℚ))*momentL G D r X := by
  let H := forestH G D (2*r)
  have HE : SmoothNN (differentialE (2*(r : ℚ)) H) := by
    apply forest_differential_lower hG D hm
    have Hd : (4 : ℚ)*r≤D.card := by exact_mod_cast hD
    push_cast
    linarith
  have Hbound := vertexMean_cap_of_dual false (coeffNN_forestH hG hm) hr (vertexMean_A_dual (by omega) HE)
  rw [momentL_eq_phi,momentL_eq_phi,pow_two,mul_assoc]
  have H₀ := phi_X_mul (r-1) (2*r-1) H
  have H₁ := phi_X_mul (r-1) (2*r-1) (X*H)
  rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at H₀ H₁
  rw [H₀,H₁]
  exact Hbound

theorem forest_vertexMean_link {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {v : V}
    {r : ℕ} (hr : 28≤ r) (hm : IsAdmissible G D (2*r)) (hv : v∈D)
    (hi : (isolatedOn G (outsideClosed G D v)).card≤3) :
    vertexMomentL G D v r X ≤ (38766/100000-(115/1000)/(r : ℚ))*vertexMomentL G D v r 1 := by
  let J := outsideClosed G D v
  let H := forestH G J (2*r-1)
  have hJ : IsAdmissible G J (2*r-1) := hm.outsideClosed hv
  have Hj : MinRankOn G J (2*r-1) := by
    exact fun A hA => (show (2*r-1 : ℤ).toNat=2*r-1 by omega) ▸ hJ A hA
  have hn := forest_card_add_isolated_ge hG Hj
  have HD : (4 : ℚ)*r-5≤(J.card : ℚ) := by
    have Hd : 4*r≤J.card+5 := by dsimp [J] at *; omega
    have HH : (4 : ℚ)*r≤(J.card : ℚ)+5 := by exact_mod_cast Hd
    linarith
  have HE : SmoothNN (differentialE (2*(r : ℚ)-4) H) := by
    apply forest_differential_lower hG J hJ
    push_cast
    linarith
  have Hbound := vertexMean_cap_of_dual true (coeffNN_forestH hG hJ) hr (vertexMean_vertex_dual hr HE)
  rw [vertexMomentL_eq_phi G D v (by omega),vertexMomentL_eq_phi G D v (by omega),one_mul,
    show ((2*r-1 : ℕ) : ℤ)=(2*r-1 : ℤ) by omega]
  exact Hbound

#print axioms forest_vertexMean_A
#print axioms forest_vertexMean_link

end HTTrees.ForestAnalytic
