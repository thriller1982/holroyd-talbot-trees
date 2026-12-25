module

public import HTTrees.C1ClipDomination
public import HTTrees.TreeSupportQLower
public import HTTrees.TreeBranchMomentBounds

@[expose] public section

namespace HTTrees

open ExactCover PowerSeries ForestAnalytic Exterior
open scoped PowerSeries

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem c1_closed_adjusted_budget {G : SimpleGraph V} (d e : V → ℚ) {t Δ R : ℚ}
    (hR : 0<R) (hR' : R≤1)
    (hD : ∀ v, Δ≤∑ u∈fractionalNeighbors G v,d u)
    (hE : ∀ v, t-d v≤∑ u∈fractionalNeighbors G v,e u) (v : V) :
    t+(1-R)*Δ≤∑ u∈clipClosed G v,max (d u) (e u/R) := by
  let A (u : V) := max (d u) (e u/R)
  have he (u : V) : e u≤R*A u := by
    have H := (div_le_iff₀ hR).mp (le_max_right (d u) (e u/R))
    simpa [A,mul_comm] using H
  have E := Finset.sum_le_sum (s:=fractionalNeighbors G v) (fun u _ => he u)
  rw [← Finset.mul_sum] at E
  have H := Finset.sum_le_sum (s:=fractionalNeighbors G v)
    (f:=d) (g:=A) (fun u _ => le_max_left _ _)
  have Z := mul_le_mul_of_nonneg_left ((hD v).trans H) (sub_nonneg.mpr hR')
  have V : d v≤A v := le_max_left _ _
  rw [clipClosed,Finset.sum_insert (fun h => (mem_fractionalNeighbors.mp h).ne rfl)]
  change _ ≤ A v+∑ u∈fractionalNeighbors G v,A u
  linarith only [hE v,E,Z,V]

theorem c1_support_threshold_of_coarse_Q {t Q Δ ε : ℚ} (hD0 : 0≤Δ) (hD1 : Δ<1)
    (h0 : 0≤t) (hε : 0≤ε) (hQ : Q≤1-Δ)
    (hLower : 1/(1+t+ε)≤Q) :
    Δ/(1-Δ)-ε≤t := by
  have E := (div_le_iff₀ (by linarith : 0<1+t+ε)).mp (hLower.trans hQ)
  have F : Δ≤(t+ε)*(1-Δ) := by linarith only [E]
  have C := (div_le_iff₀ (sub_pos.mpr hD1)).mpr F
  linarith only [C]

theorem tree_c1_adjusted_weight_bound {G : SimpleGraph V} (hG : G.IsTree) (root : V)
    {K : ℕ} (hm : MinRankOn G Finset.univ K) (d e : V → ℚ) {t Δ R m : ℚ}
    (hm0 : 0<m) (hR : 0<R) (hR' : R≤1)
    (hDM : t+(1-R)*Δ=2*m) (hd0 : ∀ v, 0≤d v)
    (hD : ∀ v, Δ≤∑ u∈fractionalNeighbors G v,d u)
    (hE : ∀ v, t-d v≤∑ u∈fractionalNeighbors G v,e u)
    (hOrder : let A (v : V) := max (d v) (e v/R)
      ∀ v j, (∑ u∈clipClosed G v,min (A u) m)<2*m →
      G.Adj v j → m≤A j → ∀ w, G.Adj j w → w≠v → min (A w) m<min (A v) m) :
    (K : ℚ)*(2*m)≤∑ v,max (d v) (e v/R) := by
  apply tree_C1_clipping_bound hG root hm _ hm0 (fun v => (hd0 v).trans (le_max_left _ _)) _ hOrder
  intro v
  rw [← hDM]
  exact c1_closed_adjusted_budget d e hR hR' hD hE v

#print axioms tree_c1_adjusted_weight_bound
#print axioms c1_closed_adjusted_budget
#print axioms c1_support_threshold_of_coarse_Q

end HTTrees
