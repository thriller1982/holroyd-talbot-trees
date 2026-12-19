module

public import HTTrees.C1ClipLocalBounds
public import HTTrees.C1PairMoments

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1_normalized_two_neighbor_loss {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    {j v w : V} (hjv : G.Adj j v) (hjw : G.Adj j w) (hvw : v≠w) :
    c1D G r v+c1D G r w-min (c1E G r v) (c1E G r w)≤1-c1Sigma G r j := by
  let P := c1P G r
  have hp := c1P_pos hG.isAcyclic (by omega) hm
  have E := tree_two_neighbor_moment_budget hG hjv hjw hvw hr hm
  have L := div_le_div_of_nonneg_right E hp.le
  have E' (a b : ℚ) : min a b/P=min (a/P) (b/P) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right h hp.le)]
    · rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right h hp.le)]
  rw [sub_div,add_div,sub_div,E'] at L
  change _≤P/P-c1Sigma G r j at L
  rwa [div_self (ne_of_gt hp)] at L

theorem c1_center_two_neighbor_cap {D₁ D₂ E₁ E₂ σ X C : ℚ}
    (hC : C≤1) (hX₁ : X≤D₁) (hX₂ : X≤D₂)
    (hE₁ : E₁≤C*D₁) (hBudget : D₁+D₂-min E₁ E₂≤1-σ) :
    σ≤1-(2-C)*X := by
  have E := (min_le_left E₁ E₂).trans hE₁
  have U := mul_le_mul_of_nonneg_left hX₁ (sub_nonneg.mpr hC)
  linarith only [E,U,hBudget,hX₂]

theorem c1_center_rate_from_support_budget {D σ X H : ℚ}
    (hH : 0≤H) (hD : D≤H*σ) (hBudget : σ+D+X≤1) :
    D≤H*(1-X)/(1+H) := by
  apply (le_div_iff₀ (by linarith : 0<1+H)).mpr
  have E := mul_le_mul_of_nonneg_left hBudget hH
  linarith only [E,hD]

theorem c1_support_center_neighbor_cap {G : SimpleGraph V} {r : ℕ}
    (hr : 2≤r) {j y w : V} (hy : LeafAt G y j) (hw : G.Adj j w) (hwy : w≠y)
    (hp : 0<c1P G r) {X H : ℚ} (hH : 0≤H) (hD : c1D G r j≤H*c1Sigma G r j)
    (hX : X≤c1D G r w) :
    c1D G r j≤H*(1-X)/(1+H) := by
  have E₀ : neighborHitValue G j r (∅ : Finset V)=0 := by simp [neighborHitValue,Finset.sdiff_empty]
  have F := neighbor_hit_increment hr hw (S:=∅) (by simp)
  rw [E₀,zero_add,Finset.sdiff_empty,Finset.insert_empty,
    ← vertexMomentL_eq_domainMoment G Finset.univ w (by omega) PowerSeries.X] at F
  have L := c1_support_hit_without_leaf (r:=r) hy (S:={w})
    (fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hw)
    (fun h => hwy (Finset.mem_singleton.mp h).symm) (by omega)
  rw [F] at L
  have Q := div_le_div_of_nonneg_right L hp.le
  rw [sub_div,sub_div,div_self (ne_of_gt hp)] at Q
  change c1D _ _ _≤1-c1Sigma G r j-c1D G r j at Q
  exact c1_center_rate_from_support_budget hH hD (by linarith only [Q,hX])

theorem c1_adjusted_le_tau {d e R E τ : ℚ} (hd : 0≤d) (hR : 0<R)
    (he : e≤E*d) (hτ₁ : 1≤τ) (hτ₂ : E/R≤τ) :
    max d (e/R)≤τ*d := by
  apply max_le
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hτ₁ hd
  · have K := div_le_div_of_nonneg_right he hR.le
    rw [mul_comm E d,mul_div_assoc,mul_comm d] at K
    exact K.trans (mul_le_mul_of_nonneg_right hτ₂ hd)

theorem c1_neighbor_class_upper_C17 {A d σ D H τ f g Δ m τj : ℚ}
    (hH : 0≤H) (hτ : 0≤τ) (hτj : 0<τj) (hf : 0≤f)
    (hA : A≤τ*d) (hd : d≤H*σ) (hσ : σ≤1-g*Δ-f*D) (hm : m≤τj*D) :
    A≤H*τ*(1-g*Δ-f*m/τj) := by
  have N : m/τj≤D := (div_le_iff₀ hτj).mpr (by simpa only [mul_comm] using hm)
  have V := sub_le_sub_left (mul_le_mul_of_nonneg_left N hf) (1-g*Δ)
  have K := hA.trans (mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left (hσ.trans V) hH)) hτ)
  rw [← mul_div_assoc] at K
  linarith only [K]

theorem c1_deficiency_lower_update {t t₀ x e R Rh m Mh U d E : ℚ}
    (hR : 0≤R) (hRh : R≤Rh) (hRcap : Rh<1) (hE : 0≤E)
    (ht : t₀≤t) (hx : x≤m) (hm : m≤Mh) (hU : d≤U) (he : e≤E*d)
    (h16 : t<x+e+R*(m-x)) :
    (t₀-E*U-Rh*Mh)/(1-Rh)<x := by
  have Q : e≤E*U := he.trans (mul_le_mul_of_nonneg_left hU hE)
  have K : R*(m-x)≤Rh*(Mh-x) :=
    mul_le_mul hRh (sub_le_sub_right hm _) (sub_nonneg.mpr hx) (hR.trans hRh)
  apply (div_lt_iff₀ (sub_pos.mpr hRcap)).mpr
  linarith only [h16,ht,Q,K]

#print axioms c1_normalized_two_neighbor_loss
#print axioms c1_support_center_neighbor_cap
#print axioms c1_neighbor_class_upper_C17
#print axioms c1_deficiency_lower_update

end HTTrees.Exterior
