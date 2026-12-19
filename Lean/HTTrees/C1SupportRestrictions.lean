module

public import HTTrees.C1LeafHitBudget
public import HTTrees.C1SupportLocalArithmetic

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem c1_d_of_leaf_bounds {G : SimpleGraph V} (hG : G.IsAcyclic)
    {r : ℕ} (hr : 0<r) (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (hP : 0<c1P G r) {v w : V} (hw : LeafAt G w v) :
    max (c1D G r v) (c1T G r-c1E G r v)≤c1D G r w := by
  have E := c1_leaf_d_second hP hw
  have hL : w∈leavesAt G Finset.univ v := mem_leavesAt.mpr ⟨Finset.mem_univ _,hw.1,fun u _ => hw.2 u⟩
  have F := forest_support_moment_le_leaf hG hL (Finset.mem_univ v) hr hm coeffNN_X
  exact max_le (div_le_div_of_nonneg_right F hP.le) E.ge

theorem c1_support_local_C10 {G : SimpleGraph V} (hG : G.IsTree)
    {v y : V} (hy : LeafAt G y v) {r : ℕ} (hr : 3≤r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (L B : Finset V) (hyL : y∉L) (hyB : y∉B) (hLB : Disjoint L B)
    (hL : L.card≤2) (hLeaf : ∀ w∈L, LeafAt G w v) {Δ H E : ℚ}
    (hB : ∀ w∈B, G.Adj v w ∧ (∃ z : V, LeafAt G z w ∧ z≠v) ∧ Δ≤c1D G r w)
    (hH : 0<H) (hd : c1D G r v≤H*c1Sigma G r v) (he : c1E G r v≤E*c1D G r v)
    (hΔ : Δ≤c1D G r v) (hM : 0≤1+1/H-c1LeafFactorSum r L.card*E) :
    (1+1/H)*Δ+c1LeafFactorSum r L.card*max Δ (c1T G r-E*Δ)+
      c1LeafFactor r L.card*(3*(1-(2/3 : ℚ)^B.card)*Δ)≤1 := by
  let P := c1P G r
  let a := max (c1D G r v) (c1T G r-c1E G r v)
  have hP : 0<P := c1P_pos hG.isAcyclic (by omega) hm
  have hNN : 0≤c1LeafFactorSum r L.card := Finset.sum_nonneg fun j _ => c1LeafFactor_nonneg hr j
  have cut := c1_support_leaf_hit_budget hG hy hr hm L B hyL hyB hLB hL (a*P) (Δ*P)
    (fun w hw => ⟨hLeaf w hw,(le_div_iff₀ hP).mp
      (c1_d_of_leaf_bounds hG.isAcyclic (by omega) hm hP (hLeaf w hw))⟩)
    (fun w hw => ⟨(hB w hw).1,(hB w hw).2.1,(le_div_iff₀ hP).mp (hB w hw).2.2⟩)
  have K : (c1LeafFactorSum r L.card*a+c1LeafFactor r L.card*(3*(1-(2/3 : ℚ)^B.card)*Δ))*P≤
      (1-c1Sigma G r v-c1D G r v)*P := by
    have e₁ : c1Sigma G r v*P=vertexMomentL G Finset.univ v r 1 := div_mul_cancel₀ _ (ne_of_gt hP)
    have e₂ : c1D G r v*P=vertexMomentL G Finset.univ v r X := div_mul_cancel₀ _ (ne_of_gt hP)
    rw [add_mul,mul_assoc,mul_assoc,mul_assoc,sub_mul,sub_mul,one_mul,e₁,e₂]
    exact cut
  have F := (mul_le_mul_iff_left₀ hP).mp K
  have U : c1Sigma G r v+c1D G r v+
      c1LeafFactorSum r L.card*a+c1LeafFactor r L.card*(3*(1-(2/3 : ℚ)^B.card)*Δ)≤1 := by
    linarith only [F]
  exact c1_support_local_replace hH hNN hΔ hd he hM U

theorem c1_support_local_C9 {G : SimpleGraph V} (hG : G.IsTree)
    {v y : V} (hy : LeafAt G y v) {r : ℕ} (hr : 3≤r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (L : Finset V) (hyL : y∉L) (hL : L.card≤3)
    (hLeaf : ∀ w∈L, LeafAt G w v) {Δ H E : ℚ}
    (hH : 0<H) (hd : c1D G r v≤H*c1Sigma G r v) (he : c1E G r v≤E*c1D G r v)
    (hΔ : Δ≤c1D G r v) (hM : 0≤1+1/H-c1LeafFactorSum r L.card*E) :
    (1+1/H)*Δ+c1LeafFactorSum r L.card*(c1T G r-E*Δ)≤1 := by
  let P := c1P G r
  have hP : 0<P := c1P_pos hG.isAcyclic (by omega) hm
  have cut := (c1_leaves_hit_lower hG hr hm L hL ((c1T G r-c1E G r v)*P) (fun w hw =>
    ⟨hLeaf w hw,(le_div_iff₀ hP).mp (c1_leaf_d_second hP (hLeaf w hw)).ge⟩)).trans
      (c1_support_hit_without_leaf hy (fun w hw => (hLeaf w hw).1.symm) hyL (by omega))
  have K : (c1LeafFactorSum r L.card*(c1T G r-c1E G r v))*P≤
      (1-c1Sigma G r v-c1D G r v)*P := by
    have e₁ : c1Sigma G r v*P=vertexMomentL G Finset.univ v r 1 := div_mul_cancel₀ _ (ne_of_gt hP)
    have e₂ : c1D G r v*P=vertexMomentL G Finset.univ v r X := div_mul_cancel₀ _ (ne_of_gt hP)
    have e₃ : (1-c1Sigma G r v-c1D G r v)*P=P-
        vertexMomentL G Finset.univ v r 1-vertexMomentL G Finset.univ v r X := by
      rw [show (1-c1Sigma G r v-c1D G r v)*P=P-(c1Sigma G r v*P)-(c1D G r v*P) by ring,e₁,e₂]
    rw [mul_assoc,e₃]
    exact cut
  have F := (mul_le_mul_iff_left₀ hP).mp K
  have Hd := (div_le_iff₀ hH).mpr (show c1D G r v≤c1Sigma G r v*H by rw [mul_comm]; exact hd)
  have he' := mul_le_mul_of_nonneg_left (sub_le_sub_left he (c1T G r))
      (show 0≤c1LeafFactorSum r L.card from Finset.sum_nonneg (fun _ _ => c1LeafFactor_nonneg hr _))
  have Md := mul_le_mul_of_nonneg_left hΔ hM
  have E' : c1D G r v/H= (1/H)*c1D G r v := by rw [one_div,mul_comm H⁻¹,← div_eq_mul_inv]
  rw [E'] at Hd
  linarith only [F,Hd,he',Md]

#print axioms c1_support_local_C9
#print axioms c1_support_local_C10

end HTTrees.Exterior
