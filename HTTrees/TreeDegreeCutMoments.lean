module

public import HTTrees.TreeDegreePhiForest
public import HTTrees.TreeDegreeCapGraphRows

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

variable {V : Type} [LinearOrder V] [Fintype V]

theorem degree_link_cut_bounds {G : SimpleGraph V} (hG : G.IsAcyclic) {r : ℕ}
    (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) (v : V) :
    let H := forestH G (outsideClosed G Finset.univ v) (2*(r:ℤ)-1)
    let c := degreeCutFactor (1/(r:ℚ))
    atomicQuotaMass H (r-1) r (165/256)≤(1+c+c^2*(1+c)/2)*vertexMomentL G Finset.univ v r X ∧
    atomicQuotaMass H (r-1) r (2/3)≤(4/3+(35/100)/(r:ℚ))*vertexMomentL G Finset.univ v r X := by
  let H := forestH G (outsideClosed G Finset.univ v) (2*(r:ℤ)-1)
  have hH : CoeffNN H := coeffNN_forestH hG (hm.outsideClosed (Finset.mem_univ _))
  have T : vertexMomentL G Finset.univ v r X=phi (r-1) (2*r-1) (H*X) := by
    rw [vertexMomentL_eq_phi G Finset.univ v (by omega),show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]
    change phi (r-1) (2*r-1) (X*H)=_
    rw [mul_comm X H]
  dsimp only
  change atomicQuotaMass H _ _ _≤_ ∧ atomicQuotaMass H _ _ _≤_
  constructor
  · rw [single_dyadic_165 _ (by omega) (by omega),T,show 2*r-1=r-1+r by omega]
    exact degree_phi_cutL_mixture (r:=r) (K:=r-1) (B:=r) hr (by omega) le_rfl hH
  · rw [atomicQuotaMass_twoThirds_eq_phi _ (by omega),T,mul_comm momentR₀ H,
      show 2*r-1=r-1+r by omega]
    exact degree_phi_R0_mixture (K:=r-1) (B:=r) (by omega) (by omega) hH

set_option maxHeartbeats 1000000 in
theorem degree_link_second_normalized {G : SimpleGraph V} (hG : G.IsAcyclic) {r : ℕ}
    (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*(r:ℤ))) (v : V) :
    let Y := c1Sigma G r v
    let y := c1LinkMean G Finset.univ r 1 v
    Y*(y^2-(151/1000)/(r:ℚ))≤c1E G r v := by
  let P := c1P G r
  let A := vertexMomentL G Finset.univ v r 1
  let D := vertexMomentL G Finset.univ v r X
  let E := vertexMomentL G Finset.univ v r (X*X)
  have PP : 0<P := c1P_pos hG (by omega) hm
  have A0 : 0<A := by
    unfold A
    rw [vertexMomentL_eq_phi G Finset.univ v (by omega),one_mul,
      show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]
    have Hm : (((2*r-1:ℕ):ℤ))=2*(r:ℤ)-1 := by omega
    have Jm : IsAdmissible G (outsideClosed G Finset.univ v) (2*r-1:ℕ) := by
      rw [Hm]
      exact hm.outsideClosed (Finset.mem_univ v)
    have H0 := phi_forest_positive (k:=r-1) (M:=2*r-1) hG Jm (by omega)
    rw [Hm] at H0
    exact H0
  have R := vertexMomentL_second_lower hG (Finset.mem_univ v) (by omega : 2≤r) hm
  change D^2≤A*(E+4/(27*((r:ℚ)-1))*A) at R
  have B : (4:ℚ)/(27*((r:ℚ)-1))≤(151/1000)/(r:ℚ) := by
    have H : (62:ℚ)≤r := by exact_mod_cast hr
    apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
    linarith
  have R' : D^2≤A*(E+(151/1000)/(r:ℚ)*A) := R.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right B A0.le) E) A0.le)
  dsimp only [c1Sigma,c1LinkMean,ite_eq_left rfl,c1E]
  change A/P*((D/A)^2-(151/1000)/(r:ℚ))≤E/P
  rw [show A/P*((D/A)^2-(151/1000)/(r:ℚ))=(D^2/A-(151/1000)/(r:ℚ)*A)/P by
    field_simp [A0.ne',PP.ne'] <;> ring]
  apply div_le_div_of_nonneg_right _ PP.le
  exact sub_le_iff_le_add.mpr ((div_le_iff₀ A0).mpr (R'.trans_eq (mul_comm _ _)))

#print axioms degree_link_cut_bounds
#print axioms degree_link_second_normalized

end HTTrees.Exterior
