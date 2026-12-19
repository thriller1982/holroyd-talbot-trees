module

public import HTTrees.C1Bisection
public import HTTrees.C1LinkRatios

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries ExactCover
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

theorem forest_C1_link_means {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r : ℕ} (hr : 4≤r)
    (hm : IsAdmissible G D (2*(r : ℤ))) :
    let first := vertexMomentL G D v r X / vertexMomentL G D v r 1
    let next := vertexMomentL G D v r (X*X) / vertexMomentL G D v r X
    (0≤first ∧ first≤1/2) ∧ (0≤next ∧ next≤1/2) := by
  let J := outsideClosed G D v
  let H := forestH G J ((2*r-1 : ℕ) : ℤ)
  have hc : ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 := by omega
  have hmJ : IsAdmissible G J ((2*r-1 : ℕ) : ℤ) := by
    rw [hc]
    exact hm.outsideClosed hv
  have hn : CoeffNN H := coeffNN_forestH hG hmJ
  have P₀ : 0<phi (r-1) (2*r-1) H := phi_forest_positive hG hmJ (by omega)
  have P₁ : 0<phi (r-2) (2*r-2) H := phi_forest_positive hG hmJ (by omega)
  have F := phi_slice_first_le_half hn (k:=r-1) (B:=r) (by omega) (by omega)
  have N := phi_slice_first_le_half hn (k:=r-2) (B:=r) (by omega) (by omega)
  rw [show r-1+r=2*r-1 by omega] at F
  rw [show r-2+r=2*r-2 by omega] at N
  have S₀ := phi_X_mul (r-2) (2*r-2) H
  have S₁ := phi_X_mul (r-2) (2*r-2) (X*H)
  rw [show r-2+1=r-1 by omega,show 2*r-2+1=2*r-1 by omega] at S₀ S₁
  have W (f : ℚ⟦X⟧) : vertexMomentL G D v r f=phi (r-1) (2*r-1) (f*H) := by
    rw [vertexMomentL_eq_phi G D v (by omega)]
  dsimp only
  rw [W 1,W X,W (X*X),one_mul,mul_assoc X X H,S₁]
  constructor
  · exact ⟨div_nonneg (phi_nonneg _ _ (coeffNN_X.mul hn)) P₀.le,
      (div_le_iff₀ P₀).mpr (by linarith only [F])⟩
  · rw [S₀]
    exact ⟨div_nonneg (phi_nonneg _ _ (coeffNN_X.mul hn)) P₁.le,
      (div_le_iff₀ P₁).mpr (by linarith only [N])⟩

theorem forest_C1_iso_two_support_cap {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r : ℕ} (hr : 4≤r)
    (hm : IsAdmissible G D (2*(r : ℤ))) (hI : (isolatedOn G (outsideClosed G D v)).card≤2) :
    vertexMomentL G D v r (X*X) / vertexMomentL G D v r X < c1SupportRatio (r : ℚ) := by
  let y := vertexMomentL G D v r (X*X) / vertexMomentL G D v r X
  have R := (forest_C1_link_ratio hG hv hr hm).2
  have Y := (forest_C1_link_means hG hv hr hm).2
  have hr' : (4 : ℚ)≤r := by exact_mod_cast hr
  have ε0 : (0 : ℚ)≤1/(4*((r : ℚ)-3)) := div_nonneg (by norm_num) (by linarith)
  have hI' : (((isolatedOn G (outsideClosed G D v)).card : ℕ) : ℚ)≤2 := by exact_mod_cast hI
  have E := mul_le_mul_of_nonneg_right
    (show (2*(r : ℚ)-3)≤max (2*(r : ℚ)-1-(isolatedOn G (outsideClosed G D v)).card) 0 from
      le_max_of_le_left (by linarith only [hI']))
    (c1MomentGain_nonneg ε0 Y.1 Y.2)
  have P : c1MomentTest (2*r-2) (2*r-3) (1/(4*((r : ℚ)-3))) y≤(r : ℚ)-2 := by
    unfold c1MomentTest
    push_cast [Nat.cast_sub (show 2≤2*r by omega),Nat.cast_sub (show 2≤r by omega)] at R
    dsimp only [y]
    exact (add_le_add le_rfl E).trans R
  change y<c1SupportRatio (r : ℚ)
  apply c1MomentTest_above_gives_upper (hD:=by linarith) (hM:=by linarith) (hε:=ε0)
    ?_ Y.2 P (c1_support_ratio_test hr')
  unfold c1SupportRatio c1Rho
  have H := (div_le_iff₀ (show (0 : ℚ)<r by linarith)).mpr (show (44/100 : ℚ)≤(38766/100000)*r by linarith)
  linarith only [H]

#print axioms forest_C1_link_means
#print axioms forest_C1_iso_two_support_cap

end HTTrees.ForestAnalytic
