module

public import HTTrees.C1RootAdapters
public import HTTrees.C1NormalizedMoments

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

/-- Exact rational test on the limiting gain, reserving 0.012 for finite-rank error. -/
theorem matching_ratio_scalar_test
    {r j i x : ℚ} (hr : 62≤r)
    (hrow : (j=1 ∧ (i=3 ∧ x=38766/100000 ∨ i=9 ∧ x=40/100 ∨
      i=15 ∧ x=41/100 ∨ i=18 ∧ x=404/1000 ∨ i=10 ∧ x=40/100)) ∨
      (j=2 ∧ (i=9 ∧ x=38766/100000 ∨ i=10 ∧ x=40/100 ∨
      i=15 ∧ x=41/100 ∨ i=18 ∧ x=398/1000))) :
    r-j+12/1000<c1MomentTest (2*r-j) (2*r-1-i) 0 x := by
  rcases hrow with ⟨rfl,h⟩|⟨rfl,h⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [c1MomentTest,c1MomentGain,c1MomentDenom,max_def] <;> linarith only [hr]
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [c1MomentTest,c1MomentGain,c1MomentDenom,max_def] <;> linarith only [hr]

theorem matching_link_mean_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) {r j i : ℕ} {x : ℚ} (hr : 62≤r)
    (hm : IsAdmissible G D (2*(r : ℤ)))
    (hI : (isolatedOn G (outsideClosed G D v)).card ≤ i)
    (hrow : (j=1 ∧ (i=3 ∧ x=38766/100000 ∨ i=9 ∧ x=40/100 ∨
      i=15 ∧ x=41/100 ∨ i=18 ∧ x=404/1000 ∨ i=10 ∧ x=40/100)) ∨
      (j=2 ∧ (i=9 ∧ x=38766/100000 ∨ i=10 ∧ x=40/100 ∨
      i=15 ∧ x=41/100 ∨ i=18 ∧ x=398/1000))) :
    c1LinkMean G D r j v<x := by
  have hj : j=1∨j=2 := hrow.imp And.left And.left
  have j2 : j≤2 := by rcases hj with rfl|rfl <;> decide
  have i18 : i≤18 := by
    rcases hrow with ⟨_,h⟩|⟨_,h⟩
    · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    · rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hx : 0≤x := by
    rcases hrow with ⟨_,h⟩|⟨_,h⟩
    · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
    · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have hxl : (38/100:ℚ)≤x := by
    rcases hrow with ⟨_,h⟩|⟨_,h⟩
    · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
    · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have hx' : x≤(1/2:ℚ) := by
    rcases hrow with ⟨_,h⟩|⟨_,h⟩
    · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
    · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have hr' : (62:ℚ)≤r := by exact_mod_cast hr
  have hrow' : ((j:ℚ)=1 ∧ ((i:ℚ)=3 ∧ x=38766/100000 ∨ (i:ℚ)=9 ∧ x=40/100 ∨
      (i:ℚ)=15 ∧ x=41/100 ∨ (i:ℚ)=18 ∧ x=404/1000 ∨ (i:ℚ)=10 ∧ x=40/100)) ∨
      ((j:ℚ)=2 ∧ ((i:ℚ)=9 ∧ x=38766/100000 ∨ (i:ℚ)=10 ∧ x=40/100 ∨
      (i:ℚ)=15 ∧ x=41/100 ∨ (i:ℚ)=18 ∧ x=398/1000)) := by exact_mod_cast hrow
  let ε := c1Epsilon (r-j)
  let y := c1LinkMean G D r j v
  obtain ⟨hy,hy',hT⟩ := c1_link_mean_constraints hG hv (by omega) hj hm
  have ep : ε=1/(4*((r:ℚ)-j-1)) := by
    dsimp [ε,c1Epsilon]
    rw [if_neg (by omega),Nat.cast_sub (by omega)]
  have jb : (j:ℚ)≤2 := by exact_mod_cast j2
  have e0 : 0≤ε := by rw [ep]; exact div_nonneg (by norm_num) (by linarith)
  have e1 : ε≤1/236 := by rw [ep]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have xSq : (38/100:ℚ)^2≤x^2 := by nlinarith only [sq_nonneg (x-38/100), mul_nonneg (sub_nonneg.mpr hxl) (show (0:ℚ)≤2*(38/100) by norm_num)]
  have p0 : 0≤(x^2-0)/3 := by rw [sub_zero]; exact div_nonneg (sq_nonneg _) (by norm_num)
  have p1 : 0≤(x^2-ε)/3 := by linarith
  have d0 : 2≤c1MomentDenom 0 x := by
    rw [c1MomentDenom,max_eq_right p0]
    nlinarith only [hxl,hx',mul_nonneg hx (sub_nonneg.mpr hx')]
  have d1 : 2≤c1MomentDenom ε x := by
    rw [c1MomentDenom,max_eq_right p1]
    nlinarith only [hxl,hx',e0,mul_nonneg hx (sub_nonneg.mpr hx')]
  have U : c1MomentDenom ε x-c1MomentDenom 0 x=ε/3 := by
    rw [c1MomentDenom,c1MomentDenom,max_eq_right p0,max_eq_right p1]
    ring
  have gain : c1MomentGain 0 x-c1MomentGain ε x≤ε/48 := by
    unfold c1MomentGain
    rw [div_sub_div _ _ (by linarith : c1MomentDenom 0 x ≠ 0) (by linarith : c1MomentDenom ε x ≠ 0)]
    rw [mul_comm (c1MomentDenom 0 x) (x*(1-x)),← mul_sub,U]
    apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
    have H := mul_le_mul_of_nonneg_right (show x*(1-x)≤1/4 by nlinarith only [sq_nonneg (x-1/2)]) (show 0≤ε/3 by positivity)
    have L := mul_le_mul_of_nonneg_right (show (4:ℚ)≤c1MomentDenom 0 x*c1MomentDenom ε x by
      exact (mul_le_mul d0 d1 (by norm_num) (by linarith)).trans_eq' (by norm_num)) (show 0≤ε/48 by positivity)
    linarith only [H,L]
  have hD : ((2*r-1-i : ℕ) : ℚ)≤((2*r-1-(isolatedOn G (outsideClosed G D v)).card : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_le_sub_left hI (2*r-1)
  have P : c1MomentTest (2*r-j : ℕ) (2*r-1-i : ℕ) ε y≤(r-j : ℕ) := by
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD (c1MomentGain_nonneg e0 hy hy'))).trans hT
  push_cast [Nat.cast_sub (show j≤2*r by omega),Nat.cast_sub (show i≤2*r-1 by omega),
    Nat.cast_sub (show 1≤2*r by omega),Nat.cast_sub (show j≤r by omega)] at P
  have ib0 : (0 : ℚ) ≤ (i : ℚ) := by positivity
  have ib : (i : ℚ) ≤ 18 := by exact_mod_cast i18
  have dr : 0≤2*(r:ℚ)-1-i := by linarith
  apply c1MomentTest_above_gives_upper (hD:=dr) (hM:=by linarith) (hε:=e0) hx hy' P
  have err : 2*(r:ℚ)*(ε/48)≤12/1000 := by
    rw [ep]
    have K : 0<(r:ℚ)-j-1 := by linarith
    apply le_of_mul_le_mul_right _ K
    field_simp [K.ne']
    linarith only [hr',jb]
  have E := mul_le_mul_of_nonneg_left gain dr
  have E' := mul_le_mul_of_nonneg_right (show 2*(r:ℚ)-1-i≤2*r by linarith) (show 0≤ε/48 by positivity)
  have S := matching_ratio_scalar_test hr' hrow'
  unfold c1MomentTest at S ⊢
  nlinarith only [S,E,E',err]


/-- The ratio table applies to the actual normalized graph weights. -/
theorem matching_weights_ratio_bound {V : Type} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {v : V} {r j i : ℕ} {x : ℚ} (hr : 62≤r)
    (hm : IsAdmissible G Finset.univ (2*(r : ℤ)))
    (hI : (isolatedOn G (outsideClosed G Finset.univ v)).card ≤ i)
    (hrow : (j=1 ∧ (i=3 ∧ x=38766/100000 ∨ i=9 ∧ x=40/100 ∨
      i=15 ∧ x=41/100 ∨ i=18 ∧ x=404/1000 ∨ i=10 ∧ x=40/100)) ∨
      (j=2 ∧ (i=9 ∧ x=38766/100000 ∨ i=10 ∧ x=40/100 ∨
      i=15 ∧ x=41/100 ∨ i=18 ∧ x=398/1000))) :
    if j=1 then c1D G r v<x*c1Sigma G r v else c1E G r v<x*c1D G r v := by
  let D : Finset V := Finset.univ
  let J := outsideClosed G D v
  let H := forestH G J ((2*r-1 : ℕ) : ℤ)
  have hc : ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 := by omega
  have hmJ : IsAdmissible G J ((2*r-1 : ℕ) : ℤ) := by
    rw [hc]
    exact hm.outsideClosed (Finset.mem_univ v)
  have p := c1P_pos hG (by omega : 0<r) hm
  have W (f : ℚ⟦X⟧) : vertexMomentL G D v r f=phi (r-1) (2*r-1) (f*H) := by
    rw [vertexMomentL_eq_phi G D v (by omega)]
  have P₀ : 0<vertexMomentL G D v r 1 := by
    rw [W,one_mul]
    exact phi_forest_positive hG hmJ (by omega)
  have P₁ : 0<vertexMomentL G D v r X := by
    rw [W]
    have S := phi_X_mul (r-2) (2*r-2) H
    rw [show r-2+1=r-1 by omega,show 2*r-2+1=2*r-1 by omega] at S
    rw [S]
    exact phi_forest_positive hG hmJ (by omega)
  have T := matching_link_mean_bound hG (Finset.mem_univ v) hr hm hI hrow
  rcases hrow.imp And.left And.left with rfl|rfl
  · rw [if_pos rfl]
    have T' : vertexMomentL G D v r X / vertexMomentL G D v r 1 < x := by
      simpa [c1LinkMean,D] using T
    dsimp only [c1Sigma,c1D]
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right ((div_lt_iff₀ P₀).mp T') p
  · rw [if_neg (by decide : (2:ℕ)≠1)]
    have T' : vertexMomentL G D v r (X*X) / vertexMomentL G D v r X < x := by
      simpa only [c1LinkMean,if_neg (by decide : (2:ℕ)≠1)] using T
    dsimp only [c1E,c1D]
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right ((div_lt_iff₀ P₁).mp T') p

#print axioms matching_link_mean_bound
#print axioms matching_weights_ratio_bound

end HTTrees.Exterior
