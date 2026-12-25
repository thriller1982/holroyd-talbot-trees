module

public import HTTrees.C1GridExtraction
public import HTTrees.TreeSupportQLower

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem large_order_M2_test {r : ℚ} (hr : 62≤r) :
    r-1<c1MomentTest (2*r-1) (2441/1000*r) (1/(4*(r-2))) (362/1000) := by
  let ε : ℚ := 1/(4*(r-2))
  let a : ℚ := 362/1000
  have K : 0<r-2 := by linarith
  have ep : 0≤ε := by dsimp [ε]; exact div_nonneg (by norm_num) (by linarith)
  have en : ε≤1/240 := by
    dsimp [ε]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have ea : 0≤(a^2-ε)/3 := by dsimp [a]; norm_num; linarith
  have D : 0<c1MomentDenom ε a := c1MomentDenom_pos ep (by norm_num [a]) (by norm_num [a])
  unfold c1MomentTest c1MomentGain
  change r-1<(2*r-1)*a+2441/1000*r*(a*(1-a)/c1MomentDenom ε a)
  rw [← mul_div_assoc]
  have H : r-1-(2*r-1)*a<2441/1000*r*(a*(1-a))/c1MomentDenom ε a := by
    apply (lt_div_iff₀ D).mpr
    rw [c1MomentDenom,max_eq_right ea]
    apply lt_of_mul_lt_mul_right _ K.le
    dsimp [a,ε]
    field_simp [K.ne']
    have T := sq_nonneg (r-62)
    nlinarith only [hr,T]
  rw [← mul_div_assoc]
  linarith only [H]

theorem tree_large_order_of_test {n r : ℕ} (hr : 62≤r)
    {G : SimpleGraph (Fin n)} (hG : G.IsTree) (hm : MinRankOn G Finset.univ (2*r))
    {a₀ c : ℚ} (ha₀ : 0≤a₀) (hc : 0≤c) (hc' : c≤3)
    (ha : a₀≤c1T G r)
    (hTest : (r:ℚ)-1<c1MomentTest (2*r-1) (c*r) (1/(4*((r:ℚ)-2))) a₀) :
    (n:ℚ)<(2+c)*(r:ℚ) := by
  let D : Finset (Fin n) := Finset.univ
  let H := forestH G D (2*(r:ℤ))
  let ε : ℚ := 1/(4*((r:ℚ)-2))
  let a := c1T G r
  have hr' : (62:ℚ)≤r := by exact_mod_cast hr
  have ep : 0≤ε := by dsimp [ε]; exact div_nonneg (by norm_num) (by linarith)
  have hR : InRange G r := ⟨by omega,fun A hA => hm A (maximalIn_univ_iff.mpr hA)⟩
  have hn : 4*r≤n := by simpa only [Fintype.card_fin] using IsTree_four_mul_le_card hG hR
  have adm : IsAdmissible G D (2*(r:ℤ)) := by
    change MinRankOn G D (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  have hp := c1P_pos hG.isAcyclic (by omega : 0<r) adm
  have hn' : 4*(r:ℚ)≤n := by exact_mod_cast hn
  have V (f : ℚ⟦X⟧) : momentL G D r (X*f)=phi (r-1) (2*r-1) (f*H) := by
    rw [momentL_eq_phi,mul_assoc]
    have E := phi_X_mul (r-1) (2*r-1) (f*H)
    rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at E
    exact E
  have P₀ := V 1
  rw [mul_one,one_mul] at P₀
  have Ppos : 0<phi (r-1) (r-1+r) H := by rwa [show r-1+r=2*r-1 by omega,← P₀]
  have F := c1Moment_differential (coeffNN_forestH hG.isAcyclic adm)
    (k:=r-1) (B:=r) (by omega) (by omega) (forest_differential hG.isAcyclic D adm) Ppos
  dsimp only at F
  rw [show r-1+r=2*r-1 by omega,← P₀,← V X] at F
  have F' : c1MomentTest (2*(r:ℚ)-1) ((n:ℚ)-2*r) ε a≤(r:ℚ)-1 := by
    unfold c1MomentTest ε a c1T c1P
    rw [show ((2*r-1 : ℕ):ℚ)=2*(r:ℚ)-1 by push_cast [Nat.cast_sub (by omega : 1≤2*r)]; ring,
      show ((r-1 : ℕ):ℚ)=(r:ℚ)-1 by push_cast [Nat.cast_sub (by omega : 1≤r)]; ring] at F
    simp only [D,Finset.card_univ,Fintype.card_fin] at F
    push_cast at F
    rwa [show ((r:ℚ)-1-1)=(r:ℚ)-2 by ring] at F
  have Hnn : CoeffNN H := coeffNN_forestH hG.isAcyclic adm
  have Ha : a≤1/2 := by
    have B := phi_slice_first_le_half Hnn (k:=r-1) (B:=r) (by omega) (by omega)
    rw [show r-1+r=2*r-1 by omega,← P₀,← V X] at B
    apply (div_le_iff₀ hp).mpr
    dsimp only [a,c1T,c1P,D] at *
    linarith only [B]
  by_contra! h
  have Q : c1MomentTest (2*(r:ℚ)-1) (c*(r:ℚ)) ε a≤(r:ℚ)-1 := by
    unfold c1MomentTest at *
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (c1MomentGain_nonneg ep (by linarith) Ha))).trans F'
  have A := c1MomentTest_above_gives_upper (hD:=mul_nonneg hc (by positivity)) (hM:=by nlinarith only [hr', mul_nonneg (sub_nonneg.mpr hc') (show (0:ℚ)≤r by linarith)])
    (hε:=ep) (hx0:=ha₀) Ha Q hTest
  exact (not_lt_of_ge ha) A

theorem tree_large_order_bound_M2 {n r : ℕ} (hr : 62≤r)
    {G : SimpleGraph (Fin n)} (hG : G.IsTree) (hm : MinRankOn G Finset.univ (2*r))
    (ha : (362/1000:ℚ)≤c1T G r) : (n:ℚ)<4441/1000*(r:ℚ) := by
  have R : (62:ℚ)≤r := by exact_mod_cast hr
  have B := tree_large_order_of_test hr hG hm (by norm_num) (by norm_num) (by norm_num) ha (large_order_M2_test R)
  norm_num at B ⊢
  exact B

theorem large_order_M2_mid_test {r : ℚ} (hr : 62≤r) :
    r-1<c1MomentTest (2*r-1) (2269/1000*r) (1/(4*(r-2))) (372/1000) := by
  let ε : ℚ := 1/(4*(r-2))
  let a : ℚ := 372/1000
  have K : 0<r-2 := by linarith
  have ep : 0≤ε := by dsimp [ε]; exact div_nonneg (by norm_num) (by linarith)
  have en : ε≤1/240 := by
    dsimp [ε]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have ea : 0≤(a^2-ε)/3 := by dsimp [a]; norm_num; linarith
  have D : 0<c1MomentDenom ε a := c1MomentDenom_pos ep (by norm_num [a]) (by norm_num [a])
  unfold c1MomentTest c1MomentGain
  change r-1<(2*r-1)*a+2269/1000*r*(a*(1-a)/c1MomentDenom ε a)
  rw [← mul_div_assoc]
  have H : r-1-(2*r-1)*a<2269/1000*r*(a*(1-a))/c1MomentDenom ε a := by
    apply (lt_div_iff₀ D).mpr
    rw [c1MomentDenom,max_eq_right ea]
    apply lt_of_mul_lt_mul_right _ K.le
    dsimp [a,ε]
    field_simp [K.ne']
    have T := sq_nonneg (r-62)
    nlinarith only [hr,T]
  rw [← mul_div_assoc]
  linarith only [H]

theorem tree_large_order_bound_M2_mid {n r : ℕ} (hr : 62≤r)
    {G : SimpleGraph (Fin n)} (hG : G.IsTree) (hm : MinRankOn G Finset.univ (2*r))
    (ha : (372/1000:ℚ)≤c1T G r) : (n:ℚ)<4269/1000*(r:ℚ) := by
  have R : (62:ℚ)≤r := by exact_mod_cast hr
  have B := tree_large_order_of_test hr hG hm (by norm_num) (by norm_num) (by norm_num) ha (large_order_M2_mid_test R)
  norm_num at B ⊢
  exact B

theorem large_order_M2_high_test {r : ℚ} (hr : 62≤r) :
    r-1<c1MomentTest (2*r-1) (2131/1000*r) (1/(4*(r-2))) (380/1000) := by
  let ε : ℚ := 1/(4*(r-2))
  let a : ℚ := 380/1000
  have K : 0<r-2 := by linarith
  have ep : 0≤ε := by dsimp [ε]; exact div_nonneg (by norm_num) (by linarith)
  have en : ε≤1/240 := by
    dsimp [ε]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have ea : 0≤(a^2-ε)/3 := by dsimp [a]; norm_num; linarith
  have D : 0<c1MomentDenom ε a := c1MomentDenom_pos ep (by norm_num [a]) (by norm_num [a])
  unfold c1MomentTest c1MomentGain
  change r-1<(2*r-1)*a+2131/1000*r*(a*(1-a)/c1MomentDenom ε a)
  rw [← mul_div_assoc]
  have H : r-1-(2*r-1)*a<2131/1000*r*(a*(1-a))/c1MomentDenom ε a := by
    apply (lt_div_iff₀ D).mpr
    rw [c1MomentDenom,max_eq_right ea]
    apply lt_of_mul_lt_mul_right _ K.le
    dsimp [a,ε]
    field_simp [K.ne']
    have T := sq_nonneg (r-62)
    nlinarith only [hr,T]
  rw [← mul_div_assoc]
  linarith only [H]

theorem tree_large_order_bound_M2_high {n r : ℕ} (hr : 62≤r)
    {G : SimpleGraph (Fin n)} (hG : G.IsTree) (hm : MinRankOn G Finset.univ (2*r))
    (ha : (380/1000:ℚ)≤c1T G r) : (n:ℚ)<4131/1000*(r:ℚ) := by
  have R : (62:ℚ)≤r := by exact_mod_cast hr
  have B := tree_large_order_of_test hr hG hm (by norm_num) (by norm_num) (by norm_num) ha (large_order_M2_high_test R)
  norm_num at B ⊢
  exact B

#print axioms tree_large_order_bound_M2
#print axioms tree_large_order_bound_M2_mid
#print axioms tree_large_order_bound_M2_high

end HTTrees.Exterior
