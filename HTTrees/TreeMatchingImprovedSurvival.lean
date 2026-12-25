module

public import HTTrees.TreeTerminalSupportRatio
public import HTTrees.C1SupportSurvival

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

theorem matching_survival_ratio_test {r : ℚ} (hr : 62≤r) :
    r-2<c1MomentTest (2*r-2) (2*r-24) (1/(4*(r-3))) (401/1000) := by
  let ε := 1/(4*(r-3))
  let x : ℚ := 401/1000
  have ep : 0≤ε := by dsimp [ε]; exact div_nonneg (by norm_num) (by linarith)
  have eup : ε≤1/236 := by dsimp [ε]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have E := matching_gain_error_window (x:=x) (by norm_num [x]) (by norm_num [x]) ep eup
  have K : 0<r-3 := by linarith
  have B : (2*r-24)*(ε/48)≤12/1000 := by
    dsimp [ε]
    apply le_of_mul_le_mul_right _ K
    field_simp [K.ne']
    linarith only [hr]
  have F := mul_le_mul_of_nonneg_left E (show 0≤2*r-24 by linarith)
  have T : r-2+12/1000<c1MomentTest (2*r-2) (2*r-24) 0 x := by
    norm_num [c1MomentTest,c1MomentGain,c1MomentDenom,x,max_def]
    linarith only [hr]
  unfold c1MomentTest at T ⊢
  change r-2<(2*r-2)*x+(2*r-24)*c1MomentGain ε x
  rw [mul_sub] at F
  have P : (2*r-24)*c1MomentGain 0 x≤(2*r-24)*c1MomentGain ε x+12/1000 :=
    (sub_le_iff_le_add.mp (F.trans B)).trans_eq (add_comm _ _)
  have PP := T.trans_le (add_le_add (le_refl ((2*r-2)*x)) P)
  rw [← add_assoc] at PP
  exact lt_of_add_lt_add_right PP

/-- The order bound needed for the stronger M4 survival coefficient.
It applies to any induced forest with the indicated order and depth. -/
theorem matching_forest_phi_small {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {k : ℕ} (hk : 60≤k)
    (hm : IsAdmissible G D ((2*k+2 : ℕ):ℤ)) (hn : 4*k-18≤D.card) :
    phi k ((2*k+2)) (X*forestH G D ((2*k+2 : ℕ):ℤ))≤
      (401/1000)*phi k ((2*k+2)) (forestH G D ((2*k+2 : ℕ):ℤ)) := by
  let H := forestH G D ((2*k+2 : ℕ):ℤ)
  let y := phi k ((2*k+2)) (X*H)/phi k (2*k+2) H
  have kq : (60:ℚ)≤k := by exact_mod_cast hk
  have pos : 0<phi k (2*k+2) H := phi_forest_positive hG hm (by omega)
  have F := c1Moment_differential (H:=H) (coeffNN_forestH hG hm)
    (k:=k) (B:=k+2) (by omega) (by omega) (forest_differential hG D hm)
    (by simpa only [show k+(k+2)=2*k+2 by omega] using pos)
  have N := phi_nonneg k ((2*k+2)) (coeffNN_X.mul (coeffNN_forestH hG hm))
  have y0 : 0≤y := div_nonneg N pos.le
  have y1 : y≤1/2 := by
    have B := phi_slice_first_le_half (coeffNN_forestH hG hm) (k:=k) (B:=k+2) (by omega) (by omega)
    rw [show k+(k+2)=2*k+2 by omega] at B
    apply (div_le_iff₀ pos).mpr
    change 2*phi k (2*k+2) (X*H)≤phi k (2*k+2) H at B
    linarith only [B]
  have eo : 0≤1/(4*((k:ℚ)-1)) := div_nonneg (by norm_num) (by linarith)
  have nQ : 4*(k:ℚ)-18≤D.card := by
    have Q : ((4*k-18:ℕ):ℚ)≤D.card := by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 18≤4*k by omega)] at Q
    exact Q
  have small : c1MomentTest ((2*k+2)) (2*k-20) (1/(4*((k:ℚ)-1))) y≤k := by
    dsimp only at F
    rw [show k+(k+2)=2*k+2 by omega] at F
    have W : 2*(k:ℚ)-20≤(D.card:ℚ)-(2*(k:ℚ)+2) := by linarith only [nQ]
    have F' : (2*(k:ℚ)+2)*y+((D.card:ℚ)-(2*(k:ℚ)+2))*
        c1MomentGain (1/(4*((k:ℚ)-1))) y≤k := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_ofNat,y] using F
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right W (c1MomentGain_nonneg eo y0 y1))).trans F'
  have T := matching_survival_ratio_test (r:=(k:ℚ)+2) (by linarith)
  have T' : (k:ℚ)<c1MomentTest ((2*k+2)) (2*k-20) (1/(4*((k:ℚ)-1))) (401/1000) := by
    rwa [show (k:ℚ)+2-2=k by ring,show 2*((k:ℚ)+2)-2=2*k+2 by ring,
      show 2*((k:ℚ)+2)-24=2*k-20 by ring,show (k:ℚ)+2-3=k-1 by ring] at T
  exact ((div_lt_iff₀ pos).mp (c1MomentTest_above_gives_upper (hD:=by linarith) (hM:=by linarith)
    (hε:=eo) (hx0:=by norm_num) y1 small T')).le

theorem matching_forest_support_survival {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {u y : V} (hu : u∈D) (hy : y∈leavesAt G D u)
    {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G D (2*(r : ℤ)-1))
    (hi : (isolatedOn G (outsideClosed G D u)).card≤22) :
    (1000/1401:ℚ)*domainMoment G D (r-1) X≤domainMoment G (D.erase u) (r-1) X := by
  let k := r-2
  have ke : k+1=r-1 := by dsimp [k]; omega
  rw [← ke]
  let L := outsideClosed G D u
  let W := (D.erase u).erase y
  let Z (D : Finset V) := independenceSeries G D (X : ℚ⟦X⟧)
  have hk : 60≤k := by dsimp [k]; omega
  have hL : IsAdmissible G L ((2*k+2 : ℕ) : ℤ) := by
    have H := hm.outsideClosed hu
    rw [show ((2*k+2 : ℕ) : ℤ)=2*(r : ℤ)-1-1 by dsimp [k]; omega]
    exact H
  have hL' : MinRankOn G L (2*k+2) := by
    change MinRankOn G L ((↑(2*k+2 : ℕ) : ℤ).toNat) at hL
    simpa only [Int.toNat_natCast] using hL
  have T := forest_card_add_isolated_ge hG hL'
  have hn : 4*k-18≤L.card := by change (isolatedOn G L).card≤22 at hi; omega
  have H := matching_forest_phi_small hG hk hL hn
  have P₁ : phi k (2*k+2) (X*forestH G L ((2*k+2:ℕ):ℤ)) =
      coeff k (Z L*ForestAnalytic.toZ) := by
    rw [mul_comm X,forest_phi_actual_coeff G L (by omega),momentSubst_X]
  have P₀ : phi k (2*k+2) (forestH G L ((2*k+2:ℕ):ℤ))=coeff k (Z L) := by
    rw [← one_mul (forestH G L ((2*k+2:ℕ):ℤ)),mul_comm 1,
      forest_phi_actual_coeff G L (by omega),map_one,mul_one]
  rw [P₁,P₀] at H
  have a : L⊆W := by
    intro x h
    obtain ⟨hD,hne,hno⟩ := mem_outsideClosed.mp h
    have adj := (mem_leavesAt.mp hy).2.1.symm
    exact Finset.mem_erase.mpr ⟨fun hxy => hno (hxy ▸ adj),Finset.mem_erase.mpr ⟨hne,hD⟩⟩
  have hmZ : coeff k (Z L)≤coeff k (Z W) := coeff_independenceSeries_mono a k
  have Zsplit : Z D=(1+X)*Z W+X*Z L :=
    independenceSeries_leaf_neighbor G D (mem_leavesAt.mp hy).1 hu
      (mem_leavesAt.mp hy).2.1 (mem_leavesAt.mp hy).2.2 X
  have Zabs : Z (D.erase u)=(1+X)*Z W := by
    have h := mem_leavesAt.mp hy
    exact independenceSeries_isolated G _ (Finset.mem_erase.mpr ⟨h.2.1.ne,h.1⟩)
      (fun z hz hadj => (Finset.mem_erase.mp hz).1 (h.2.2 z (Finset.mem_erase.mp hz).2 hadj)) X
  have Zmul : ((1+X)*Z W)*ForestAnalytic.toZ=X*Z W := by
    rw [show ((1+X)*Z W)*ForestAnalytic.toZ=((1+X)*ForestAnalytic.toZ)*Z W by ring,toZ_cancel]
  unfold domainMoment
  rw [momentSubst_X]
  change (1000/1401:ℚ)*coeff (k+1) (Z D*ForestAnalytic.toZ)≤coeff (k+1) (Z (D.erase u)*ForestAnalytic.toZ)
  rw [Zsplit,Zabs,add_mul,Zmul,mul_assoc X,map_add,coeff_succ_X_mul,coeff_succ_X_mul]
  linarith only [H,hmZ]

#print axioms matching_survival_ratio_test
#print axioms matching_forest_phi_small
#print axioms matching_forest_support_survival

end HTTrees.Exterior
