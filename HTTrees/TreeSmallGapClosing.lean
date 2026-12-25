module

public import HTTrees.TreeSmallRankGap
public import HTTrees.TreeSmallSharpCuts
public import HTTrees.ExteriorAtomicT13

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

theorem smallRefinedBudget_eq_error {k I : ℕ} (hk : 2≤k) (hI : I=0 ∨ I=2) :
    smallRefinedBudget k I=(transitionSmallError (k+2) (if I=2 then 1 else 2) : ℚ) := by
  rcases hI with rfl | rfl <;> by_cases h : k=2
  · subst k; rfl
  · have H : k+2≠4 := by omega
    simp only [smallRefinedBudget,transitionSmallError,if_neg h,if_neg H,show (0:ℕ)≠2 by decide,
      show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,if_false,transitionFastChoose_eq,
      show 2*(k+2)-2=2*k+2 by omega,show k+2-2=k by omega,show 2*(k+2)-6=2*k-2 by omega,
      show k+2-5=k-3 by omega,Nat.cast_add,Nat.cast_ofNat]
  · subst k; rfl
  · have H : k+2≠4 := by omega
    simp only [smallRefinedBudget,transitionSmallError,if_neg h,if_neg H,ite_true,
      show (1:ℕ)≠0 by decide,if_false,transitionFastChoose_eq,show 2*(k+2)-4=2*k by omega,
      show k+2-4=k-2 by omega,show 2*(k+2)-6=2*k-2 by omega,show k+2-5=k-3 by omega,
      Nat.cast_add,Nat.cast_ofNat]

theorem tree_small_Q_ge_seventy {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {r : ℕ} (hr : 4≤r) (hm : MinRankOn G Finset.univ (2*r)) :
    (70/100:ℚ)≤(maxStar G r : ℚ)/momentL G Finset.univ r X := by
  let a := momentL G Finset.univ r (X*X)/momentL G Finset.univ r X
  have H := tree_Q_lower hG (by omega : 2≤r) hm
  change 1/(1+a+4/(27*((r:ℚ)-1)))≤_ at H
  apply le_trans _ H
  have ar : (4:ℚ)≤r := by exact_mod_cast hr
  have R : 0<(r:ℚ)-1 := by linarith
  by_cases h : r=4
  · subst r
    obtain ⟨_,a0,a1,_,_⟩ := tree_rankFour_momentBounds hG hm
    change 0≤a at a0
    change a≤76/274 at a1
    apply (le_div_iff₀ (by dsimp only [Nat.cast_ofNat] at *; linarith)).mpr
    norm_num
    linarith
  · obtain ⟨⟨a0,a1⟩,_⟩ := tree_main_moments_bounds hG (by omega : 5≤r) hm
    change 0≤a at a0
    change a≤38766/100000-35/(100*(r:ℚ)) at a1
    have Hratio : 4/(27*((r:ℚ)-1))≤35/(100*(r:ℚ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith
    have Hp : 0≤(4:ℚ)/(27*((r:ℚ)-1)) := by positivity
    apply (le_div_iff₀ (by linarith)).mpr
    linarith only [a1,Hratio]

theorem tree_small_zero_template_gap {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {r : ℕ} (hr : 4≤r) (hr' : r≤21) (hn : 4*r≤n) (hm : MinRankOn G Finset.univ (2*r))
    (v : Fin n)
    (hy : vertexMomentL G Finset.univ v r 1/momentL G Finset.univ r X≤45/100) :
    (transitionSmallError r 2 : ℚ)<(maxStar G r : ℚ)-vertexMomentL G Finset.univ v r 1 := by
  have adm : IsAdmissible G Finset.univ (2*(r:ℤ)) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  let P := momentL G Finset.univ r X
  have Ppos : 0<P := c1P_pos hG.isAcyclic (by omega) adm
  have hn' : 4*r≤Fintype.card (Fin n) := by simpa using hn
  have H := tree_small_normalization hG hr hn' adm
  have chk := transitionSmall_rankCheck hr hr'
  have P₀ := transitionP_pos_of_rank_check chk
  have den : (0:ℚ)<4*r-4 := by
    have R : (4:ℚ)≤r := by exact_mod_cast hr
    linarith
  have HH := (div_le_iff₀ den).mp H
  have K : 4*(r:ℚ)≤Fintype.card (Fin n) := by exact_mod_cast hn'
  have HPr : transitionP r≤P := (mul_le_mul_iff_right₀ den).mp
    (by simpa only [mul_comm] using (mul_le_mul_of_nonneg_left (sub_le_sub_right K (4:ℚ)) P₀.le).trans HH)
  have cut := (of_decide_eq_true (Bool.and_eq_true_iff.mp chk).1).1
  have S := (le_div_iff₀ Ppos).mp (tree_small_Q_ge_seventy hG hr hm)
  have Y := (div_le_iff₀ Ppos).mp hy
  linarith only [cut,HPr,S,Y]

theorem tree_small_template_scaled_gap {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {r d mode : ℕ} (hr : 4≤r) (hr' : r≤21) (hn : 4*r≤n)
    (hm : MinRankOn G Finset.univ (2*r))
    (hReplay : 5≤r → c1ScalarRowReplay (min r 160)=true)
    (v : Fin n) (hd : 1≤d) (hd' : d≤r)
    (hmode : mode<3) (hm0 : mode=0 → d=r)
    (hy : mode=2 → vertexMomentL G Finset.univ v r 1/momentL G Finset.univ r X≤45/100) :
    (transitionSmallError r mode : ℚ) <
      ((maxStar G r : ℚ)-forestTemplateNumerator G Finset.univ v r d)*
        (if mode=1 then (r-2 : ℕ)/((n : ℚ)-4) else 1) := by
  let P := momentL G Finset.univ r X
  let T := forestTemplateNumerator G Finset.univ v r d
  let S : ℚ := maxStar G r
  let E : ℚ := transitionSmallError r mode
  have adm : IsAdmissible G Finset.univ (2*(r:ℤ)) := by
    change MinRankOn G Finset.univ (2*(r:ℤ)).toNat
    simpa only [show (2*(r:ℤ)).toNat=2*r by omega] using hm
  have Ppos : 0<P := c1P_pos hG.isAcyclic (by omega) adm
  have P₀ := transitionP_pos_of_rank_check (transitionSmall_rankCheck hr hr')
  have R : (4:ℚ)≤r := by exact_mod_cast hr
  have K : 4*(r:ℚ)≤n := by exact_mod_cast hn
  have den : (0:ℚ)<4*r-4 := by linarith
  have nd : (0:ℚ)<(n:ℚ)-4 := by linarith
  have NP := tree_small_normalization hG hr (by simpa only [Fintype.card_fin] using hn) adm
  rw [Fintype.card_fin] at NP
  have H := tree_small_rank_template_gap hG hr hr' hm hReplay v hd hd' hmode hm0 hy
  change E<(S/P-T/P)*(if mode=1 then transitionP r*transitionEta r else transitionP r) at H
  rw [← sub_div] at H
  have NE : 0≤E := by unfold E; positivity
  have hP := (div_le_iff₀ den).mp NP
  by_cases h : mode=1
  · rw [if_pos h] at H ⊢
    have rr : 0<(r:ℚ)-2 := by linarith
    have A : (transitionP r*transitionEta r)/P≤(r-2 : ℕ)/((n:ℚ)-4) := by
      apply (div_le_div_iff₀ Ppos nd).mpr
      rw [transitionEta,Nat.cast_sub (by omega : 2≤r),Nat.cast_ofNat]
      have V := mul_le_mul_of_nonneg_right hP rr.le
      apply (le_of_mul_le_mul_right _ den)
      have F : transitionP r * (((r:ℚ)-2)/(4*r-4))*((n:ℚ)-4)*(4*r-4)
          = transitionP r*((n:ℚ)-4)*((r:ℚ)-2) := calc
        _ = transitionP r*((n:ℚ)-4)*(((r:ℚ)-2)/(4*r-4)*(4*r-4)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ den.ne']
      rw [F]
      simpa only [P,mul_assoc,mul_left_comm,mul_comm] using V
    rw [div_mul_eq_mul_div, mul_div_assoc] at H
    have Sp : 0<S-T := pos_of_mul_pos_left (NE.trans_lt H) (div_nonneg
      (mul_nonneg P₀.le (div_nonneg rr.le den.le)) Ppos.le)
    exact H.trans_le (mul_le_mul_of_nonneg_left A Sp.le)
  · rw [if_neg h] at H ⊢
    have A : transitionP r≤P :=
      (mul_le_mul_iff_right₀ den).mp (by simpa only [P,mul_comm] using
        (mul_le_mul_of_nonneg_left (show 4*(r:ℚ)-4≤n-4 by linarith) P₀.le).trans hP)
    rw [div_mul_eq_mul_div, mul_div_assoc] at H
    have Sp : 0<S-T := pos_of_mul_pos_left (NE.trans_lt H) (div_nonneg P₀.le Ppos.le)
    exact H.trans_le (mul_le_mul_of_nonneg_left ((div_le_iff₀ Ppos).mpr (by simpa only [one_mul] using A)) Sp.le)

#print axioms tree_small_zero_template_gap

end HTTrees.Exterior
