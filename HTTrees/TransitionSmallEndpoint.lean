module

public import HTTrees.TransitionSmallArithmetic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem transitionSmallRankCheck_extract {r d mode side : ℕ} {rows : Array (Array Nat)}
    (H : transitionSmallRankCheck r rows=true)
    (hd : 1≤d) (hd' : d≤r) (hm : mode<3) (hs : side<2)
    (hmode : mode=0 → d=r) (hside : side=1 → (29/100 : ℚ)≤transitionSmallA r) :
    ∃ l≤250, 0<(transitionSmallBC r d mode l).1 ∧
      (transitionSmallError r mode : ℚ)<
        transitionSmallGap r d mode side l*(if mode=1 then transitionP r*transitionEta r else transitionP r) := by
  let d0 := d-1
  have hd0 : d0+1=d := by dsimp [d0]; omega
  unfold transitionSmallRankCheck at H
  have H := (Bool.and_eq_true_iff.mp H).2
  have H := (List.all_eq_true.mp H) d0 (List.mem_range.mpr (by omega))
  have H := (List.all_eq_true.mp H) mode (List.mem_range.mpr hm)
  have H := (List.all_eq_true.mp H) side (List.mem_range.mpr hs)
  rw [hd0] at H
  have E0 : (mode == 0 && !(d == r)) = false := by
    by_cases h : mode=0
    · simp [h,hmode h]
    · simp [h]
  have E1 : (side == 1 && decide (transitionSmallA r<29/100)) = false := by
    by_cases h : side=1
    · simp [h,not_lt_of_ge (hside h)]
    · simp [h]
  rw [E0,E1] at H
  simp only [Bool.false_or] at H
  exact ⟨_, of_decide_eq_true H⟩

private theorem min_affine_end_le (L A a slope c : ℚ) (hl : L≤a) (ha : a≤A) :
    min (slope*L+c) (slope*A+c) ≤ slope*a+c := by
  by_cases h : 0≤slope
  · exact (min_le_left _ _).trans (add_le_add_left (mul_le_mul_of_nonneg_left hl h) _)
  · exact (min_le_right _ _).trans
      (add_le_add_left (mul_le_mul_of_nonpos_left ha (le_of_not_ge h)) _)

theorem transitionSmallGap_lower {r d mode l : ℕ} {Q a : ℚ}
    (hr : 4≤r) (ha : 0≤a) (hL : a≤transitionSmallL r)
    (hB : 0<(transitionSmallBC r d mode l).1)
    (hq : 1/(1+a+4/(27*((r : ℚ)-1)))≤Q) :
    transitionSmallGap r d mode 0 l ≤
      (transitionSmallBC r d mode l).1*Q-(l : ℚ)/100*a-(transitionSmallBC r d mode l).2 := by
  have hr' : (4 : ℚ)≤r := by exact_mod_cast hr
  have hD : 0 < 27*((r : ℚ)-1) := by linarith
  have ht : 0 < (1+a+4/(27*((r : ℚ)-1))) := by positivity
  have HP : 1/(1+transitionSmallL r+4/(27*((r : ℚ)-1)))≤Q :=
    (div_le_div_of_nonneg_left (by positivity) ht (by linarith)).trans hq
  have HS : (l : ℚ)/100*a≤(l : ℚ)/100*transitionSmallL r :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have HB := mul_le_mul_of_nonneg_left HP hB.le
  let B := (transitionSmallBC r d mode l).1
  let C := (transitionSmallBC r d mode l).2
  let denom := 1+transitionSmallL r+4/(27*((r : ℚ)-1))
  have HE : transitionSmallGap r d mode 0 l = B/denom-(l : ℚ)/100*transitionSmallL r-C := by
    simp [transitionSmallGap,B,C,denom]
  rw [HE]
  change B*(1/denom) ≤ B*Q at HB
  rw [div_eq_mul_inv,one_mul] at HB
  rw [div_eq_mul_inv]
  linarith only [HS,HB]

theorem transitionSmallGap_upper {r d mode l : ℕ} {Q a : ℚ}
    (hL : transitionSmallL r≤a) (hA : a≤transitionSmallA r)
    (hB : 0<(transitionSmallBC r d mode l).1)
    (hq : 1-(1/2-a)/(61234/100000)+53/(100*r)≤Q) :
    transitionSmallGap r d mode 1 l ≤
      (transitionSmallBC r d mode l).1*Q-(l : ℚ)/100*a-(transitionSmallBC r d mode l).2 := by
  let B := (transitionSmallBC r d mode l).1
  let C := (transitionSmallBC r d mode l).2
  let lam : ℚ := (l : ℚ)/100
  let q (u : ℚ) := 1-(1/2-u)/(61234/100000)+53/(100*r)
  let slope := B/(61234/100000)-lam
  let off := B*(1-(1/2)/(61234/100000)+53/(100*r))-C
  have H (u : ℚ) : B*q u-lam*u-C=slope*u+off := by dsimp [slope,off,q]; ring
  change min (B*q _-lam*_-C) (B*q _-lam*_-C) ≤ B*Q-lam*a-C
  rw [H,H]
  refine (min_affine_end_le _ _ _ _ _ hL hA).trans ?_
  rw [← H a]
  exact sub_le_sub_right (sub_le_sub_right (mul_le_mul_of_nonneg_left hq hB.le) _) _

#print axioms transitionSmallRankCheck_extract
#print axioms transitionSmallGap_lower
#print axioms transitionSmallGap_upper

end HTTrees.ForestAnalytic
