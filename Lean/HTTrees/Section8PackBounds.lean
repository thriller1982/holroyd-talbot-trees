module

public import HTTrees.Section8PackedColumns
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

namespace HTTrees.Section8

open scoped BigOperators

theorem factor_abs_le (b h k p q : ℕ) (hb : b<3) (hk : k≤14)
    (hp : p<2) (hq : q<2) : |(factor b h k p q : ℚ)|≤512 := by
  have B : (b:ℚ)≤2 := by exact_mod_cast (show b≤2 by omega)
  have K : (k:ℚ)≤14 := by exact_mod_cast hk
  have P : (p:ℚ)≤1 := by exact_mod_cast (show p≤1 by omega)
  have Q : (q:ℚ)≤1 := by exact_mod_cast (show q≤1 by omega)
  have B0 : 0≤(b:ℚ) := by positivity
  have P0 : 0≤(p:ℚ) := by positivity
  have K0 : 0≤(k:ℚ) := by positivity
  have Q0 : 0≤(q:ℚ) := by positivity
  have KQ : (k:ℚ)*q≤14 := (mul_le_of_le_one_right K0 Q).trans K
  have KQ0 : 0≤(k:ℚ)*q := mul_nonneg K0 Q0
  have BPQ : (6+(b:ℚ)+p)*q≤9 := (mul_le_of_le_one_right (by positivity) Q).trans (by linarith)
  have BPQ0 : 0≤(6+(b:ℚ)+p)*q := by positivity
  unfold factor
  split
  · split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  · split <;> push_cast <;> rw [abs_le] <;> constructor <;> nlinarith only [KQ,KQ0,B,P,B0,P0]

theorem analyticGrid_abs_le (b h k i j : ℕ) (hb : b<3) (hk : k≤15) :
    |analyticGrid b h k i j|≤(2048:ℚ)^k := by
  induction k generalizing i j with
  | zero =>
    simp only [analyticGrid,pow_zero]
    split <;> norm_num
  | succ k ih =>
    rw [analyticGrid_step]
    let B : ℚ := 512*2048^k
    let f (p q : ℕ) : ℚ := if p≤i ∧ q≤j ∧ i-p≤k ∧ j-q≤k then
      (factor b h k p q:ℚ)*analyticGrid b h k (i-p) (j-q) else 0
    change |∑ p ∈ Finset.range 2, ∑ q ∈ Finset.range 2, f p q|≤_
    have H (p q : ℕ) (hp : p∈Finset.range 2) (hq : q∈Finset.range 2) : |f p q| ≤ B := by
      unfold f
      split
      · rw [abs_mul]
        exact mul_le_mul (factor_abs_le b h k p q hb (by omega)
          (Finset.mem_range.mp hp) (Finset.mem_range.mp hq)) (ih _ _ (by omega))
          (abs_nonneg _) (by norm_num)
      · rw [abs_zero]
        dsimp [B]
        positivity
    calc
      _ ≤ ∑ p ∈ Finset.range 2, |∑ q ∈ Finset.range 2, f p q| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Finset.range 2, ∑ _q ∈ Finset.range 2, B := by
        apply Finset.sum_le_sum
        intro p hp
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (H p · hp))
      _ = _ := by simp [B,pow_succ]; ring

theorem momentGrid_entry_abs_le (b h a : ℕ) (hb : b<3) (ha : a<256) :
    |(momentGrid b h)[a]?.getD 0| ≤ (2:Int)^165 := by
  have E := momentGridPrefix_agrees b h 15 (a/16) (a%16) (by omega) (by omega)
  have E' : 16*(a/16)+a%16=a := by omega
  rw [E'] at E
  have E'' : ((momentGrid b h)[a]?.getD 0:ℚ)=_ := E
  have H := analyticGrid_abs_le b h 15 (a/16) (a%16) hb (by decide)
  rw [← E'',show (2048:ℚ)^15=(2:ℚ)^165 by rw [show (2048:ℚ)=2^11 by norm_num,← pow_mul]] at H
  exact_mod_cast H

#print axioms momentGrid_entry_abs_le

end HTTrees.Section8
