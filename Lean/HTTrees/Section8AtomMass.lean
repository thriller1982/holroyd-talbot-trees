module

public import HTTrees.Section8HomogeneousGrid
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

namespace HTTrees.Section8

open scoped BigOperators

def chartEntry (b i j h : ℕ) : Int := (momentGrid b h)[16*i+j]?.getD 0

def chartDenominator (w : ℚ) : ℚ := (∏ v ∈ Finset.range 14, 366*(1-(v:ℚ)*w)) * 366

def chartMoment (u w : ℚ) (h : ℕ) : ℚ :=
  if h = 15 then w*(1+u)
  else ∏ v ∈ Finset.range 14, if v<h then (u-v*w)/(1-v*w) else 1

def chartMonomial (b : ℕ) (u w : ℚ) (i j : ℕ) : ℚ :=
  homogeneousWeight 15 ((b:ℚ)+1-6*u) (6*u-b) i *
  homogeneousWeight 15 (1-61*w) (61*w) j

def chartMass (b : ℕ) (u w : ℚ) (i j : ℕ) : ℚ :=
  chartMonomial b u w i j / chartDenominator w

theorem chartDenominator_pos {w : ℚ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1/61) :
    0 < chartDenominator w := by
  apply mul_pos _ (by norm_num)
  apply Finset.prod_pos
  intro v hv
  exact regular_denominator_positive (by have := Finset.mem_range.mp hv; omega) hw₀ hw₁

theorem chartMass_nonnegative (b : ℕ) {u w : ℚ}
    (hy₀ : 0 ≤ (b:ℚ)+1-6*u) (hy₁ : 0 ≤ 6*u-b) (hz₀ : 0 ≤ 1-61*w) (_hz₁ : 0 ≤ 61*w)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1/61) (i j : ℕ) :
    0 ≤ chartMass b u w i j := by
  apply div_nonneg _ (chartDenominator_pos hw₀ hw₁).le
  unfold chartMonomial homogeneousWeight
  positivity

theorem chartMoment_zero (u w : ℚ) : chartMoment u w 0 = 1 := by
  simp [chartMoment]

theorem chartMoment_evaluation (b h : ℕ) (u w : ℚ) (hh : h≤15)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1/61) :
    (∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 16,
       chartMonomial b u w i j * (chartEntry b i j h : ℚ)) =
      chartDenominator w * chartMoment u w h := by
  have E := gridEval_analyticGrid b h 15 u w
  rw [Finset.prod_range_succ] at E
  have C : gridEval 15 ((b:ℚ)+1-6*u) (6*u-b) (1-61*w) (61*w) (analyticGrid b h 15) =
      chartDenominator w * chartMoment u w h := by
    rw [E]
    by_cases H : h=15
    · subst h
      simpa only [chartDenominator,chartMoment,ite_true] using factorProduct_correction b u w
    · simpa only [chartDenominator,chartMoment,ite_eq_right H] using
        factorProduct_moment b h (by omega) u w hw₀ hw₁
  rw [← C]
  unfold gridEval
  unfold homogeneousSum
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have H := momentGridPrefix_agrees b h 15 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  change (chartEntry b i j h : ℚ) = _ at H
  rw [H]
  unfold chartMonomial
  ring

/-- Component moment vector as a nonnegative linear combination of integer
columns. The total weighted zero-th coordinate is one. -/
theorem chartMoment_mass (b h : ℕ) (u w : ℚ) (hh : h≤15)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1/61) :
    (∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 16,
       chartMass b u w i j * (chartEntry b i j h : ℚ)) = chartMoment u w h := by
  have D := (chartDenominator_pos hw₀ hw₁).ne'
  apply (mul_left_cancel₀ D)
  rw [← chartMoment_evaluation b h u w hh hw₀ hw₁,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold chartMass
  field_simp [D]

#print axioms chartMoment_evaluation
#print axioms chartMoment_mass
#print axioms chartMass_nonnegative


def atomBlock (b : ℕ) : Array (Array Int) :=
  let grids : Array (Array Int) := Array.ofFn fun h : Fin 16 => momentGrid b h
  Array.ofFn fun i : Fin 256 =>
    Array.ofFn fun h : Fin 16 => ((grids[h.val]?.getD #[])[i.val]?.getD 0)

theorem atomColumns_blocks : atomColumns = (atomBlock 0 ++ atomBlock 1) ++ atomBlock 2 := by
  change (((#[] ++ atomBlock 0) ++ atomBlock 1) ++ atomBlock 2) = _
  rw [Array.empty_append]

@[simp] theorem atomBlock_size (b : ℕ) : (atomBlock b).size = 256 := by
  simp [atomBlock]

@[simp] theorem atomColumns_size : atomColumns.size = 768 := by
  simp [atomColumns_blocks]

theorem atomColumns_get_block (b a : ℕ) (hb : b<3) (ha : a<256) :
    atomColumns[256*b+a]? = (atomBlock b)[a]? := by
  rw [atomColumns_blocks]
  have B : b=0 ∨ b=1 ∨ b=2 := by omega
  rcases B with rfl | rfl | rfl
  · rw [Array.getElem?_append_left (by simp; omega),
      Array.getElem?_append_left (by simp; omega)]
    simp
  · rw [Array.getElem?_append_left (by simp; omega),
      Array.getElem?_append_right (by simp)]
    simp
  · rw [Array.getElem?_append_right (by simp)]
    simp

theorem atomColumns_entry (b i j h : ℕ) (hb : b<3) (hi : i<16) (hj : j<16) (hh : h<16) :
    ((atomColumns[256*b+(16*i+j)]?.getD #[])[h]?.getD 0) = chartEntry b i j h := by
  have E : 16*i+j < 256 := by omega
  rw [atomColumns_get_block b _ hb E]
  simp only [atomBlock,Array.getElem?_ofFn,dite_eq_left E,dite_eq_left hh,Option.getD_some]
  rfl

#print axioms atomColumns_get_block
#print axioms atomColumns_entry


theorem factor_zero_pos (b k p q : ℕ) (hk : k≤14) (hq : q<2) :
    0 < (factor b 0 k p q : ℚ) := by
  by_cases H : k=14
  · simp [factor,H]
  · have K : (k:ℚ)≤14 := by exact_mod_cast hk
    have Q : (q:ℚ)≤1 := by exact_mod_cast (show q≤1 by omega)
    have K0 : 0≤(k:ℚ) := by positivity
    have M := mul_le_mul_of_nonneg_left Q K0
    simp only [factor,ite_eq_right H,Nat.not_lt_zero,false_and,ite_false,Int.cast_sub,
      Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
    nlinarith only [K,M]

theorem analyticGrid_positive (b k i j : ℕ) (hk : k≤15) (hi : i≤k) (hj : j≤k) :
    0 < analyticGrid b 0 k i j := by
  induction k generalizing i j with
  | zero =>
    have I : i=0 := by omega
    have J : j=0 := by omega
    simp [analyticGrid,I,J]
  | succ k ih =>
    rw [analyticGrid_step]
    let p₀ := if i≤k then 0 else 1
    let q₀ := if j≤k then 0 else 1
    have HP : p₀<2 ∧ p₀≤i ∧ i-p₀≤k := by dsimp [p₀]; split <;> omega
    have HQ : q₀<2 ∧ q₀≤j ∧ j-q₀≤k := by dsimp [q₀]; split <;> omega
    let f := fun (p q : ℕ) => if p ≤ i ∧ q ≤ j ∧ i-p ≤ k ∧ j-q ≤ k
        then (factor b 0 k p q : ℚ)*analyticGrid b 0 k (i-p) (j-q)
        else 0
    change 0 < ∑ p ∈ Finset.range 2, ∑ q ∈ Finset.range 2, f p q
    have f0 (p q : ℕ) (hq : q ∈ Finset.range 2) : 0≤f p q := by
      unfold f
      split
      · rename_i H
        exact (mul_pos (factor_zero_pos b k p q (by omega) (Finset.mem_range.mp hq))
          (ih _ _ (by omega) H.2.2.1 H.2.2.2)).le
      · exact le_rfl
    have fpos : 0 < f p₀ q₀ := by
      rw [show f p₀ q₀ = _ from ite_eq_left ⟨HP.2.1,HQ.2.1,HP.2.2,HQ.2.2⟩]
      exact mul_pos (factor_zero_pos b k p₀ q₀ (by omega) HQ.1)
        (ih _ _ (by omega) HP.2.2 HQ.2.2)
    apply Finset.sum_pos' (fun p _ => Finset.sum_nonneg (f0 p))
    refine ⟨p₀, Finset.mem_range.mpr HP.1, ?_⟩
    exact Finset.sum_pos' (f0 p₀) ⟨q₀,Finset.mem_range.mpr HQ.1,fpos⟩

theorem chartEntry_zero_pos (b i j : ℕ) (hi : i<16) (hj : j<16) : 0 < chartEntry b i j 0 := by
  have E := momentGridPrefix_agrees b 0 15 i j hi hj
  change (chartEntry b i j 0 : ℚ) = _ at E
  have H := analyticGrid_positive b 15 i j (by decide) (by omega) (by omega)
  rw [← E] at H
  exact_mod_cast H

#print axioms chartEntry_zero_pos

end HTTrees.Section8
