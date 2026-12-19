module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HTTrees

open Polynomial

/-- Prefix weight for k/2^d, with the success branch placed first.
The definition remains saturated at 1 for k beyond its natural range. -/
noncomputable def dyadicPrefixPoly : ℕ → ℕ → ℤ[X]
  | 0, k => if k = 0 then 0 else 1
  | d+1, k =>
    if k ≤ 2^d then X * dyadicPrefixPoly d k
    else X + (1-X) * dyadicPrefixPoly d (k-2^d)

@[simp] theorem dyadicPrefixPoly_zero (d : ℕ) : dyadicPrefixPoly d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [dyadicPrefixPoly,ih]

@[simp] theorem dyadicPrefixPoly_full (d : ℕ) : dyadicPrefixPoly d (2^d) = 1 := by
  induction d with
  | zero => simp [dyadicPrefixPoly]
  | succ d ih =>
    have h : ¬ 2^(d+1) ≤ (2 : ℕ)^d := by
      rw [pow_succ]
      have hp := pow_pos (by decide : 0 < (2 : ℕ)) d
      omega
    have h' : (2 : ℕ)^(d+1)-(2 : ℕ)^d = 2^d := by rw [pow_succ]; omega
    rw [dyadicPrefixPoly,ite_eq_right h,h',ih]
    ring

/-- The probability agrees when a dyadic point is written at twice its
original denominator. -/
theorem dyadicPrefixPoly_refine (d k : ℕ) :
    dyadicPrefixPoly (d+1) (2*k) = dyadicPrefixPoly d k := by
  induction d generalizing k with
  | zero =>
    by_cases h : k = 0
    · simp [h]
    · have h' : ¬ 2*k ≤ (2 : ℕ)^0 := by simp; omega
      have h'' : 2*k-1 ≠ 0 := by omega
      have h₀ : ¬ 2*k ≤ 1 := by simpa using h'
      change (if 2*k ≤ 1 then X * dyadicPrefixPoly 0 (2*k)
        else X + (1-X) * dyadicPrefixPoly 0 (2*k-1)) = dyadicPrefixPoly 0 k
      simp only [h₀,dyadicPrefixPoly,h'',h,ite_false,mul_one]
      ring
  | succ d ih =>
    by_cases h : k ≤ 2^d
    · have h' : 2*k ≤ (2 : ℕ)^(d+1) := by rw [pow_succ]; omega
      rw [dyadicPrefixPoly,ite_eq_left h',ih,dyadicPrefixPoly,ite_eq_left h]
    · have h' : ¬ 2*k ≤ (2 : ℕ)^(d+1) := by rw [pow_succ]; omega
      have he : 2*k-(2 : ℕ)^(d+1) = 2*(k-2^d) := by rw [pow_succ]; omega
      rw [dyadicPrefixPoly,ite_eq_right h',he,ih,dyadicPrefixPoly,ite_eq_right h]

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

noncomputable def dyadicPrefixMass (t : R) (d k : ℕ) : R :=
  eval₂ (Int.castRingHom R) t (dyadicPrefixPoly d k)

theorem dyadicPrefixMass_succ (t : R) (d k : ℕ) :
    dyadicPrefixMass t (d+1) k =
      if k ≤ 2^d then t * dyadicPrefixMass t d k else t + (1-t) * dyadicPrefixMass t d (k-2^d) := by
  unfold dyadicPrefixMass
  rw [dyadicPrefixPoly]
  split <;> simp [eval₂_add,eval₂_mul,eval₂_sub]

theorem dyadicPrefixMass_bounds {t : R} (ht : 0 ≤ t) (h1 : t ≤ 1) (d k : ℕ) :
    0 ≤ dyadicPrefixMass t d k ∧ dyadicPrefixMass t d k ≤ 1 := by
  have hq : 0 ≤ 1-t := sub_nonneg.mpr h1
  induction d generalizing k with
  | zero => unfold dyadicPrefixMass; simp only [dyadicPrefixPoly]; split <;> simp
  | succ d ih =>
    rw [dyadicPrefixMass_succ]
    split
    · exact ⟨mul_nonneg ht (ih k).1,
        (mul_le_of_le_one_right ht (ih k).2).trans h1⟩
    · refine ⟨add_nonneg ht (mul_nonneg hq (ih _).1),?_⟩
      calc
        _ ≤ t + (1-t) := add_le_add_right (mul_le_of_le_one_right hq (ih _).2) _
        _ = 1 := by ring

/-- Monotonicity allows each closed dyadic certificate box to use an endpoint
instead of the unknown cut itself. -/
theorem dyadicPrefixMass_mono {t : R} (ht : 0 ≤ t) (h1 : t ≤ 1) (d : ℕ) :
    Monotone (dyadicPrefixMass t d) := by
  have hq := sub_nonneg.mpr h1
  induction d with
  | zero =>
    intro i j hij
    unfold dyadicPrefixMass
    simp only [dyadicPrefixPoly]
    by_cases h : i = 0
    · by_cases h' : j = 0 <;> simp [h,h']
    · have h' : j ≠ 0 := by omega
      simp [h,h']
  | succ d ih =>
    intro i j hij
    rw [dyadicPrefixMass_succ,dyadicPrefixMass_succ]
    by_cases hi : i ≤ 2^d
    · rw [ite_eq_left hi]
      by_cases hj : j ≤ 2^d
      · rw [ite_eq_left hj]
        exact mul_le_mul_of_nonneg_left (ih hij) ht
      · rw [ite_eq_right hj]
        exact (mul_le_of_le_one_right ht (dyadicPrefixMass_bounds ht h1 d i).2).trans
          (le_add_of_nonneg_right (mul_nonneg hq (dyadicPrefixMass_bounds ht h1 _ _).1))
    · have hj : ¬ j ≤ 2^d := by omega
      rw [ite_eq_right hi,ite_eq_right hj]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (ih (Nat.sub_le_sub_right hij _)) hq) _

#print axioms dyadicPrefixPoly_refine
#print axioms dyadicPrefixMass_mono

end Ordered
end HTTrees
