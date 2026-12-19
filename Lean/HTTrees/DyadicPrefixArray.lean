module

public import HTTrees.DyadicPrefix
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace HTTrees

open Polynomial

/-- Executable coefficient view of a dyadic prefix. Width fifteen covers
all prefix degrees used by the Section 8 boxes and weights. -/
def prefixVector : ℕ → ℕ → Array Int
  | 0, k => Array.ofFn fun i : Fin 15 => if i = 0 ∧ k ≠ 0 then 1 else 0
  | d+1, k =>
    if k ≤ 2^d then
      let v := prefixVector d k
      Array.ofFn fun i : Fin 15 => if i = 0 then 0 else v[i.val-1]?.getD 0
    else
      let v := prefixVector d (k-2^d)
      Array.ofFn fun i : Fin 15 =>
        (if i = 1 then 1 else 0) + v[i.val]?.getD 0 - (if i = 0 then 0 else v[i.val-1]?.getD 0)

@[simp] theorem prefixVector_size (d k : ℕ) : (prefixVector d k).size = 15 := by
  cases d <;> simp only [prefixVector]
  · simp
  · split <;> simp

theorem prefixVector_coeff (d k i : ℕ) (hi : i < 15) :
    (prefixVector d k)[i]?.getD 0 = (dyadicPrefixPoly d k).coeff i := by
  induction d generalizing k i with
  | zero =>
    simp only [prefixVector,dyadicPrefixPoly,Array.getElem?_ofFn,hi, dite_eq_left,Option.getD_some]
    by_cases hk : k = 0
    · simp [hk]
    · by_cases h0 : i = 0
      · subst i
        simp [hk]
      · simp [hk,h0,Polynomial.coeff_one,Fin.ext_iff]
  | succ d ih =>
    rw [prefixVector,dyadicPrefixPoly]
    by_cases h : k ≤ 2^d
    · rw [ite_eq_left h,ite_eq_left h]
      simp only [Array.getElem?_ofFn,hi,dite_eq_left,Option.getD_some]
      by_cases h0 : i = 0
      · subst i
        simp
      · simp only [show (⟨i,hi⟩ : Fin 15) ≠ 0 by exact fun H => h0 (congrArg Fin.val H),
          ite_false,ih _ _ (by omega : i-1 < 15)]
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        simp
    · rw [ite_eq_right h,ite_eq_right h]
      simp only [Array.getElem?_ofFn,hi,dite_eq_left,Option.getD_some,
        coeff_add,sub_mul,one_mul,coeff_sub,ih _ _ hi]
      by_cases h0 : i = 0
      · subst i
        simp
      · simp only [show (⟨i,hi⟩ : Fin 15) ≠ 0 by exact fun H => h0 (congrArg Fin.val H),
          ite_false,ih _ _ (by omega : i-1 < 15)]
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        simp [coeff_X,Fin.ext_iff] <;> ring

#print axioms prefixVector_coeff

end HTTrees
