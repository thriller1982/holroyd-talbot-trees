module

public import HTTrees.TreeJ5BoxRanks
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

namespace HTTrees.Section8

open PowerSeries
open scoped Polynomial PowerSeries

/-- Natural coefficient-preserving map for exact integer certificate
polynomials, used to identify the two independent prefix definitions. -/
noncomputable def intPolyToSeries : ℤ[X] →+* ℚ⟦X⟧ :=
  RingHom.comp (Polynomial.coeToPowerSeries.ringHom (R:=ℚ)) (Polynomial.mapRingHom (Int.castRingHom ℚ))

@[simp] theorem intPolyToSeries_X : intPolyToSeries Polynomial.X = X := by
  simp [intPolyToSeries,Polynomial.coeToPowerSeries.ringHom]

@[simp] theorem intPolyToSeries_C (n : ℤ) :
    intPolyToSeries (Polynomial.C n) = PowerSeries.C (n : ℚ) := by
  simp [intPolyToSeries,Polynomial.coeToPowerSeries.ringHom]

@[simp] theorem coeff_intPolyToSeries (P : ℤ[X]) (k : ℕ) :
    coeff k (intPolyToSeries P) = (P.coeff k : ℚ) := by
  simp [intPolyToSeries,Polynomial.coeToPowerSeries.ringHom]

theorem intPolyToSeries_dyadic (d k : ℕ) :
    intPolyToSeries (dyadicPrefixPoly d k) = Exterior.initialGridPoly d k := by
  induction d generalizing k with
  | zero =>
    by_cases h : k=0 <;> simp [dyadicPrefixPoly,Exterior.initialGridPoly,h]
  | succ d ih =>
    rw [dyadicPrefixPoly,Exterior.initialGridPoly]
    by_cases h : k≤2^d <;> simp [h,ih]

theorem dyadicPrefixPoly_natDegree_le (d k : ℕ) : (dyadicPrefixPoly d k).natDegree ≤ d := by
  induction d generalizing k with
  | zero => by_cases h : k=0 <;> simp [dyadicPrefixPoly,h]
  | succ d ih =>
    rw [dyadicPrefixPoly]
    split
    · exact (Polynomial.natDegree_mul_le ..).trans (by simp; have := ih k; omega)
    · apply Polynomial.natDegree_add_le_of_degree_le (by simp)
      apply (Polynomial.natDegree_mul_le ..).trans
      have A : (1-(Polynomial.X:ℤ[X])).natDegree≤1 :=
        (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
      have B := ih (k-2^d)
      omega

theorem prefixVector_coeff_all {d k i : ℕ} (hd : d≤14) :
    (prefixVector d k)[i]?.getD 0 = (dyadicPrefixPoly d k).coeff i := by
  by_cases hi : i<15
  · exact prefixVector_coeff d k i hi
  · have H := dyadicPrefixPoly_natDegree_le d k
    rw [Array.getElem?_eq_none (by rw [prefixVector_size]; omega),Option.getD_none,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

open scoped BigOperators

theorem intPolyToSeries_sum_coeff (P : ℤ[X]) (h : P.natDegree≤14) :
    intPolyToSeries P =
      ∑ i : Fin 15, PowerSeries.C (P.coeff i.val : ℚ) * X^i.val := by
  ext n
  simp only [coeff_intPolyToSeries,map_sum,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases H : n<15
  · have E (i : Fin 15) : (n = i.val) ↔ (⟨n,H⟩ : Fin 15) = i := by
      rw [Fin.ext_iff]
    simp only [E,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  · have hn : P.natDegree<n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn,Int.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have := i.isLt
    exact ite_eq_right (by omega)

theorem dyadicPrefixPoly_coeff_zero_of_lt {d k : ℕ} (H : k<2^d) :
    (dyadicPrefixPoly d k).coeff 0=0 := by
  induction d generalizing k with
  | zero =>
    have E : k=0 := by simp at H; omega
    subst k
    simp
  | succ d ih =>
    rw [dyadicPrefixPoly]
    by_cases h : k≤2^d
    · simp [h]
    · have h' : k-2^d<2^d := by rw [pow_succ] at H; omega
      simp [h,sub_mul,ih h']

theorem dyadicPrefixPoly_divX_below {d k : ℕ} (H : k<2^d) :
    Polynomial.X*(dyadicPrefixPoly d k).divX = dyadicPrefixPoly d k := by
  simpa only [dyadicPrefixPoly_coeff_zero_of_lt H,Polynomial.C_0,add_zero,
    mul_comm (a := (dyadicPrefixPoly d k).divX)] using
    (Polynomial.divX_mul_X_add (dyadicPrefixPoly d k))

#print axioms intPolyToSeries_dyadic
#print axioms prefixVector_coeff_all
#print axioms intPolyToSeries_sum_coeff


theorem dyadicPrefixPoly_saturates {d k : ℕ} (H : 2^d≤k) :
    dyadicPrefixPoly d k = 1 := by
  induction d generalizing k with
  | zero =>
    have E : k≠0 := by simp at H; omega
    simp [dyadicPrefixPoly,E]
  | succ d ih =>
    rw [pow_succ] at H
    have H0 : 0<(2:ℕ)^d := by positivity
    rw [dyadicPrefixPoly,ite_eq_right (by omega),ih (by omega)]
    ring

theorem prefixVector_saturates {d k : ℕ} (H : 2^d≤k) :
    prefixVector d k = prefixVector d (2^d) := by
  apply Array.ext
  · simp
  · intro i hi hj
    have Hi : i<15 := by simpa using hi
    have E0 := prefixVector_coeff d k i Hi
    have E1 := prefixVector_coeff d (2^d) i Hi
    rw [Array.getElem?_eq_getElem hi,Option.getD_some,dyadicPrefixPoly_saturates H] at E0
    rw [Array.getElem?_eq_getElem hj,Option.getD_some,dyadicPrefixPoly_full] at E1
    exact E0.trans E1.symm

#print axioms dyadicPrefixPoly_saturates


theorem initialGridPoly_clamp (d k : ℕ) :
    Exterior.initialGridPoly d (min k (2^d)) = Exterior.initialGridPoly d k := by
  by_cases H : k≤2^d
  · rw [min_eq_left H]
  · have E : dyadicPrefixPoly d (min k (2^d)) = dyadicPrefixPoly d k := by
      rw [min_eq_right (by omega),dyadicPrefixPoly_full,dyadicPrefixPoly_saturates (by omega)]
    simpa only [intPolyToSeries_dyadic] using congrArg intPolyToSeries E

#print axioms initialGridPoly_clamp

end HTTrees.Section8
