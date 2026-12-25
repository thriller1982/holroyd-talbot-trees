module

public import HTTrees.ForestCoefficients
public import Mathlib.Algebra.Polynomial.Degree.Operations

@[expose] public section

namespace HTTrees

open PowerSeries
open scoped PowerSeries Polynomial

private theorem scale_ratio_low {m k : ℕ} (h : k ≤ m) :
    (1-X)^m * ratioSeries^k = X^k * (1-X)^(m-k) := by
  calc
    _ = ((1-X)^k * (1-X)^(m-k)) * ratioSeries^k := by
      rw [← pow_add,Nat.add_sub_of_le h]
    _ = ((1-X)*ratioSeries)^k * (1-X)^(m-k) := by rw [mul_pow]; ac_rfl
    _ = _ := by rw [one_sub_mul_ratio]

private theorem scale_ratio_high {m k : ℕ} (h : m ≤ k) :
    (1-X)^m * ratioSeries^k = X^m * ratioSeries^(k-m) := by
  calc
    _ = (1-X)^m * (ratioSeries^m * ratioSeries^(k-m)) := by
      rw [← pow_add,Nat.add_sub_of_le h]
    _ = ((1-X)*ratioSeries)^m * ratioSeries^(k-m) := by rw [mul_pow,mul_assoc]
    _ = _ := by rw [one_sub_mul_ratio]

private theorem coeff_pow_one_sub_zero {m i : ℕ} (h : m < i) :
    coeff i ((1-X : ℤ⟦X⟧)^m) = 0 := by
  let p : ℤ[X] := 1 - Polynomial.X
  have hp : (p : ℤ⟦X⟧) = 1-X := by simp [p]
  rw [← hp, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (by
    calc
      (p^m).natDegree ≤ m * p.natDegree := Polynomial.natDegree_pow_le
      _ ≤ m * 1 := Nat.mul_le_mul_left m (by
        unfold p
        simpa using (Polynomial.natDegree_sub_le (1 : ℤ[X]) Polynomial.X))
      _ = m := Nat.mul_one m) h

/-- At the final normalization m, the coefficient of index m+1 of
one dimension monomial is precisely its degree-m+1 contribution. -/
theorem coeff_scale_ratio_succ (m k : ℕ) :
    coeff (m+1) ((1-X)^m * ratioSeries^k) = if k = m+1 then 1 else 0 := by
  by_cases hk : k ≤ m
  · rw [scale_ratio_low hk, coeff_X_pow_mul', ite_eq_left (by omega)]
    have h : m-k < m+1-k := by omega
    rw [coeff_pow_one_sub_zero h,ite_eq_right (by omega)]
  · rw [scale_ratio_high (by omega), coeff_X_pow_mul', ite_eq_left (by omega)]
    have he : m+1-m = 1 := by omega
    rw [he]
    rw [ratioSeries,mul_pow,coeff_X_pow_mul']
    by_cases h : k = m+1
    · have h' : k-m = 1 := by omega
      simp [h]
    · rw [ite_eq_right h,ite_eq_right (by omega)]

/-- The coefficient depends only on the monomial of the same degree
after lowering the normalization to one less than the target degree. -/
theorem coeff_scale_dimension_succ (m N : ℕ) (f : ℕ → ℤ) :
    coeff (m+1) ((1-X)^m * ∑ k ∈ Finset.range N, C (f k) * ratioSeries^k) =
      if m+1 < N then f (m+1) else 0 := by
  classical
  rw [Finset.mul_sum,map_sum]
  have H (k : ℕ) :
      coeff (m+1) ((1-X)^m * (C (f k) * ratioSeries^k)) =
        if k = m+1 then f k else 0 := by
    rw [show (1-X)^m * (C (f k) * ratioSeries^k) =
      C (f k) * ((1-X)^m * ratioSeries^k) by ac_rfl,
      coeff_C_mul,coeff_scale_ratio_succ]
    split <;> simp
  simp only [H,Finset.sum_ite_eq',Finset.mem_range]

/-- Multiplication by any power series preserves an initial interval
of vanishing coefficients. -/
theorem coeff_mul_zero_of_prefix {p q : ℤ⟦X⟧} {j : ℕ}
    (h : ∀ i ≤ j, coeff i q = 0) : coeff j (p*q) = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ab hab
  rw [h ab.2 (by have hh := Finset.mem_antidiagonal.mp hab; omega),mul_zero]

/-- One step of the normalized coefficient transfer from a graded space
to a contraction kernel. The defect series U starts past the target index. -/
theorem coeff_transfer_of_kernel (P Q U : ℤ⟦X⟧) (m j : ℕ)
    (h : (1+ratioSeries)*Q = P+U) (hz : ∀ i ≤ j, coeff i U = 0) :
    coeff j ((1-X)^(m+1)*P) = coeff j ((1-X)^m*Q) := by
  have H := congrArg (fun D : ℤ⟦X⟧ => (1-X)^(m+1)*D) h
  have hL : (1-X)^(m+1)*((1+ratioSeries)*Q) = (1-X)^m * Q := by
    rw [pow_succ,mul_assoc,← mul_assoc ((1-X) : ℤ⟦X⟧),
      one_sub_mul_one_add_ratio,one_mul]
  rw [hL,mul_add] at H
  have H' := congrArg (coeff j) H
  simp only [map_add,coeff_mul_zero_of_prefix hz,add_zero] at H'
  exact H'.symm

/-- Numerical part of the positive-coefficient argument for a sequence
of kernels: early homology defects do not affect the target coefficient. -/
theorem coeff_nonnegative_of_kernel_chain (P U : ℕ → ℤ⟦X⟧) (n i N : ℕ) (f : ℕ → ℤ)
    (hf : 0 ≤ f (i+1))
    (hterminal : P 0 = ∑ k ∈ Finset.range N, C (f k) * ratioSeries^k)
    (hstep : ∀ k < n, (1+ratioSeries) * P k = P (k+1) + U k)
    (hzero : ∀ k < n, ∀ j ≤ i+1, coeff j (U k) = 0) :
    0 ≤ coeff (i+1) ((1-X)^(i+n) * P n) := by
  have H (k : ℕ) (hk : k ≤ n) :
      coeff (i+1) ((1-X)^(i+k)*P k) = coeff (i+1) ((1-X)^i*P 0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := coeff_transfer_of_kernel (P (k+1)) (P k) (U k)
        (i+k) (i+1) (hstep k (by omega)) (hzero k (by omega))
      exact h.trans (ih (by omega))
  rw [H n le_rfl,hterminal,coeff_scale_dimension_succ]
  split <;> first | exact hf | exact le_rfl

/-- Above the normalization degree, each dimension monomial
individually contributes a nonnegative coefficient. -/
theorem coeff_scale_ratio_nonnegative_of_high {m j : ℕ} (hj : m < j) (k : ℕ) :
    0 ≤ coeff j ((1-X)^m*ratioSeries^k) := by
  by_cases hk : k ≤ m
  · rw [scale_ratio_low hk,coeff_X_pow_mul',ite_eq_left (by omega),
      coeff_pow_one_sub_zero (by omega)]
  · rw [scale_ratio_high (by omega),coeff_X_pow_mul',ite_eq_left (by omega)]
    have hR : ratioSeries ∈ NonnegativeSeries := by
      intro i
      cases i with
      | zero => simp [ratioSeries]
      | succ i => simp [ratioSeries]
    have hP (n : ℕ) : ratioSeries^n ∈ NonnegativeSeries := by
      induction n with
      | zero =>
        intro i
        rw [pow_zero,coeff_one]
        split <;> decide
      | succ n ih =>
        rw [pow_succ]
        exact nonnegativeSeries_mul ih hR
    exact hP _ _

#print axioms coeff_nonnegative_of_kernel_chain
#print axioms coeff_transfer_of_kernel
#print axioms coeff_scale_dimension_succ
#print axioms coeff_scale_ratio_succ

end HTTrees
