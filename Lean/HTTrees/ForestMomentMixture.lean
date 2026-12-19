module

public import HTTrees.ForestSmooth
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- Apply the binomial coefficient rule to the first k+1 terms in
the series assembled at t=z/(1+z). -/
noncomputable def phi (k M : ℕ) (H : ℚ⟦X⟧) : ℚ :=
  ∑ i ∈ Finset.range (k+1), coeff i H * (Nat.choose (M-i) (k-i) : ℚ)

theorem phi_add (k M : ℕ) (H F : ℚ⟦X⟧) :
    phi k M (H+F) = phi k M H + phi k M F := by
  simp only [phi,map_add,add_mul,Finset.sum_add_distrib]

theorem phi_sub (k M : ℕ) (H F : ℚ⟦X⟧) :
    phi k M (H-F) = phi k M H - phi k M F := by
  simp only [phi,map_sub,sub_mul,Finset.sum_sub_distrib]

theorem phi_C_mul (k M : ℕ) (a : ℚ) (H : ℚ⟦X⟧) :
    phi k M (C a*H) = a*phi k M H := by
  simp only [phi,coeff_C_mul,Finset.mul_sum,mul_assoc]

theorem phi_nonneg (k M : ℕ) {H : ℚ⟦X⟧} (h : CoeffNN H) : 0 ≤ phi k M H :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h i) (by exact_mod_cast Nat.zero_le _)

theorem phi_X_mul (k M : ℕ) (H : ℚ⟦X⟧) :
    phi (k+1) (M+1) (X*H) = phi k M H := by
  rw [phi,Finset.sum_range_succ']
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, zero_mul, add_zero, Nat.add_sub_add_right,phi]

theorem phi_X_pow_mul (k M q : ℕ) (H : ℚ⟦X⟧) :
    phi (k+q) (M+q) (X^q*H) = phi k M H := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show k+(q+1) = (k+q)+1 by omega,show M+(q+1) = (M+q)+1 by omega]
    rw [pow_succ',mul_assoc,phi_X_mul,ih]

theorem phi_one (k M : ℕ) : phi k M 1 = Nat.choose M k := by
  rw [phi,Finset.sum_range_succ']
  simp [coeff_one]

/-- Monomials under the binomial coefficient transform. -/
theorem phi_monomial {k M : ℕ} (hKM : k ≤ M) (q : ℕ) :
    phi k M (X^q) = if q ≤ k then (Nat.choose (M-q) (k-q) : ℚ) else 0 := by
  by_cases hq : q ≤ k
  · rw [ite_eq_left hq,← phi_one,← phi_X_pow_mul (k-q) (M-q) q 1]
    simp [Nat.sub_add_cancel hq,Nat.sub_add_cancel (hq.trans hKM)]
  · rw [ite_eq_right hq,phi]
    apply Finset.sum_eq_zero
    intro i hi
    have hh := Finset.mem_range.mp hi
    rw [coeff_X_pow,ite_eq_right (by omega),zero_mul]

theorem phi_pascal {k M : ℕ} (hKM : k ≤ M) (H : ℚ⟦X⟧) :
    phi k (M+1) ((1-X)*H) = phi k M H := by
  rw [sub_mul,one_mul,phi_sub]
  cases k with
  | zero => simp [phi]
  | succ k =>
    rw [phi_X_mul k M H]
    have hPair (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        coeff i H * ((M+1-i).choose (k+1-i) : ℚ) =
          coeff i H * ((M-i).choose (k-i) : ℚ) +
          coeff i H * ((M-i).choose (k+1-i) : ℚ) := by
      have hh := Finset.mem_range.mp hi
      have eM : M+1-i = (M-i)+1 := by omega
      have ek : k+1-i = (k-i)+1 := by omega
      conv_lhs => rw [eM,ek,Nat.choose_succ_succ]
      simp only [Nat.cast_add,mul_add,ek]
    have Hsum := Finset.sum_congr rfl hPair
    rw [Finset.sum_add_distrib] at Hsum
    unfold phi
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one]
    rw [Hsum]
    abel

theorem phi_sum {I : Type*} (k M : ℕ) (s : Finset I) (P : I → ℚ⟦X⟧) :
    phi k M (∑ i ∈ s,P i) = ∑ i ∈ s,phi k M (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phi]
  | @insert a s ha ih => simp only [Finset.sum_insert ha,phi_add,ih]

theorem phi_congr_prefix (k M : ℕ) {H F : ℚ⟦X⟧}
    (h : ∀ i ≤ k, coeff i H = coeff i F) : phi k M H = phi k M F := by
  unfold phi
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [h i (by have H := Finset.mem_range.mp hi; omega)]

/-- The coefficient rule is a finite binomial mixture even when both
input series are infinite. -/
theorem phi_mixture {k M : ℕ} (hKM : k ≤ M) (H F : ℚ⟦X⟧) :
    phi k M (H*F) = ∑ i ∈ Finset.range (k+1), coeff i H * phi (k-i) (M-i) F := by
  let T : ℚ⟦X⟧ := ∑ i ∈ Finset.range (k+1), C (coeff i H)*X^i
  have hT (i : ℕ) (hi : i ≤ k) : coeff i T = coeff i H := by
    have him : i ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    simp only [T,map_sum,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,him,ite_eq_left]
  calc
    _ = phi k M (T*F) := by
      apply phi_congr_prefix
      intro i hi
      rw [coeff_mul,coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have H := Finset.mem_antidiagonal.mp hp
      rw [hT p.1 (by omega)]
    _ = _ := by
      dsimp only [T]
      rw [Finset.sum_mul,phi_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i ≤ k := by have H := Finset.mem_range.mp hi; omega
      rw [mul_assoc,phi_C_mul]
      congr 1
      have h := phi_X_pow_mul (k-i) (M-i) i F
      rwa [Nat.sub_add_cancel hi',Nat.sub_add_cancel (hi'.trans hKM)] at h

#print axioms phi_X_pow_mul
#print axioms phi_monomial
#print axioms phi_pascal
#print axioms phi_mixture

end HTTrees.ForestAnalytic
