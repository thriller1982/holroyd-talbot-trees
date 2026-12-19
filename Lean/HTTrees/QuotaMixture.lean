module

public import HTTrees.QuotaPrefixMass

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem quotaPrefixMass_add (P Q : ℚ⟦X⟧) (k b : ℕ) (s : ℚ) :
    quotaPrefixMass (P+Q) k b s = quotaPrefixMass P k b s+quotaPrefixMass Q k b s := by
  induction n : k+b using Nat.strong_induction_on generalizing k b s with
  | ind n ih =>
    cases b with
    | zero => rw [quotaPrefixMass,quotaPrefixMass,quotaPrefixMass,quotaWeight,phi_add]; unfold quotaWeight; ring
    | succ b =>
      cases k with
      | zero => rw [quotaPrefixMass,quotaPrefixMass,quotaPrefixMass,quotaWeight,phi_add]; unfold quotaWeight; ring
      | succ k =>
        by_cases h : s≤1/2
        · rw [quotaPrefixMass,quotaPrefixMass,quotaPrefixMass,ite_eq_left h,ite_eq_left h,ite_eq_left h]
          exact ih (k+(b+1)) (by omega) k (b+1) (2*s) rfl
        · rw [quotaPrefixMass,quotaPrefixMass,quotaPrefixMass,ite_eq_right h,ite_eq_right h,ite_eq_right h,
            ih (k+1+b) (by omega) (k+1) b (2*s-1) rfl,quotaWeight,phi_add]
          unfold quotaWeight
          ring

theorem quotaPrefixMass_C_mul (c : ℚ) (P : ℚ⟦X⟧) (k b : ℕ) (s : ℚ) :
    quotaPrefixMass (C c*P) k b s = c*quotaPrefixMass P k b s := by
  induction n : k+b using Nat.strong_induction_on generalizing k b s with
  | ind n ih =>
    cases b with
    | zero => rw [quotaPrefixMass,quotaPrefixMass,quotaWeight,phi_C_mul]; unfold quotaWeight; ring
    | succ b =>
      cases k with
      | zero => rw [quotaPrefixMass,quotaPrefixMass,quotaWeight,phi_C_mul]; unfold quotaWeight; ring
      | succ k =>
        by_cases h : s≤1/2
        · rw [quotaPrefixMass,quotaPrefixMass,ite_eq_left h,ite_eq_left h]
          exact ih (k+(b+1)) (by omega) k (b+1) (2*s) rfl
        · rw [quotaPrefixMass,quotaPrefixMass,ite_eq_right h,ite_eq_right h,
            ih (k+1+b) (by omega) (k+1) b (2*s-1) rfl,quotaWeight,phi_C_mul]
          unfold quotaWeight
          ring

theorem quotaPrefixMass_congr_prefix {P Q : ℚ⟦X⟧} {k : ℕ}
    (h : ∀ i≤k,coeff i P=coeff i Q) (b : ℕ) (s : ℚ) :
    quotaPrefixMass P k b s=quotaPrefixMass Q k b s := by
  induction n : k+b using Nat.strong_induction_on generalizing k b s with
  | ind n ih =>
    cases b with
    | zero => rw [quotaPrefixMass,quotaPrefixMass,quotaWeight,phi_congr_prefix _ _ h]; rfl
    | succ b =>
      cases k with
      | zero => rw [quotaPrefixMass,quotaPrefixMass,quotaWeight,phi_congr_prefix _ _ h]; rfl
      | succ k =>
        have hs (i : ℕ) (hi : i≤k) : coeff i P=coeff i Q := h i (by omega)
        by_cases hh : s≤1/2
        · rw [quotaPrefixMass,quotaPrefixMass,ite_eq_left hh,ite_eq_left hh]
          exact ih (k+(b+1)) (by omega) hs (b+1) (2*s) rfl
        · rw [quotaPrefixMass,quotaPrefixMass,ite_eq_right hh,ite_eq_right hh,
            ih (k+1+b) (by omega) h b (2*s-1) rfl,quotaWeight,phi_congr_prefix _ _ hs]
          rfl

theorem quotaPrefixMass_sum {ι : Type*} (I : Finset ι) (G : ι → ℚ⟦X⟧) (k b : ℕ) (s : ℚ) :
    quotaPrefixMass (∑ i ∈ I,G i) k b s = ∑ i ∈ I,quotaPrefixMass (G i) k b s := by
  classical
  have H0 : quotaPrefixMass 0 k b s = 0 := by
    have H := quotaPrefixMass_C_mul 0 0 k b s
    simpa using H
  induction I using Finset.induction_on with
  | empty => simpa using H0
  | @insert i I hi ih => rw [Finset.sum_insert hi,quotaPrefixMass_add,ih,Finset.sum_insert hi]

/-- At fixed quotas, the cut law splits into finite coefficient
classes, with the exact binomial masses kept in the monomial laws. -/
theorem quotaPrefixMass_mixture (H : ℚ⟦X⟧) (k b : ℕ) (s : ℚ) :
    quotaPrefixMass H k b s =
      ∑ i ∈ Finset.range (k+1),coeff i H*quotaPrefixMass (X^i) k b s := by
  let T : ℚ⟦X⟧ := ∑ i ∈ Finset.range (k+1),C (coeff i H)*X^i
  have hT (i : ℕ) (hi : i≤k) : coeff i T=coeff i H := by
    have him : i∈Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    simp only [T,map_sum,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,him,ite_eq_left]
  rw [quotaPrefixMass_congr_prefix (fun i hi => (hT i hi).symm) b s]
  dsimp only [T]
  simp only [quotaPrefixMass_sum,quotaPrefixMass_C_mul]

#print axioms quotaPrefixMass_mixture

end HTTrees.ForestAnalytic
