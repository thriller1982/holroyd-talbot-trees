module

public import HTTrees.QuotaAtomicContinuation

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries Finset
open scoped PowerSeries

theorem atomicQuotaMass_no_failure_left (H : ℚ⟦X⟧) (k : ℕ) {s : ℚ} (hs : s≤1/2) :
    atomicQuotaMass H (k+1) 0 s=atomicQuotaMass H k 0 (2*s) := by
  unfold atomicQuotaMass
  rw [sum_range_succ,show k+1-(k+1)=0 by omega,atomicQuotaLayer,if_neg (by simp; linarith : ¬(1:ℚ)≤2^0*s),
    mul_zero,add_zero]
  apply sum_congr rfl
  intro i hi
  have E := mem_range.mp hi
  rw [show k+1-i=(k-i)+1 by omega,atomicQuotaLayer,atomicQuotaLayer,pow_succ]
  ring_nf

theorem atomicQuotaMass_no_failure_right (H : ℚ⟦X⟧) (k : ℕ) {s : ℚ}
    (hs : 1/2<s) (hs' : s<1) :
    atomicQuotaMass H (k+1) 0 s=quotaWeight H k 0 := by
  unfold atomicQuotaMass quotaWeight phi
  rw [sum_range_succ,show k+1-(k+1)=0 by omega,atomicQuotaLayer,if_neg (by simpa using hs'.not_ge : ¬(1:ℚ)≤2^0*s),
    mul_zero,add_zero]
  simp only [Nat.add_zero,Nat.choose_self,Nat.cast_one,one_mul]
  apply sum_congr rfl
  intro i hi
  have E := mem_range.mp hi
  have P : 1≤(2:ℚ)^(k-i) := one_le_pow₀ (by norm_num)
  rw [show k+1-i=(k-i)+1 by omega,atomicQuotaLayer,pow_succ,if_pos (by nlinarith),mul_one]

set_option maxHeartbeats 1500000 in
/-- Adding reserve failures can only advance an atomic cumulative mass,
provided the normalized coefficients at the longer depth are nonnegative. -/
theorem atomic_reserve_failures_domination_prefix (k b c : ℕ) (H : ℚ⟦X⟧)
    (hH : ∀ i≤k, 0≤coeff i ((1-X)^c*H)) {s : ℚ} (hs0 : 0≤s) (hs1 : s≤1) :
    atomicQuotaMass H k b s≤atomicQuotaMass ((1-X)^c*H) k (b+c) s := by
  induction d : k+b using Nat.strong_induction_on generalizing k b s with
  | ind d ih =>
    cases c with
    | zero => simp
    | succ c =>
      cases k with
      | zero =>
        rw [atomicQuotaMass_zero_success,atomicQuotaMass_zero_success]
        simp only [coeff_zero_eq_constantCoeff,map_mul,map_pow,map_sub,map_one,constantCoeff_X,sub_zero,one_pow,one_mul]
        exact le_rfl
      | succ k =>
        by_cases hs : s=1
        · rw [hs,atomicQuotaMass_one,atomicQuotaMass_one,quotaWeight_add_depth]
        cases b with
        | zero =>
          by_cases h : s≤1/2
          · rw [atomicQuotaMass_no_failure_left H k h,Nat.zero_add,atomicQuotaMass_rec,if_pos h]
            simpa only [Nat.zero_add] using ih (k+0) (by omega) k 0 (fun i hi => hH i (by omega)) (s:=2*s) (by linarith) (by linarith) rfl
          · have E : quotaWeight ((1-X)^(c+1)*H) k (c+1)=quotaWeight H k 0 := by
              simpa only [Nat.zero_add] using quotaWeight_add_depth H k 0 (c+1)
            rw [atomicQuotaMass_no_failure_right H k (by linarith) (lt_of_le_of_ne hs1 hs),
              Nat.zero_add,atomicQuotaMass_rec,if_neg h,E]
            apply le_add_of_nonneg_right
            exact Finset.sum_nonneg (fun i hi => mul_nonneg (hH i (by have := Finset.mem_range.mp hi; omega))
              (atomicQuotaLayer_bounds _ _ _).1)
        | succ b =>
          rw [show b+1+(c+1)=b+(c+1)+1 by omega,atomicQuotaMass_rec,atomicQuotaMass_rec]
          by_cases h : s≤1/2
          · rw [if_pos h,if_pos h,show b+(c+1)+1=b+1+(c+1) by omega]
            exact ih (k+(b+1)) (by omega) k (b+1) (fun i hi => hH i (by omega)) (by linarith) (by linarith) rfl
          · rw [if_neg h,if_neg h,show b+(c+1)+1=b+1+(c+1) by omega,quotaWeight_add_depth]
            have L : 0≤2*s-1 := by linarith
            have R : 2*s-1≤1 := by linarith
            have K := ih (k+1+b) (by omega) (k+1) b hH (s:=2*s-1) L R rfl
            exact add_le_add (le_refl (quotaWeight H k (b+1))) K

theorem atomic_reserve_failures_domination (k b c : ℕ) (H : ℚ⟦X⟧)
    (hH : CoeffNN ((1-X)^c*H)) {s : ℚ} (hs0 : 0≤s) (hs1 : s≤1) :
    atomicQuotaMass H k b s≤atomicQuotaMass ((1-X)^c*H) k (b+c) s :=
  atomic_reserve_failures_domination_prefix k b c H (fun i _ => hH i) hs0 hs1

#print axioms atomic_reserve_failures_domination

end HTTrees.ForestAnalytic
