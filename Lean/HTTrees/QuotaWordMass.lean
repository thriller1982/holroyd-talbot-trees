module

public import HTTrees.QuotaPrefixIntervals

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- Number of consecutive successes at the end of a word. -/
def terminalSuccesses : List Bool → ℕ
  | [] => 0
  | false::xs => if failureCount xs = 0 then successCount xs+1 else terminalSuccesses xs
  | true::xs => terminalSuccesses xs

theorem quota_counts_add (xs : List Bool) : successCount xs+failureCount xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons h xs ih => cases h <;> simp only [successCount,failureCount,List.length_cons] <;> omega

theorem quota_word_of_no_failure (xs : List Bool) (h : failureCount xs=0) :
    xs = List.replicate (successCount xs) false := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · simp only [failureCount] at h
      simpa [successCount,List.replicate_succ] using congrArg (List.cons false) (ih h)
    · simp [failureCount] at h

theorem quota_word_of_no_success (xs : List Bool) (h : successCount xs=0) :
    xs = List.replicate (failureCount xs) true := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · simp [successCount] at h
    · simp only [successCount] at h
      simpa [failureCount,List.replicate_succ] using congrArg (List.cons true) (ih h)

@[simp] theorem quotaLo_replicate_false (k : ℕ) :
    quotaLo (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,quotaLo,ih]

@[simp] theorem quotaHi_replicate_false (k : ℕ) :
    quotaHi (List.replicate k false) = 1/(2:ℚ)^k := by
  induction k with
  | zero => norm_num [quotaHi]
  | succ k ih => rw [List.replicate_succ,quotaHi,ih,pow_succ]; ring

@[simp] theorem quotaLo_replicate_true (b : ℕ) :
    quotaLo (List.replicate b true) = 1-1/(2:ℚ)^b := by
  induction b with
  | zero => norm_num [quotaLo]
  | succ b ih => rw [List.replicate_succ,quotaLo,ih,pow_succ]; ring

@[simp] theorem quotaHi_replicate_true (b : ℕ) :
    quotaHi (List.replicate b true) = 1 := by
  induction b with
  | zero => rfl
  | succ b ih => norm_num [List.replicate_succ,quotaHi,ih]

theorem terminalSuccesses_of_no_failure (xs : List Bool) (h : failureCount xs=0) :
    terminalSuccesses xs = successCount xs := by
  cases xs with
  | nil => rfl
  | cons b xs =>
    cases b <;> simp_all [terminalSuccesses,successCount,failureCount]

theorem terminalSuccesses_of_no_success (xs : List Bool) (h : successCount xs=0) :
    terminalSuccesses xs = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp_all [terminalSuccesses,successCount]

theorem quotaWeight_no_failure (H : ℚ⟦X⟧) (k : ℕ) :
    quotaWeight H k 0 = ∑ i ∈ Finset.range (k+1), coeff i H := by
  simp [quotaWeight,phi]

theorem quotaWeight_no_success (H : ℚ⟦X⟧) (b : ℕ) :
    quotaWeight H 0 b = coeff 0 H := by simp [quotaWeight,phi]

theorem quotaPrefixMass_all_success_boundary (H : ℚ⟦X⟧) (k : ℕ) :
    quotaPrefixMass H k 0 (1/(2:ℚ)^k) = quotaWeight H k 0 := by
  erw [quotaPrefixMass]
  rw [mul_one_div_cancel (by positivity : (2:ℚ)^k ≠ 0),clampUnit_eq_one le_rfl,mul_one]

theorem quotaPrefixMass_all_failure_boundary (H : ℚ⟦X⟧) (b : ℕ) :
    quotaPrefixMass H 0 b (1-1/(2:ℚ)^b) = 0 := by
  cases b with
  | zero => simpa using quotaPrefixMass_at_zero H 0 0
  | succ b =>
    erw [quotaPrefixMass]
    rw [show (1:ℚ)-(1-1/(2:ℚ)^(b+1))=1/(2:ℚ)^(b+1) by ring,
      mul_one_div_cancel (by positivity : (2:ℚ)^(b+1) ≠ 0),sub_self,
      clampUnit_eq_zero le_rfl,mul_zero]

/-- Every full word has exactly the cumulative-coefficient mass specified
by its terminal run of successes, including both exhausted-quota cases. -/
theorem quota_full_word_mass (H : ℚ⟦X⟧) (xs : List Bool) :
    quotaPrefixMass H (successCount xs) (failureCount xs) (quotaHi xs) -
      quotaPrefixMass H (successCount xs) (failureCount xs) (quotaLo xs) =
      ∑ i ∈ Finset.range (terminalSuccesses xs+1), coeff i H := by
  by_cases hb : failureCount xs=0
  · rw [terminalSuccesses_of_no_failure xs hb,hb]
    have Hl := congrArg quotaLo (quota_word_of_no_failure xs hb)
    have Hu := congrArg quotaHi (quota_word_of_no_failure xs hb)
    rw [Hl,Hu,quotaHi_replicate_false,quotaLo_replicate_false,quotaPrefixMass_at_zero,
      quotaPrefixMass_all_success_boundary,sub_zero,quotaWeight_no_failure]
  by_cases hk : successCount xs=0
  · rw [terminalSuccesses_of_no_success xs hk,hk]
    have Hl := congrArg quotaLo (quota_word_of_no_success xs hk)
    have Hu := congrArg quotaHi (quota_word_of_no_success xs hk)
    rw [Hl,Hu,quotaHi_replicate_true,quotaLo_replicate_true,quotaPrefixMass_at_one,
      quotaPrefixMass_all_failure_boundary,sub_zero,quotaWeight_no_success]
    simp
  induction xs with
  | nil => exact False.elim (hb rfl)
  | cons e xs ih =>
    obtain ⟨hl,hh,hu⟩ := quotaLoHi_bounds xs
    cases e
    · have hbf : failureCount xs ≠ 0 := hb
      cases hB : failureCount xs with
      | zero => exact False.elim (hbf hB)
      | succ b =>
        rw [successCount,failureCount,hB,quotaLo,quotaHi,
          quotaPrefixMass_left_rescale H _ _ (hh.trans hu),
          quotaPrefixMass_left_rescale H _ _ hu,terminalSuccesses,if_neg hbf]
        by_cases hks : successCount xs = 0
        · rw [hks,terminalSuccesses_of_no_success xs hks]
          have Hl := congrArg quotaLo (quota_word_of_no_success xs hks)
          have Hu := congrArg quotaHi (quota_word_of_no_success xs hks)
          rw [Hl,Hu,hB,quotaHi_replicate_true,quotaLo_replicate_true,quotaPrefixMass_at_one,
            quotaPrefixMass_all_failure_boundary,sub_zero,quotaWeight_no_success]
          simp
        · simpa only [hB] using ih hbf hks
    · have hks : successCount xs ≠ 0 := hk
      cases hK : successCount xs with
      | zero => exact False.elim (hks hK)
      | succ k =>
        rw [successCount,failureCount,hK,quotaLo,quotaHi,
          quotaPrefixMass_right_rescale H _ _ hl,
          quotaPrefixMass_right_rescale H _ _ (hl.trans hh),add_sub_add_left_eq_sub,terminalSuccesses]
        by_cases hbs : failureCount xs=0
        · rw [hbs,terminalSuccesses_of_no_failure xs hbs,hK]
          have Hl := congrArg quotaLo (quota_word_of_no_failure xs hbs)
          have Hu := congrArg quotaHi (quota_word_of_no_failure xs hbs)
          rw [Hl,Hu,hK,quotaHi_replicate_false,quotaLo_replicate_false,quotaPrefixMass_at_zero,
            quotaPrefixMass_all_success_boundary,sub_zero,quotaWeight_no_failure]
        · simpa only [hK] using ih hbs hks

#print axioms quota_full_word_mass

end HTTrees.ForestAnalytic
