module

public import HTTrees.QuotaPrefixDepth

@[expose] public section

namespace HTTrees.ForestAnalytic
open PowerSeries
open scoped PowerSeries

theorem quotaPrefixMass_at_zero (H : ℚ⟦X⟧) (k b : ℕ) :
    quotaPrefixMass H k b 0 = 0 := by
  induction n : k+b using Nat.strong_induction_on generalizing k b with
  | ind n ih =>
    cases b with
    | zero => rw [quotaPrefixMass,mul_zero,clampUnit_eq_zero le_rfl,mul_zero]
    | succ b =>
      cases k with
      | zero =>
        rw [quotaPrefixMass,clampUnit_eq_zero (by
          simp only [sub_zero,mul_one,sub_nonpos]
          exact one_le_pow₀ (by norm_num)),mul_zero]
      | succ k =>
        rw [quotaPrefixMass,ite_eq_left (by norm_num : (0:ℚ) ≤ 1/2),mul_zero]
        exact ih (k+(b+1)) (by omega) k (b+1) rfl

theorem quotaPrefixMass_at_one (H : ℚ⟦X⟧) (k b : ℕ) :
    quotaPrefixMass H k b 1 = quotaWeight H k b := by
  induction n : k+b using Nat.strong_induction_on generalizing k b with
  | ind n ih =>
    cases b with
    | zero => rw [quotaPrefixMass,mul_one,clampUnit_eq_one (one_le_pow₀ (by norm_num)),mul_one]
    | succ b =>
      cases k with
      | zero => rw [quotaPrefixMass,sub_self,mul_zero,sub_zero,clampUnit_eq_one le_rfl,mul_one]
      | succ k =>
        rw [quotaPrefixMass,ite_eq_right (by norm_num : ¬ (1:ℚ) ≤ 1/2),
          show (2:ℚ)*1-1=1 by norm_num,ih (k+1+b) (by omega) (k+1) b rfl,
          quotaWeight_split]

theorem quotaPrefixMass_left_rescale (H : ℚ⟦X⟧) (k b : ℕ) {s : ℚ} (hs : s ≤ 1) :
    quotaPrefixMass H (k+1) (b+1) (s/2) = quotaPrefixMass H k (b+1) s := by
  rw [quotaPrefixMass,ite_eq_left (by linarith : s/2 ≤ 1/2),show 2*(s/2)=s by ring]

theorem quotaPrefixMass_right_rescale (H : ℚ⟦X⟧) (k b : ℕ) {s : ℚ} (hs : 0 ≤ s) :
    quotaPrefixMass H (k+1) (b+1) ((1+s)/2) =
      quotaWeight H k (b+1)+quotaPrefixMass H (k+1) b s := by
  by_cases h : s=0
  · subst s
    rw [quotaPrefixMass,ite_eq_left (by norm_num : (1+0:ℚ)/2 ≤ 1/2),
      show 2*((1+0:ℚ)/2)=1 by norm_num,quotaPrefixMass_at_one,quotaPrefixMass_at_zero,add_zero]
  · rw [quotaPrefixMass,ite_eq_right (by linarith [lt_of_le_of_ne hs (Ne.symm h)] :
        ¬(1+s)/2 ≤ 1/2),show 2*((1+s)/2)-1=s by ring]

def quotaLo : List Bool → ℚ
  | [] => 0
  | false::xs => quotaLo xs/2
  | true::xs => (1+quotaLo xs)/2

def quotaHi : List Bool → ℚ
  | [] => 1
  | false::xs => quotaHi xs/2
  | true::xs => (1+quotaHi xs)/2

theorem quotaLoHi_bounds (xs : List Bool) :
    0 ≤ quotaLo xs ∧ quotaLo xs ≤ quotaHi xs ∧ quotaHi xs ≤ 1 := by
  induction xs with
  | nil => norm_num [quotaLo,quotaHi]
  | cons h xs ih =>
    obtain ⟨hl,hh,hu⟩ := ih
    cases h <;> simp only [quotaLo,quotaHi] <;> exact ⟨by linarith,by linarith,by linarith⟩

/-- Valid prefixes stop as soon as either quota is exhausted. -/
def quotaAdmissible (k b : ℕ) : List Bool → Prop
  | [] => True
  | false::xs => 0 < k ∧ 0 < b ∧ quotaAdmissible (k-1) b xs
  | true::xs => 0 < k ∧ 0 < b ∧ quotaAdmissible k (b-1) xs

def successCount : List Bool → ℕ
  | [] => 0
  | false::xs => successCount xs+1
  | true::xs => successCount xs

def failureCount : List Bool → ℕ
  | [] => 0
  | false::xs => failureCount xs
  | true::xs => failureCount xs+1

/-- Through its first quota, each prescribed prefix has cut mass
equal to the remaining binomial weight. -/
theorem quotaPrefix_interval_mass (H : ℚ⟦X⟧) (xs : List Bool) {k b : ℕ}
    (hxs : quotaAdmissible k b xs) :
    quotaPrefixMass H k b (quotaHi xs)-quotaPrefixMass H k b (quotaLo xs) =
      quotaWeight H (k-successCount xs) (b-failureCount xs) := by
  induction xs generalizing k b with
  | nil => simp [quotaLo,quotaHi,quotaPrefixMass_at_one,quotaPrefixMass_at_zero,successCount,failureCount]
  | cons h xs ih =>
    cases k with
    | zero => cases h <;> simp [quotaAdmissible] at hxs
    | succ k =>
      cases b with
      | zero => cases h <;> simp [quotaAdmissible] at hxs
      | succ b =>
        obtain ⟨hl,hh,hu⟩ := quotaLoHi_bounds xs
        cases h
        · have H' : quotaAdmissible k (b+1) xs := by simpa [quotaAdmissible] using hxs
          simp only [quotaHi,quotaLo,successCount,failureCount]
          rw [quotaPrefixMass_left_rescale H k b hu,
            quotaPrefixMass_left_rescale H k b (hh.trans hu), ih H',
            Nat.add_sub_add_right]
        · have H' : quotaAdmissible (k+1) b xs := by simpa [quotaAdmissible] using hxs
          simp only [quotaHi,quotaLo,successCount,failureCount]
          rw [quotaPrefixMass_right_rescale H k b (hl.trans hh),
            quotaPrefixMass_right_rescale H k b hl,add_sub_add_left_eq_sub,ih H',
            Nat.add_sub_add_right]

#print axioms quotaPrefix_interval_mass

end HTTrees.ForestAnalytic
