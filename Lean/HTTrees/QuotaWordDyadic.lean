module

public import HTTrees.QuotaWordMass
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

def quotaWordIndex : List Bool → ℕ
  | [] => 0
  | false::xs => quotaWordIndex xs
  | true::xs => 2^xs.length+quotaWordIndex xs

theorem quotaWordIndex_lt (xs : List Bool) : quotaWordIndex xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons h xs ih =>
    cases h <;> simp only [quotaWordIndex,List.length_cons,pow_succ] <;> omega

theorem quotaLo_eq_index (xs : List Bool) :
    quotaLo xs = (quotaWordIndex xs : ℚ)/(2:ℚ)^xs.length := by
  induction xs with
  | nil => norm_num [quotaLo,quotaWordIndex]
  | cons h xs ih =>
    cases h <;> simp only [quotaLo,quotaWordIndex,List.length_cons,pow_succ,ih,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    · ring
    · field_simp
      <;> ring

theorem quotaHi_eq_index (xs : List Bool) :
    quotaHi xs = ((quotaWordIndex xs : ℚ)+1)/(2:ℚ)^xs.length := by
  induction xs with
  | nil => norm_num [quotaHi,quotaWordIndex]
  | cons h xs ih =>
    cases h <;> simp only [quotaHi,quotaWordIndex,List.length_cons,pow_succ,ih,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
    · ring
    · field_simp
      <;> ring

theorem quotaLo_complement (xs : List Bool) :
    quotaLo (xs.map (!·)) = 1-quotaHi xs := by
  induction xs with
  | nil => norm_num [quotaLo,quotaHi]
  | cons h xs ih =>
    cases h <;> simp only [List.map_cons,Bool.not_false,Bool.not_true,quotaLo,quotaHi,ih] <;> ring

theorem quotaHi_complement (xs : List Bool) :
    quotaHi (xs.map (!·)) = 1-quotaLo xs := by
  have H := quotaLo_complement (xs.map (!·))
  simp only [List.map_map,Function.comp_def,Bool.not_not] at H
  change quotaLo (xs.map id) = _ at H
  rw [List.map_id] at H
  linarith

theorem quotaWordIndex_pos_of_failure (xs : List Bool) :
    failureCount xs>0 → quotaWordIndex xs>0 := by
  induction xs with
  | nil => simp [failureCount]
  | cons h xs ih =>
    cases h
    · simpa only [failureCount,quotaWordIndex] using ih
    · simp [quotaWordIndex]

theorem quotaWordIndex_lt_of_success (xs : List Bool) :
    successCount xs>0 → quotaWordIndex xs+1<2^xs.length := by
  induction xs with
  | nil => simp [successCount]
  | cons h xs ih =>
    cases h <;> simp only [successCount,quotaWordIndex,List.length_cons,pow_succ]
    · have h := quotaWordIndex_lt xs
      have hh : 0 < (2:ℕ)^xs.length := by positivity
      omega
    · intro h
      have hh := ih h
      omega

/-- A full word with the wrong success/failure counts has zero interval
mass. This identifies the support of the dyadic quota distribution. -/
theorem quota_word_mass_zero_of_wrong_counts (H : ℚ⟦X⟧) (xs : List Bool) {k b : ℕ}
    (hL : xs.length=k+b) (hm : successCount xs≠k) :
    quotaPrefixMass H k b (quotaHi xs)-quotaPrefixMass H k b (quotaLo xs)=0 := by
  induction xs generalizing k b with
  | nil => simp only [List.length_nil,successCount] at hL hm; omega
  | cons e xs ih =>
    let ys := e::xs
    by_cases hk : k=0
    · subst k
      have hp : successCount ys>0 := by dsimp [ys] at *; omega
      have H1 := quotaWordIndex_lt_of_success ys hp
      have hb : 0<b := by dsimp [ys] at hL; simp at hL; omega
      obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
      change quotaPrefixMass H 0 (q+1) (quotaHi ys)-quotaPrefixMass H 0 (q+1) (quotaLo ys)=0
      have Eq : ys.length=q+1 := by simpa [ys] using hL
      have Hj : (quotaWordIndex ys : ℚ)+1 ≤ (2:ℚ)^(q+1)-1 := by
        have hn : quotaWordIndex ys+1+1≤2^(q+1) := by rw [← Eq]; omega
        have hn' : (quotaWordIndex ys : ℚ)+1+1≤(2:ℚ)^(q+1) := by exact_mod_cast hn
        linarith
      let D : ℚ := 2^(q+1)
      have hd : 0<D := by dsimp [D]; positivity
      have hh : quotaHi ys ≤ 1-1/D := by
        rw [quotaHi_eq_index,Eq]
        change ((quotaWordIndex ys : ℚ)+1)/D ≤ 1-1/D
        rw [div_le_iff₀ hd]
        have E : (1-1/D)*D=D-1 := by field_simp [ne_of_gt hd]
        rw [E]
        exact Hj
      have nonpos (s : ℚ) (hs : s≤1-1/D) : 1-D*(1-s)≤0 := by
        have E : D*(1-1/D)=D-1 := by field_simp [ne_of_gt hd]
        have HS := mul_le_mul_of_nonneg_left hs hd.le
        rw [E] at HS
        linarith
      have hlo := nonpos _ ((quotaLoHi_bounds ys).2.1.trans hh)
      have hhi := nonpos _ hh
      rw [quotaPrefixMass,quotaPrefixMass,clampUnit_eq_zero hhi,clampUnit_eq_zero hlo,mul_zero,sub_self]
    · by_cases hb : b=0
      · subst b
        have hB := quota_counts_add ys
        have hpos : failureCount ys>0 := by dsimp [ys] at *; omega
        have H1 := quotaWordIndex_pos_of_failure ys hpos
        change quotaPrefixMass H k 0 (quotaHi ys)-quotaPrefixMass H k 0 (quotaLo ys)=0
        have hL' : ys.length=k := by simpa [ys] using hL
        have hp : 1≤(quotaWordIndex ys : ℚ) := by exact_mod_cast H1
        have hh : 1 ≤ (2:ℚ)^k*quotaLo ys := by
          rw [quotaLo_eq_index,hL']
          rwa [mul_div_cancel₀ _ (by positivity)]
        have HH := hh.trans (mul_le_mul_of_nonneg_left (quotaLoHi_bounds ys).2.1 (by positivity))
        rw [quotaPrefixMass,quotaPrefixMass,clampUnit_eq_one HH,clampUnit_eq_one hh,mul_one,sub_self]
      · obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
        obtain ⟨h0,h1,h2⟩ := quotaLoHi_bounds xs
        cases e
        · rw [quotaLo,quotaHi,quotaPrefixMass_left_rescale H p q h2,
            quotaPrefixMass_left_rescale H p q (h1.trans h2)]
          exact ih (by simp at hL; omega) (by simp only [successCount] at hm; omega)
        · rw [quotaLo,quotaHi,quotaPrefixMass_right_rescale H p q h0,
            quotaPrefixMass_right_rescale H p q (h0.trans h1),add_sub_add_left_eq_sub]
          exact ih (by simp at hL; omega) (by simpa only [successCount] using hm)

#print axioms quota_word_mass_zero_of_wrong_counts

end HTTrees.ForestAnalytic
