module

public import HTTrees.QuotaAtomicMass
public import HTTrees.QuotaWordDyadic

@[expose] public section

namespace HTTrees.ForestAnalytic

open Finset

def atomicWordFamily : ℕ→ℕ→Finset (List Bool)
  | k,0 => {List.replicate k false}
  | 0,b+1 => {List.replicate (b+1) true}
  | k+1,b+1 =>
      ((atomicWordFamily k (b+1)).image (List.cons false)) ∪
      ((atomicWordFamily (k+1) b).image (List.cons true))
termination_by k b => k+b

theorem quotaHi_pos (w : List Bool) : 0<quotaHi w := by
  rw [quotaHi_eq_index]
  positivity

theorem quotaHi_le_one (w : List Bool) : quotaHi w≤1 := by
  rw [quotaHi_eq_index]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  have E := Nat.succ_le_of_lt (quotaWordIndex_lt w)
  exact_mod_cast E

private theorem atomicWordFamily_disj (U V : Finset (List Bool)) :
    Disjoint (U.image (List.cons false)) (V.image (List.cons true)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨_,_,H⟩ := Finset.mem_image.mp hy
  cases H

private theorem atomicWordFamily_card (k b : ℕ) : (atomicWordFamily k b).card=(k+b).choose k := by
  induction m : k+b using Nat.strong_induction_on generalizing k b with
  | ind m ih =>
    cases b with
    | zero => simp [← m,atomicWordFamily]
    | succ b =>
      cases k with
      | zero => simp [← m,atomicWordFamily]
      | succ k =>
        rw [← m,atomicWordFamily,card_union_of_disjoint (atomicWordFamily_disj _ _),
          card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          ih (k+(b+1)) (by omega) k (b+1) rfl,ih (k+1+b) (by omega) (k+1) b rfl,
          show k+1+(b+1)=(k+b+1)+1 by omega,Nat.choose_succ_succ]
        congr 1 <;> congr 1 <;> omega

theorem atomicQuotaLayer_eq_atomicWordFamily_count (k b : ℕ) (s : ℚ) :
    atomicQuotaLayer k b s=(((atomicWordFamily k b).filter (fun w => quotaHi w≤s)).card : ℚ) := by
  induction m : k+b using Nat.strong_induction_on generalizing k b s with
  | ind m ih =>
    cases b with
    | zero =>
      rw [atomicWordFamily,atomicQuotaLayer]
      have E : quotaHi (List.replicate k false)≤s ↔ 1≤(2:ℚ)^k*s := by
        rw [quotaHi_replicate_false,div_le_iff₀ (by positivity),mul_comm]
      rw [filter_singleton]
      simp only [E]
      split <;> simp
    | succ b =>
      cases k with
      | zero =>
        rw [atomicWordFamily,atomicQuotaLayer,filter_singleton,quotaHi_replicate_true]
        split <;> simp
      | succ k =>
        rw [atomicWordFamily,filter_union,card_union_of_disjoint
          ((atomicWordFamily_disj _ _).mono (filter_subset _ _) (filter_subset _ _)),Nat.cast_add]
        have L : ((atomicWordFamily k (b+1)).image (List.cons false)).filter (fun w => quotaHi w≤s)=
            ((atomicWordFamily k (b+1)).filter (fun w => quotaHi w≤2*s)).image (List.cons false) := by
          ext x
          simp only [mem_filter,mem_image]
          constructor
          · rintro ⟨⟨w,hw,rfl⟩,h⟩
            exact ⟨w,⟨hw,by change quotaHi w/2≤s at h; linarith⟩,rfl⟩
          · rintro ⟨w,⟨hw,h⟩,rfl⟩
            exact ⟨⟨w,hw,rfl⟩,by change quotaHi w/2≤s; linarith⟩
        have R : ((atomicWordFamily (k+1) b).image (List.cons true)).filter (fun w => quotaHi w≤s)=
            ((atomicWordFamily (k+1) b).filter (fun w => quotaHi w≤2*s-1)).image (List.cons true) := by
          ext x
          simp only [mem_filter,mem_image]
          constructor
          · rintro ⟨⟨w,hw,rfl⟩,h⟩
            exact ⟨w,⟨hw,by change (1+quotaHi w)/2≤s at h; linarith⟩,rfl⟩
          · rintro ⟨w,⟨hw,h⟩,rfl⟩
            exact ⟨⟨w,hw,rfl⟩,by change (1+quotaHi w)/2≤s; linarith⟩
        rw [L,R,card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),atomicQuotaLayer]
        split
        · rename_i h
          have E : (atomicWordFamily (k+1) b).filter (fun w => quotaHi w≤2*s-1)=∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro w hw
            have T := (mem_filter.mp hw).2
            linarith only [T,h,quotaHi_pos w]
          rw [E,card_empty,Nat.cast_zero,add_zero]
          exact ih (k+(b+1)) (by omega) k (b+1) _ rfl
        · rename_i h
          have E : (atomicWordFamily k (b+1)).filter (fun w => quotaHi w≤2*s)=atomicWordFamily k (b+1) := by
            apply filter_true_of_mem
            intro w _
            linarith only [quotaHi_le_one w,h]
          rw [E,atomicWordFamily_card]
          exact congrArg (fun z : ℚ => ((k+(b+1)).choose k : ℚ)+z)
            (ih (k+1+b) (by omega) (k+1) b _ rfl)

private theorem word_failure_zero {w : List Bool} (h : failureCount w=0) :
    w=List.replicate (successCount w) false := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    cases a
    · simp only [failureCount] at h
      rw [successCount,show successCount xs+1=(successCount xs).succ by omega,List.replicate_succ]
      exact congrArg (List.cons false) (ih h)
    · simp [failureCount] at h

private theorem word_success_zero {w : List Bool} (h : successCount w=0) :
    w=List.replicate (failureCount w) true := by
  induction w with
  | nil => rfl
  | cons a xs ih =>
    cases a
    · simp [successCount] at h
    · simp only [successCount] at h
      rw [failureCount,show failureCount xs+1=(failureCount xs).succ by omega,List.replicate_succ]
      exact congrArg (List.cons true) (ih h)

private theorem word_counts_replicate_false (k : ℕ) :
    successCount (List.replicate k false)=k ∧ failureCount (List.replicate k false)=0 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp [List.replicate_succ,successCount,failureCount,ih.1,ih.2]

private theorem word_counts_replicate_true (b : ℕ) :
    successCount (List.replicate b true)=0 ∧ failureCount (List.replicate b true)=b := by
  induction b with
  | zero => exact ⟨rfl,rfl⟩
  | succ b ih => simp [List.replicate_succ,successCount,failureCount,ih.1,ih.2]

theorem mem_atomicWordFamily {k b : ℕ} {w : List Bool} :
    w∈atomicWordFamily k b ↔ successCount w=k ∧ failureCount w=b := by
  induction m : k+b using Nat.strong_induction_on generalizing k b w with
  | ind m ih =>
    cases b with
    | zero =>
      rw [atomicWordFamily,mem_singleton]
      exact ⟨fun e => e.symm ▸ word_counts_replicate_false k,
        fun ⟨h₁,h₂⟩ => (word_failure_zero h₂).trans (congrArg (fun t => List.replicate t false) h₁)⟩
    | succ b =>
      cases k with
      | zero =>
        rw [atomicWordFamily,mem_singleton]
        exact ⟨fun e => e.symm ▸ word_counts_replicate_true (b+1),
          fun ⟨h₁,h₂⟩ => (word_success_zero h₁).trans (congrArg (fun t => List.replicate t true) h₂)⟩
      | succ k =>
        rw [atomicWordFamily,mem_union,mem_image,mem_image]
        constructor
        · rintro (⟨w,hw,rfl⟩|⟨w,hw,rfl⟩)
          · have E := (ih (k+(b+1)) (by omega) rfl).mp hw
            simp [successCount,failureCount,E.1,E.2]
          · have E := (ih (k+1+b) (by omega) rfl).mp hw
            simp [successCount,failureCount,E.1,E.2]
        · intro H
          cases w with
          | nil => simp [successCount] at H
          | cons a xs =>
            cases a
            · exact Or.inl ⟨xs,(ih (k+(b+1)) (by omega) rfl).mpr
                ⟨by simpa only [successCount,Nat.add_right_cancel_iff] using H.1,H.2⟩,rfl⟩
            · exact Or.inr ⟨xs,(ih (k+1+b) (by omega) rfl).mpr
                ⟨H.1,by simpa only [failureCount,Nat.add_right_cancel_iff] using H.2⟩,rfl⟩

#print axioms atomicQuotaLayer_eq_atomicWordFamily_count

end HTTrees.ForestAnalytic
