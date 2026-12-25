module

public import HTTrees.QuotaWordDyadic
public import HTTrees.CappedFiberWeights
public import HTTrees.CrossPrefix
public import HTTrees.LexTerminalWeights

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

/-- False encodes a present coordinate, true an absent coordinate. -/
def faceWord (A : Finset ℕ) : ℕ → List Bool
  | 0 => []
  | m+1 => faceWord A m ++ [decide (m∉A)]

@[simp] theorem faceWord_length (A : Finset ℕ) (m : ℕ) : (faceWord A m).length=m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [faceWord,ih]

theorem successCount_append (xs ys : List Bool) :
    successCount (xs++ys)=successCount xs+successCount ys := by
  induction xs with
  | nil => simp [successCount]
  | cons h xs ih => cases h <;> simp only [List.cons_append,successCount,ih] <;> omega

theorem failureCount_append (xs ys : List Bool) :
    failureCount (xs++ys)=failureCount xs+failureCount ys := by
  induction xs with
  | nil => simp [failureCount]
  | cons h xs ih => cases h <;> simp only [List.cons_append,failureCount,ih] <;> omega

theorem successCount_faceWord (A : Finset ℕ) (m : ℕ) :
    successCount (faceWord A m)=prefixCount A m := by
  induction m with
  | zero => simp [faceWord,successCount,prefixCount]
  | succ m ih =>
    rw [faceWord,successCount_append,ih,prefixCount_succ_exact]
    by_cases h : m∈A <;> simp [h,successCount]

theorem failureCount_faceWord (A : Finset ℕ) (m : ℕ) :
    failureCount (faceWord A m)=m-prefixCount A m := by
  have H := quota_counts_add (faceWord A m)
  rw [successCount_faceWord,faceWord_length] at H
  omega

theorem terminalSuccesses_append_true (xs : List Bool) :
    terminalSuccesses (xs++[true])=0 := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    cases h
    · simp [terminalSuccesses,failureCount_append,failureCount,ih]
    · simpa only [List.cons_append,terminalSuccesses] using ih

theorem terminalSuccesses_append_false (xs : List Bool) :
    terminalSuccesses (xs++[false])=terminalSuccesses xs+1 := by
  induction xs with
  | nil => rfl
  | cons h xs ih =>
    cases h
    · by_cases hf : failureCount xs=0
      · simp [terminalSuccesses,failureCount_append,successCount_append,failureCount,successCount,hf]
      · simp [terminalSuccesses,failureCount_append,failureCount,hf,ih]
    · simpa only [List.cons_append,terminalSuccesses] using ih

theorem faceWord_terminal_last_failure {A : Finset ℕ} {l d : ℕ}
    (hl : l∉A) (hd : ∀ x,l<x → x<l+1+d → x∈A) :
    terminalSuccesses (faceWord A (l+1+d))=d := by
  induction d with
  | zero => simp [faceWord,hl,terminalSuccesses_append_true]
  | succ d ih =>
    rw [show l+1+(d+1)=(l+1+d)+1 by omega,faceWord]
    have hm : l+1+d∈A := hd _ (by omega) (by omega)
    simp only [hm,not_true_eq_false,decide_false,terminalSuccesses_append_false]
    rw [ih (fun x hx hm => hd x hx (by omega))]

theorem exists_faceWord_last_failure {C : Finset ℕ} {k b : ℕ} (hC : C.card=k)
    (hBox : C⊆Finset.range (k+b)) (hb : 0<b) :
    ∃ l : ℕ, l<k+b ∧ l∉C ∧ (∀ x,l<x → x<k+b → x∈C) ∧
      l+1-prefixCount C (l+1)=b := by
  let R := Finset.range (k+b)
  let D := R\C
  have hD : D.card=b := by rw [Finset.card_sdiff_of_subset hBox,Finset.card_range,hC,Nat.add_sub_cancel_left]
  have hDn : D.Nonempty := Finset.card_pos.mp (hD.symm ▸ hb)
  let l := D.max' hDn
  have hl := Finset.mem_sdiff.mp (D.max'_mem hDn)
  have he : l<k+b := Finset.mem_range.mp hl.1
  have hd : D⊆Finset.range (l+1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (D.le_max' x hx))
  refine ⟨l,he,hl.2,?_,?_⟩
  · intro x hlx hxm
    by_contra hn
    have H := D.le_max' x (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hxm,hn⟩)
    exact (not_lt_of_ge H) hlx
  · have H : Finset.range (l+1)\C=D := by
      apply Finset.Subset.antisymm
      · exact Finset.sdiff_subset_sdiff_left _ (Finset.range_subset_range.mpr (by omega))
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨hd hx,(Finset.mem_sdiff.mp hx).2⟩
    rw [← hD,← H]
    have Hc := Finset.card_sdiff_add_card_inter (s:=Finset.range (l+1)) (t:=C)
    unfold prefixCount
    rw [Finset.inter_comm C,Finset.card_range] at *
    omega

/-- The suffix-weight count of a specified finite word agrees with
its last absent coordinate. -/
theorem highBlock_subset_iff_last_failure {C : Finset ℕ} {m l e : ℕ}
    (hlm : l<m) (hl : l∉C) (hafter : ∀ x,l<x → x<m → x∈C) :
    highBlock m e⊆C ↔ e≤m-(l+1) := by
  constructor
  · intro h
    by_contra! hne
    exact hl (h (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlm,by
      simp only [Finset.mem_range]; omega⟩))
  · intro h x hx
    obtain ⟨hx0,hx1⟩ := Finset.mem_sdiff.mp hx
    have hx0' := Finset.mem_range.mp hx0
    simp only [Finset.mem_range] at hx1
    exact hafter x (by omega) hx0'

/-- The mass assigned to a dyadic cell by the quota law is exactly
the number of preimages of its projected set. -/
theorem quotaFaceWord_cell_eq_fibre {P : Finset (Finset ℕ)} {C : Finset ℕ} {k b : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P (k+b))
    (hC : C.card=k) (hBox : C⊆Finset.range (k+b)) (hb : 0<b) :
    let H := shiftedNormalized P (k+b)
    let w := faceWord C (k+b)
    quotaPrefixMass H k b (quotaHi w)-quotaPrefixMass H k b (quotaLo w) =
      ((projectionFiber P k b C).card : ℚ) := by
  let H := shiftedNormalized P (k+b)
  let w := faceWord C (k+b)
  obtain ⟨l,hlm,hl,hafter,hq⟩ := exists_faceWord_last_failure hC hBox hb
  have hs : successCount w=k := by rw [show w=faceWord C (k+b) from rfl,successCount_faceWord,prefixCount_full hBox,hC]
  have hf : failureCount w=b := by rw [show w=faceWord C (k+b) from rfl,failureCount_faceWord,prefixCount_full hBox,hC,Nat.add_sub_cancel_left]
  have ht : terminalSuccesses w=k+b-(l+1) := by
    have H := faceWord_terminal_last_failure (d:=k+b-(l+1)) hl
    have E : l+1+(k+b-(l+1))=k+b := by omega
    rw [E] at H
    exact H hafter
  have HF := projectionFiber_terminalWeight hdown hshift hext hC hBox
    (q:=l+1) (by omega) (by omega) hq hb (by simpa using hl)
  have hw := quota_full_word_mass H w
  rw [hs,hf,ht] at hw
  change _ = _ at hw
  rw [HF]
  rw [show k+b-(l+1)=k-prefixCount C (l+1) by
    have H := prefixCount_le_prefix_length C (l+1)
    omega] at hw
  exact hw

#print axioms quotaFaceWord_cell_eq_fibre

end HTTrees
