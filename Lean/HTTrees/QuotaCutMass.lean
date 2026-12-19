module

public import HTTrees.QuotaWordIndex

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

def cutLayer (n k t : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun A => A.card=k ∧ (faceIndex A).val<t)

def quotaCutFamily (k b t : ℕ) : Finset (Finset (Fin (k+b))) := cutLayer (k+b) k t

theorem mem_cutLayer {n k t : ℕ} {A : Finset (Fin n)} :
    A∈cutLayer n k t ↔ A.card=k ∧ (faceIndex A).val<t := by simp [cutLayer]

theorem mem_quotaCutFamily {k b t : ℕ} {A : Finset (Fin (k+b))} :
    A∈quotaCutFamily k b t ↔ A.card=k ∧ (faceIndex A).val<t := mem_cutLayer

theorem cutLayer_lexInitial (n k t : ℕ) : LexInitial (cutLayer n k t) k := by
  refine ⟨fun _ h => (mem_cutLayer.mp h).1,?_⟩
  intro A hA B hBk hBA
  exact mem_cutLayer.mpr ⟨hBk,
    (show (faceIndex B).val < (faceIndex A).val from faceIndex_lt_of_lexEarlier hBA).trans (mem_cutLayer.mp hA).2⟩

theorem quotaCutFamily_lexInitial (k b t : ℕ) : LexInitial (quotaCutFamily k b t) k :=
  cutLayer_lexInitial _ _ _

theorem dyadic_delta_sum (f : ℚ → ℚ) (m t : ℕ) :
    (∑ i ∈ Finset.range t,
        (f (((i+1 : ℕ) : ℚ)/2^m)-f ((i : ℚ)/2^m))) =
      f ((t : ℚ)/2^m)-f 0 := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ,ih]; ring

theorem sum_faces_below_index (f : ℕ → ℚ) {n t : ℕ} (ht : t≤2^n) :
    (∑ A ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun A => (faceIndex A).val<t),
      f (faceIndex A).val) = ∑ i ∈ Finset.range t,f i := by
  classical
  apply Finset.sum_bij (fun A _ => (faceIndex A).val)
  · intro A hA
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hA).2
  · intro A hA B hB hEq
    exact faceIndex_injective n (Fin.ext hEq)
  · intro i hi
    have H := Finset.mem_range.mp hi
    let j : Fin (2^n) := ⟨i,H.trans_le ht⟩
    let A := (faceIndexEquiv n).symm j
    have he : faceIndex A=j := (faceIndexEquiv n).apply_symm_apply j
    exact ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he]; exact H⟩,congrArg Fin.val he⟩
  · intros; rfl

theorem faceWord_lastRun_mass {k b : ℕ} (hb : 0<b) {A : Finset (Fin (k+b))} (hA : A.card=k)
    (H : ℚ⟦X⟧) :
    (∑ e ∈ Finset.range (terminalSuccesses (faceWord (toNatFace A) (k+b))+1),coeff e H) =
      ∑ e ∈ Finset.range (k+1),if (lowerBlock (k+b) e)ᶜ⊆A then coeff e H else 0 := by
  let C := toNatFace A
  have HC : C.card=k := (toNatFace_card A).trans hA
  obtain ⟨l,hlm,hl,hafter,hq⟩ := exists_faceWord_last_failure HC (toNatFace_subset A) hb
  have ht : terminalSuccesses (faceWord C (k+b))=k+b-(l+1) := by
    have H := faceWord_terminal_last_failure (d:=k+b-(l+1)) hl
    have E : l+1+(k+b-(l+1))=k+b := by omega
    rw [E] at H
    exact H hafter
  have Hlen : k+b-(l+1)≤k := by
    have H := prefixCount_le_prefix_length C (l+1)
    omega
  change (∑ e ∈ Finset.range (terminalSuccesses (faceWord C (k+b))+1),coeff e H) = _
  rw [ht,← Finset.sum_filter]
  congr 1
  ext e
  rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range,
    ← show toNatFace ((lowerBlock (k+b) e)ᶜ)⊆C ↔ (lowerBlock (k+b) e)ᶜ⊆A from Finset.map_subset_map,
    toNatFace_upperBlock,highBlock_subset_iff_last_failure hlm hl hafter]
  omega

/-- At every full dyadic boundary the quota cut mass equals the
terminal-weight mass of the corresponding initial lex segment. -/
theorem quotaPrefixMass_eq_terminalMass {k b t : ℕ} (hb : 0<b) (ht : t≤2^(k+b))
    (H : ℚ⟦X⟧) :
    quotaPrefixMass H k b ((t : ℚ)/2^(k+b)) = terminalMass k (fun e => coeff e H) (quotaCutFamily k b t) := by
  let f := quotaPrefixMass H k b
  let w (A : Finset (Fin (k+b))) := faceWord (toNatFace A) (k+b)
  let δ (i : ℕ) : ℚ := f (((i+1 : ℕ) : ℚ)/2^(k+b))-f ((i : ℚ)/2^(k+b))
  have Hδ (A : Finset (Fin (k+b))) :
      δ (faceIndex A).val = f (quotaHi (w A))-f (quotaLo (w A)) := by
    simp only [δ,quotaHi_eq_index,quotaLo_eq_index,w,faceWord_length,faceIndex,faceCode,Nat.cast_add,Nat.cast_one]
  have hcount (A : Finset (Fin (k+b))) : successCount (w A)=A.card := by
    rw [show w A=faceWord (toNatFace A) (k+b) from rfl,successCount_faceWord,
      prefixCount_full (toNatFace_subset A),toNatFace_card]
  have hf0 : f 0=0 := quotaPrefixMass_at_zero H k b
  have Hsum := dyadic_delta_sum f (k+b) t
  change (∑ i ∈ Finset.range t,δ i) = f ((t : ℚ)/2^(k+b))-f 0 at Hsum
  rw [hf0,sub_zero] at Hsum
  change f ((t : ℚ)/2^(k+b)) = _
  rw [← Hsum,← sum_faces_below_index δ ht]
  unfold terminalMass
  calc
    _ = ∑ A ∈ quotaCutFamily k b t, δ (faceIndex A).val := by
      symm
      apply Finset.sum_subset
      · intro A hA
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_quotaCutFamily.mp hA).2⟩
      · intro A hA hn
        rw [Hδ]
        have hwrong : successCount (w A)≠k := by
          intro H
          exact hn (mem_quotaCutFamily.mpr ⟨(hcount A).symm.trans H,(Finset.mem_filter.mp hA).2⟩)
        exact quota_word_mass_zero_of_wrong_counts H (w A) (faceWord_length _ _) hwrong
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A hA
      have hA' := (mem_quotaCutFamily.mp hA).1
      have hS := (hcount A).trans hA'
      have hF : failureCount (w A)=b := by
        have hh := quota_counts_add (w A)
        rw [hS,show (w A).length=k+b from faceWord_length _ _] at hh
        omega
      rw [Hδ]
      have HH := quota_full_word_mass H (w A)
      rw [hS,hF] at HH
      rw [HH]
      exact faceWord_lastRun_mass hb hA' H

theorem quotaPrefixMass_eq_cutLayer {n k b t : ℕ} (hm : n=k+b) (hb : 0<b) (ht : t≤2^n)
    (H : ℚ⟦X⟧) :
    quotaPrefixMass H k b ((t : ℚ)/2^n) = terminalMass k (fun e => coeff e H) (cutLayer n k t) := by
  subst n
  exact quotaPrefixMass_eq_terminalMass hb ht H

#print axioms quotaPrefixMass_eq_terminalMass

end HTTrees
