module

public import HTTrees.QuotaFaceWord
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace HTTrees

open ForestAnalytic

theorem quotaWordIndex_append (xs ys : List Bool) :
    quotaWordIndex (xs++ys)=quotaWordIndex xs*2^ys.length+quotaWordIndex ys := by
  induction xs with
  | nil => simp [quotaWordIndex]
  | cons h xs ih =>
    cases h <;> simp only [List.cons_append,quotaWordIndex,ih,List.length_append,pow_add] <;> ring

def faceCode (A : Finset ℕ) (m : ℕ) : ℕ := quotaWordIndex (faceWord A m)

theorem faceCode_lt (A : Finset ℕ) (m : ℕ) : faceCode A m<2^m := by
  simpa only [faceCode,faceWord_length] using quotaWordIndex_lt (faceWord A m)

@[simp] theorem faceCode_zero (A : Finset ℕ) : faceCode A 0=0 := rfl

theorem faceCode_succ (A : Finset ℕ) (m : ℕ) :
    faceCode A (m+1)=2*faceCode A m+if m∈A then 0 else 1 := by
  unfold faceCode
  rw [faceWord,quotaWordIndex_append]
  by_cases h : m∈A <;> simp [h,quotaWordIndex,mul_comm]

theorem faceCode_congr {A B : Finset ℕ} {m : ℕ} (h : ∀ i<m,i∈A ↔ i∈B) :
    faceCode A m=faceCode B m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [faceCode_succ,faceCode_succ,ih (fun i hi => h i (by omega))]
    simp only [h m (Nat.lt_succ_self m)]

theorem faceCode_injective_prefix {m : ℕ} {A B : Finset ℕ}
    (h : faceCode A m=faceCode B m) : ∀ i<m,i∈A ↔ i∈B := by
  induction m with
  | zero => exact fun i hi => False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    rw [faceCode_succ,faceCode_succ] at h
    have H₀ : faceCode A m=faceCode B m := by split at h <;> split at h <;> omega
    have H₁ : m∈A ↔ m∈B := by by_cases hA : m∈A <;> by_cases hB : m∈B <;> simp_all
    intro i hi
    by_cases hm : i=m
    · simpa only [hm] using H₁
    · exact ih H₀ _ (by omega)

theorem faceCode_lt_of_first_difference {A B : Finset ℕ} {m x : ℕ} (hxm : x<m)
    (hx : x∈A) (hn : x∉B) (h : ∀ i<x,i∈A ↔ i∈B) :
    faceCode A m<faceCode B m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [faceCode_succ,faceCode_succ]
    by_cases he : x=m
    · subst x
      rw [faceCode_congr h,ite_eq_left hx,ite_eq_right hn]
      omega
    · have H := ih (by omega)
      split <;> split <;> omega

theorem faceCode_complementNat (A : Finset ℕ) (m : ℕ) :
    faceCode (Finset.range m\A) m+faceCode A m+1=2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have H := faceCode_congr (m:=m) (A:=Finset.range (m+1)\A) (B:=Finset.range m\A)
      (fun i hi => by simp [hi,hi.trans (Nat.lt_succ_self m)])
    rw [faceCode_succ,faceCode_succ,H,pow_succ]
    by_cases h : m∈A <;> simp [h] <;> omega

def faceIndex {n : ℕ} (A : Finset (Fin n)) : Fin (2^n) :=
  ⟨faceCode (toNatFace A) n,faceCode_lt _ _⟩

theorem faceIndex_injective (n : ℕ) : Function.Injective (faceIndex (n:=n)) := by
  intro A B he
  have H := faceCode_injective_prefix (congrArg Fin.val he)
  apply toNatFace_inj
  ext i
  by_cases hi : i<n
  · exact H i hi
  · have hA : i∉toNatFace A := fun h => hi (Finset.mem_range.mp (toNatFace_subset A h))
    have hB : i∉toNatFace B := fun h => hi (Finset.mem_range.mp (toNatFace_subset B h))
    simp [hA,hB]

noncomputable def faceIndexEquiv (n : ℕ) : Finset (Fin n) ≃ Fin (2^n) :=
  Equiv.ofBijective faceIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨faceIndex_injective n,by simp [Fintype.card_finset]⟩)

theorem faceIndex_lt_of_lexEarlier {n : ℕ} {A B : Finset (Fin n)} (h : lexEarlier A B) :
    faceIndex A<faceIndex B := by
  obtain ⟨x,hx,hn,H⟩ := eq_on_early_of_lexEarlier h
  change faceCode (toNatFace A) n<faceCode (toNatFace B) n
  apply faceCode_lt_of_first_difference x.isLt
  · exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
  · intro hm
    obtain ⟨j,hj,hEq⟩ := Finset.mem_map.mp hm
    exact hn (Fin.val_injective hEq ▸ hj)
  · intro i hi
    let j : Fin n := ⟨i,hi.trans x.isLt⟩
    have hJ (C : Finset (Fin n)) : i∈toNatFace C ↔ j∈C := by
      constructor
      · intro h
        obtain ⟨u,hu,he⟩ := Finset.mem_map.mp h
        exact Fin.val_injective (show u.val=j.val from he) ▸ hu
      · exact fun h => Finset.mem_map.mpr ⟨j,h,rfl⟩
    rw [hJ,hJ]
    exact (H j hi).symm

theorem faceIndex_lt_iff {n : ℕ} {A B : Finset (Fin n)} :
    faceIndex A<faceIndex B ↔ lexEarlier A B := by
  constructor
  · intro h
    rcases lexEarlier_trichotomy (A:=A) (B:=B) with H | rfl | H
    · exact H
    · exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (faceIndex_lt_of_lexEarlier H))
  · exact faceIndex_lt_of_lexEarlier

theorem toNatFace_complement {n : ℕ} (A : Finset (Fin n)) :
    toNatFace Aᶜ = Finset.range n\toNatFace A := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr i.isLt,by
      intro h
      obtain ⟨j,hj,hEq⟩ := Finset.mem_map.mp h
      exact Finset.mem_compl.mp hi (Fin.val_injective hEq ▸ hj)⟩
  · intro h
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp h
    let i : Fin n := ⟨x,Finset.mem_range.mp hx⟩
    exact Finset.mem_map.mpr ⟨i,Finset.mem_compl.mpr (fun hm => hn (Finset.mem_map.mpr ⟨i,hm,rfl⟩)),rfl⟩

theorem faceIndex_complement {n : ℕ} (A : Finset (Fin n)) :
    (faceIndex Aᶜ).val+(faceIndex A).val+1=2^n := by
  change faceCode (toNatFace Aᶜ) n+faceCode (toNatFace A) n+1=2^n
  rw [toNatFace_complement,faceCode_complementNat]

#print axioms faceIndex_lt_iff
#print axioms faceIndex_complement

end HTTrees
