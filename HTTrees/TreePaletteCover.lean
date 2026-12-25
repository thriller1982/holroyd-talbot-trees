module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace HTTrees

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- Allocate the requested sizes from a common palette. Every
required colour can be included if total capacity suffices. -/
theorem finite_palettes_cover (D : Finset I) (U R : Finset J) (a : I → ℕ)
    (hRU : R⊆U) (ha : ∀ i∈D, a i≤U.card)
    (hR : R.card≤∑ i∈D,a i) :
    ∃ C : I → Finset J, (∀ i∈D, C i⊆U ∧ (C i).card=a i) ∧
      ∀ x∈R,∃ i∈D,x∈C i := by
  induction D using Finset.induction_on generalizing R with
  | empty =>
    have hz : R.card≤0 := by simpa using hR
    have e : R=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    exact ⟨fun _ => ∅,by simp [e]⟩
  | @insert i D hi ih =>
    have haI := ha i (Finset.mem_insert_self _ _)
    have haD (j : I) (hj : j∈D) := ha j (Finset.mem_insert_of_mem hj)
    have h : R.card≤a i+∑ j∈D,a j := by simpa only [Finset.sum_insert hi] using hR
    by_cases hI : R.card≤a i
    · obtain ⟨W,hW,hc⟩ := Finset.exists_subset_card_eq (s:=U\R) (n:=a i-R.card) (by
        rw [Finset.card_sdiff_of_subset hRU]
        omega)
      have hd : Disjoint R W := Finset.disjoint_left.mpr (fun x hx hxW => (Finset.mem_sdiff.mp (hW hxW)).2 hx)
      have hc' : (R∪W).card=a i := by rw [Finset.card_union_of_disjoint hd,hc]; omega
      obtain ⟨C,hC,_⟩ := ih ∅ (Finset.empty_subset _) haD (by simp)
      refine ⟨Function.update C i (R∪W),?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [Function.update_self]
          exact ⟨Finset.union_subset hRU (hW.trans Finset.sdiff_subset),hc'⟩
        · rw [Function.update_of_ne (show j≠i by intro he; subst j; exact hi hj)]
          exact hC j hj
      · intro x hx
        refine ⟨i,Finset.mem_insert_self _ _,?_⟩
        rw [Function.update_self]
        exact Finset.mem_union.mpr (Or.inl hx)
    · obtain ⟨W,hW,hc⟩ := Finset.exists_subset_card_eq (s:=R) (n:=a i) (by omega)
      have hR' : (R\W).card≤∑ j∈D,a j := by
        rw [Finset.card_sdiff_of_subset hW,hc]
        omega
      obtain ⟨C,hC,hcover⟩ := ih (R\W) (Finset.sdiff_subset.trans hRU) haD hR'
      refine ⟨Function.update C i W,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [Function.update_self]
          exact ⟨hW.trans hRU,hc⟩
        · rw [Function.update_of_ne (show j≠i by intro he; subst j; exact hi hj)]
          exact hC j hj
      · intro x hx
        by_cases hxW : x∈W
        · exact ⟨i,Finset.mem_insert_self _ _,by simpa using hxW⟩
        · obtain ⟨j,hj,hxj⟩ := hcover x (Finset.mem_sdiff.mpr ⟨hx,hxW⟩)
          exact ⟨j,Finset.mem_insert_of_mem hj,by
            rwa [Function.update_of_ne (show j≠i by intro he; subst j; exact hi hj)]⟩

theorem finite_palettes_cover_star (D : Finset I) (U S P : Finset J) (a : I → ℕ)
    (hS : S⊆U) (hP : P⊆U) (hSP : Disjoint S P)
    (ha : ∀ i∈D, a i+S.card≤U.card)
    (hR : U.card≤S.card+P.card+∑ i∈D,a i) :
    ∃ C : I → Finset J, (∀ i∈D, C i⊆U \ S ∧ (C i).card=a i) ∧
      ∀ x∈U, x∈S ∨ x∈P ∨ ∃ i∈D,x∈C i := by
  let R := U \ (S∪P)
  have hRU : R⊆U \ S := by
    intro x hx
    obtain ⟨hxU,hxSP⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxU,fun hxS => hxSP (Finset.mem_union.mpr (Or.inl hxS))⟩
  have hc : R.card≤∑ i∈D,a i := by
    dsimp only [R]
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hS hP),Finset.card_union_of_disjoint hSP]
    omega
  obtain ⟨C,hC,hcover⟩ := finite_palettes_cover D (U \ S) R a hRU
    (fun i hi => by rw [Finset.card_sdiff_of_subset hS]; have := ha i hi; omega) hc
  refine ⟨C,hC,?_⟩
  intro x hxU
  by_cases hxS : x∈S
  · exact Or.inl hxS
  by_cases hxP : x∈P
  · exact Or.inr (Or.inl hxP)
  exact Or.inr (Or.inr (hcover x (Finset.mem_sdiff.mpr ⟨hxU,by simp [hxS,hxP]⟩)))

#print axioms finite_palettes_cover_star
#print axioms finite_palettes_cover

end HTTrees
