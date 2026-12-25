module

public import HTTrees.SpectralJohnsonOperator
public import HTTrees.SpectralDisjointAdjoint
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HTTrees

open scoped BigOperators
variable {V K : Type*} [DecidableEq V] [Field K] [CharZero K]

def johnsonCorrect (U : Finset V) (k : ℕ) (c : K) (f : Finset V→K) (A : Finset V) : K :=
  (1-c*(k:K)*((U.card:K)-k)/U.card)*f A+c/(U.card:K)*johnsonSum U f A

theorem swap_inter_card_le_one {A B : Finset V} (hd : Disjoint A B) (x y : V) :
    ((insert y (A.erase x))∩B).card≤1 := by
  have H : ((insert y (A.erase x))∩B)⊆{y} := by
    intro z hz
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hz
    rcases Finset.mem_insert.mp hl with rfl | hz
    · simp
    · exact (Finset.disjoint_left.mp hd (Finset.mem_of_mem_erase hz) hr).elim
  simpa using Finset.card_le_card H

omit [CharZero K] in
theorem disjointAverage_zero_of_cross (U : Finset V) (k : ℕ) (f : Finset V→K) (B : Finset V)
    (h : ∀ A∈U.powersetCard k, Disjoint A B → f A=0) :
    disjointAverage U k f B=0 := by
  unfold disjointAverage
  rw [sliceDisjoint_filter,Finset.sum_eq_zero,zero_div]
  intro A hA
  obtain ⟨hA,hAB⟩ := Finset.mem_filter.mp hA
  exact h A hA hAB.symm

omit [CharZero K] in
/-- After restricting to disjoint sets, the identity and the one-swap
terms are supported only on intersections of size zero and one. -/
theorem corrected_disjoint_zero_of_cross_two (U : Finset V) (k : ℕ) (c : K) (f : Finset V→K)
    (B : Finset V) (h : ∀ A∈U.powersetCard k, (A∩B).card≤1 → f A=0) :
    disjointAverage U k (johnsonCorrect U k c f) B=0 := by
  apply disjointAverage_zero_of_cross
  intro A hA hd
  have E := Finset.mem_powersetCard.mp hA
  unfold johnsonCorrect johnsonSum
  rw [h A hA (by simp [Finset.disjoint_iff_inter_eq_empty.mp hd]), mul_zero,zero_add]
  have z : (∑ x∈A, ∑ y∈U \ A, f (insert y (A.erase x)))=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    apply h _ _ (swap_inter_card_le_one hd x y)
    obtain ⟨hU,hN⟩ := Finset.mem_sdiff.mp hy
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hU,(Finset.erase_subset _ _).trans E.1⟩,?_⟩
    rw [Finset.card_insert_of_notMem (fun t=>hN (Finset.mem_of_mem_erase t)),Finset.card_erase_of_mem hx,E.2]
    have hpos : 0<k := E.2 ▸ Finset.card_pos.mpr ⟨x,hx⟩
    omega
  rw [z,mul_zero]

theorem johnsonCorrect_harmonic (U : Finset V) {A : Finset V} (hA : A⊆U) {i : ℕ}
    (hi : i≤A.card) (hU : 0 < U.card) (f : Finset V→K) (hf : SliceHarmonic U i f) (c : K) :
    johnsonCorrect U A.card c (liftSlice i f) A =
      (1-c*(i:K)*((U.card:K)-i+1)/U.card)*liftSlice i f A := by
  have den : (U.card:K)≠0 := by exact_mod_cast hU.ne'
  cases i with
  | zero =>
    simp [johnsonCorrect,johnsonSum,liftSlice,Finset.card_sdiff_of_subset hA,
      Nat.cast_sub (Finset.card_le_card hA), nsmul_eq_mul]
    field_simp
    ring
  | succ i =>
    rw [johnsonCorrect,johnsonSum_harmonic_lift hA hf,Nat.cast_sub hi,
      Nat.cast_sub (by omega : i≤A.card),Nat.cast_sub (Finset.card_le_card hA)]
    push_cast
    field_simp
    ring

#print axioms corrected_disjoint_zero_of_cross_two
#print axioms johnsonCorrect_harmonic
end HTTrees
