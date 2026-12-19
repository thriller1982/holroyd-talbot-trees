module

public import HTTrees.SpectralCrossOperators
public import HTTrees.SpectralOperatorFactors
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace HTTrees

open scoped BigOperators
variable {V K : Type*} [DecidableEq V] [Field K] [CharZero K]

omit [CharZero K] in
theorem disjointAverage_sum (U : Finset V) (k : ℕ) {I : Type*} (S : Finset I)
    (f : I→Finset V→K) (A : Finset V) :
    disjointAverage U k (fun B => ∑ i∈S,f i B) A=∑ i∈S,disjointAverage U k (f i) A := by
  unfold disjointAverage
  rw [Finset.sum_comm,Finset.sum_div]

omit [CharZero K] in
theorem johnsonCorrect_sum (U : Finset V) (k : ℕ) (c : K) {I : Type*} (S : Finset I)
    (f : I→Finset V→K) (A : Finset V) :
    johnsonCorrect U k c (fun B => ∑ i∈S,f i B) A=∑ i∈S,johnsonCorrect U k c (f i) A := by
  unfold johnsonCorrect johnsonSum
  have E : (∑ x∈A, ∑ y∈U \ A, ∑ i∈S, f i (insert y (A.erase x))) =
      ∑ i∈S, ∑ x∈A, ∑ y∈U \ A, f i (insert y (A.erase x)) := by
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [E,Finset.mul_sum,Finset.mul_sum,Finset.sum_add_distrib]

omit [CharZero K] in
theorem disjointAverage_congr (U A : Finset V) (k : ℕ) {f g : Finset V→K}
    (h : ∀ B∈U.powersetCard k, f B=g B) :
    disjointAverage U k f A=disjointAverage U k g A := by
  unfold disjointAverage
  rw [sliceDisjoint_filter,Finset.sum_congr rfl fun B hB=> h B (Finset.mem_filter.mp hB).1]

omit [CharZero K] in
theorem johnsonCorrect_congr (U A : Finset V) (k : ℕ) (c : K) {f g : Finset V→K}
    (hA : A∈U.powersetCard k) (h : ∀ B∈U.powersetCard k, f B=g B) :
    johnsonCorrect U k c f A=johnsonCorrect U k c g A := by
  unfold johnsonCorrect johnsonSum
  rw [h A hA]
  congr 2
  obtain ⟨hU,hk⟩ := Finset.mem_powersetCard.mp hA
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨hyU,hyA⟩ := Finset.mem_sdiff.mp hy
  apply h
  refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hyU,(Finset.erase_subset _ _).trans hU⟩,?_⟩
  rw [Finset.card_insert_of_notMem (fun t=>hyA (Finset.mem_of_mem_erase t)),Finset.card_erase_of_mem hx,hk]
  have hpos : 0<k := hk ▸ Finset.card_pos.mpr ⟨x,hx⟩
  omega

omit [CharZero K] in
theorem disjointAverage_mul (U A : Finset V) (k : ℕ) (c : K) (f : Finset V→K) :
    disjointAverage U k (fun B=>c*f B) A=c*disjointAverage U k f A := by
  rw [disjointAverage,←Finset.mul_sum,mul_div_assoc,disjointAverage]

theorem disjointAverage_harmonic_cast_falling {U A : Finset V} (hA : A⊆U) {i k : ℕ}
    (hi : i≤k) (hk : k≤U.card-A.card) (f : Finset V→K) (hf : SliceHarmonic U i f) :
    disjointAverage U k (liftSlice i f) A=
      (-1:K)^i*(fallingRatio k (U.card-A.card) i:K)*liftSlice i f A := by
  have H := congrArg (fun q : ℚ=>(q:K)) (choose_quotient_fallingRatio hi hk)
  push_cast at H
  rw [disjointAverage_harmonic_lift hA hi hf,mul_div_assoc,H]

#print axioms johnsonCorrect_congr
#print axioms disjointAverage_harmonic_cast_falling
end HTTrees
