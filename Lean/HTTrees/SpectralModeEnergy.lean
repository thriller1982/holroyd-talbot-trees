module

public import HTTrees.SpectralHarmonicOrthogonal
public import HTTrees.SpectralVariance

@[expose] public section

namespace HTTrees

open scoped BigOperators
variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem sliceDot_nonnegative (U : Finset V) (k : ℕ) (f : Finset V→ℝ) :
    0≤sliceDot U k f f := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun A _=>mul_self_nonneg (f A)
  · positivity

theorem avgOn_positive_harmonic_zero (U : Finset V) {k i : ℕ} (hi : 0 < i) (hik : i≤k)
    (f : Finset V→ℝ) (hf : SliceHarmonic U i f) :
    avgOn (U.powersetCard k) (liftSlice i f)=0 := by
  have Z := sliceHarmonic_lower hf (Finset.empty_subset U) (by simpa using hi)
  have Z' : liftSlice i f U=0 := by simpa [upperSliceSum,liftSlice] using Z
  rw [avgOn,sliceLift_sum_lifts hik,Z',mul_zero,zero_div]

theorem sliceDot_harmonic_sum (U : Finset V) (k : ℕ) (S : Finset ℕ) (g : ℕ→Finset V→ℝ)
    (a : ℕ→ℝ) (hg : ∀ i∈S, SliceHarmonic U i (g i)) :
    let F : Finset V→ℝ := fun A => ∑ i∈S, a i*liftSlice i (g i) A
    sliceDot U k F F=∑ i∈S, (a i)^2*sliceDot U k (liftSlice i (g i)) (liftSlice i (g i)) := by
  intro F
  have expand : sliceDot U k F F =
      ∑ i∈S, ∑ j∈S, (a i*a j)*sliceDot U k (liftSlice i (g i)) (liftSlice j (g j)) := by
    unfold F sliceDot
    simp only [Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro A hA
    ring
  rw [expand]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · ring
  · intro j hj hji
    rw [liftSlice_dot_orthogonal U k i j hji.symm _ _ (hg i hi) (hg j hj), mul_zero]
  · exact fun E=>(E hi).elim

/-- Only the constant mode contributes to the mean of a sum of harmonic lifts. -/
theorem avgOn_harmonic_sum (U : Finset V) {k q : ℕ} (hq : q≤k) (hk : k≤U.card)
    (g : ℕ→Finset V→ℝ) (a : ℕ→ℝ) (hg : ∀ i≤q, SliceHarmonic U i (g i)) :
    avgOn (U.powersetCard k) (fun A=>∑ i∈Finset.range (q+1), a i*liftSlice i (g i) A)=a 0*g 0 ∅ := by
  unfold avgOn
  rw [Finset.sum_comm,Finset.sum_div,Finset.sum_eq_single 0]
  · simp only [liftSlice,Finset.powersetCard_zero,Finset.sum_singleton,Finset.sum_const,
      nsmul_eq_mul]
    have hn : (0:ℝ) < (U.powersetCard k).card := by
      exact_mod_cast (show 0<(U.powersetCard k).card by rw [Finset.card_powersetCard]; exact Nat.choose_pos hk)
    rw [mul_div_cancel_left₀ _ hn.ne']
  · intro i hi hn
    rw [← Finset.mul_sum,mul_div_assoc,← avgOn,avgOn_positive_harmonic_zero U (Nat.pos_of_ne_zero hn)
      (by have := Finset.mem_range.mp hi; omega) (g i) (hg i (by have := Finset.mem_range.mp hi; omega)),mul_zero]
  · simp

theorem varianceOn_harmonic_sum (U : Finset V) {k q : ℕ} (hq : q≤k) (hk : k≤U.card)
    (g : ℕ→Finset V→ℝ) (a : ℕ→ℝ) (hg : ∀ i≤q, SliceHarmonic U i (g i)) :
    varianceOn (U.powersetCard k) (fun A=>∑ i∈Finset.range (q+1), a i*liftSlice i (g i) A)=
      ∑ i∈(Finset.range (q+1)).erase 0, (a i)^2*sliceDot U k (liftSlice i (g i)) (liftSlice i (g i)) := by
  rw [varianceOn,avgOn_harmonic_sum U hq hk g a hg]
  have E (F : Finset V→ℝ) : avgOn (U.powersetCard k) (fun A=>F A^2) = sliceDot U k F F := by
    simp [avgOn,sliceDot,pow_two,Finset.card_powersetCard]
  rw [E,sliceDot_harmonic_sum U k _ g a (fun i hi=>hg i (by have := Finset.mem_range.mp hi; omega))]
  rw [← Finset.sum_erase_add _ _ (by simp : 0∈Finset.range (q+1))]
  have C : sliceDot U k (liftSlice 0 (g 0)) (liftSlice 0 (g 0))=g 0 ∅ * g 0 ∅ := by
    simp only [sliceDot,liftSlice,Finset.powersetCard_zero,Finset.sum_singleton,Finset.sum_const,
      nsmul_eq_mul,Finset.card_powersetCard]
    have hn : (0:ℝ)<U.card.choose k := by exact_mod_cast Nat.choose_pos hk
    rw [mul_div_cancel_left₀ _ hn.ne']
  rw [C]
  ring

omit [DecidableEq V] in
theorem varianceOn_congr_on (U : Finset V) (k : ℕ) {f g : Finset V→ℝ}
    (h : ∀ A∈U.powersetCard k, f A = g A) :
    varianceOn (U.powersetCard k) f = varianceOn (U.powersetCard k) g := by
  simp only [varianceOn,avgOn]
  rw [Finset.sum_congr rfl h,Finset.sum_congr rfl (fun A hA=>congrArg (·^2) (h A hA))]

#print axioms sliceDot_harmonic_sum
#print axioms varianceOn_harmonic_sum
end HTTrees
