module

public import HTTrees.SpectralModeEnergy
public import HTTrees.SpectralSquaredModesReal

@[expose] public section

namespace HTTrees

open scoped BigOperators
variable {V : Type*} [DecidableEq V]

noncomputable def correctedOutput (U : Finset V) (k : ℕ) (c : ℝ) (f : Finset V→ℝ) :=
  disjointAverage U k (johnsonCorrect U k c f)

noncomputable def shiftFactor (n i : ℕ) (c : ℝ) : ℝ :=
  1-c*(i:ℝ)*((n:ℝ)-i+1)/n

noncomputable def forwardFactor (n k h i : ℕ) : ℝ :=
  (-1:ℝ)^i*(fallingRatio k (n-h) i:ℝ)

noncomputable def squaredFactor (n k h i : ℕ) : ℝ :=
  (fallingRatio k (n-h) i:ℝ)*(fallingRatio h (n-k) i:ℝ)

omit [DecidableEq V] in
theorem sliceDot_congr_on (U : Finset V) (k : ℕ) {f g f' g' : Finset V→ℝ}
    (hf : ∀ A∈U.powersetCard k, f A=f' A) (hg : ∀ A∈U.powersetCard k, g A=g' A) :
    sliceDot U k f g = sliceDot U k f' g' := by
  unfold sliceDot
  rw [Finset.sum_congr rfl fun A hA=> by rw [hf A hA,hg A hA]]

omit [DecidableEq V] in
theorem sliceDot_square_mul (U : Finset V) (k : ℕ) (a : ℝ) (f : Finset V→ℝ) :
    sliceDot U k (fun A=>a*f A) (fun A=>a*f A)=a^2*sliceDot U k f f := by
  unfold sliceDot
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  ring

theorem disjointAverage_forwardFactor (U : Finset V) {k h i : ℕ} (hkh : k+h≤U.card)
    (hi : i≤k) (g : Finset V→ℝ) (hg : SliceHarmonic U i g)
    (A : Finset V) (hA : A∈U.powersetCard h) :
    disjointAverage U k (liftSlice i g) A=forwardFactor U.card k h i*liftSlice i g A := by
  obtain ⟨hU,hcard⟩ := Finset.mem_powersetCard.mp hA
  simpa only [hcard,forwardFactor] using
    disjointAverage_harmonic_cast_falling hU hi (by omega) g hg

theorem forwardFactor_square_transport (U : Finset V) {k h i : ℕ} (hkh : k+h≤U.card)
    (hi : i≤k) (hih : i≤h) (g : Finset V→ℝ) (hg : SliceHarmonic U i g) :
    (forwardFactor U.card k h i)^2*sliceDot U h (liftSlice i g) (liftSlice i g)=
      squaredFactor U.card k h i*sliceDot U k (liftSlice i g) (liftSlice i g) := by
  have E := disjointAverage_forwardFactor U hkh hi g hg
  rw [← sliceDot_square_mul,← sliceDot_congr_on U h E E]
  exact disjointAverage_squared_harmonic_real U hkh hi hih g hg

theorem correctedOutput_harmonic_sum (U : Finset V) {k h : ℕ} (hkh : k+h≤U.card) (hU : 0<U.card)
    (c : ℝ) (g : ℕ→Finset V→ℝ) (hg : ∀ i≤k, SliceHarmonic U i (g i))
    (f : Finset V→ℝ) (hf : ∀ B∈U.powersetCard k, f B=∑ i∈Finset.range (k+1), liftSlice i (g i) B)
    (A : Finset V) (hA : A∈U.powersetCard h) :
    correctedOutput U k c f A = ∑ i∈Finset.range (k+1),
      (shiftFactor U.card i c*forwardFactor U.card k h i)*liftSlice i (g i) A := by
  unfold correctedOutput
  calc
    _ = disjointAverage U k (fun B=>∑ i∈Finset.range (k+1),
        (shiftFactor U.card i c)*liftSlice i (g i) B) A := by
      apply disjointAverage_congr
      intro B hB
      rw [johnsonCorrect_congr U B k c hB hf,johnsonCorrect_sum]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hBU,hBk⟩ := Finset.mem_powersetCard.mp hB
      have hik : i≤k := by have := Finset.mem_range.mp hi; omega
      have E := johnsonCorrect_harmonic U hBU (hBk.symm ▸ hik) hU (g i) (hg i hik) c
      simpa only [hBk,shiftFactor] using E
    _ = _ := by
      rw [disjointAverage_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i≤k := by have := Finset.mem_range.mp hi; omega
      rw [disjointAverage_mul,disjointAverage_forwardFactor U hkh hik (g i) (hg i hik) A hA,mul_assoc]

theorem correctedOutput_variance (U : Finset V) {k h : ℕ} (hkh : k+h≤U.card) (hU : 0<U.card)
    (hkh' : k≤h) (c : ℝ) (g : ℕ→Finset V→ℝ) (hg : ∀ i≤k, SliceHarmonic U i (g i))
    (f : Finset V→ℝ) (hf : ∀ B∈U.powersetCard k, f B=∑ i∈Finset.range (k+1), liftSlice i (g i) B) :
    varianceOn (U.powersetCard h) (correctedOutput U k c f) =
      ∑ i∈(Finset.range (k+1)).erase 0,
        ((shiftFactor U.card i c)^2*squaredFactor U.card k h i) *
        sliceDot U k (liftSlice i (g i)) (liftSlice i (g i)) := by
  rw [varianceOn_congr_on U h (correctedOutput_harmonic_sum U hkh hU c g hg f hf),
    varianceOn_harmonic_sum U hkh' (by omega) g _ hg]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i≤k := by have := Finset.mem_range.mp (Finset.mem_of_mem_erase hi); omega
  rw [mul_pow,mul_assoc,forwardFactor_square_transport U hkh hik (hik.trans hkh') (g i) (hg i hik),mul_assoc]

#print axioms correctedOutput_variance
end HTTrees
