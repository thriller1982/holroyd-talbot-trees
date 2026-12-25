module

public import HTTrees.SpectralOperatorSum
public import HTTrees.SpectralHarmonicDecomposition

@[expose] public section

namespace HTTrees

open scoped BigOperators

/-- On one lifted harmonic, the squared singular factor is the product
of the signed forward and reverse disjointness multipliers. -/
theorem disjointAverage_squared_harmonic_real {V : Type*} [DecidableEq V]
    (U : Finset V) {k h i : ℕ} (hkh : k+h≤U.card) (hik : i≤k) (hih : i≤h)
    (f : Finset V→ℝ) (hf : SliceHarmonic U i f) :
    let F := liftSlice i f
    let D := disjointAverage U k F
    sliceDot U h D D =
      (fallingRatio k (U.card-h) i:ℝ)*(fallingRatio h (U.card-k) i:ℝ) * sliceDot U k F F := by
  intro F D
  let a := (-1:ℝ)^i*(fallingRatio k (U.card-h) i:ℝ)
  let b := (-1:ℝ)^i*(fallingRatio h (U.card-k) i:ℝ)
  have K : k≤U.card-h := by omega
  have H : h≤U.card-k := by omega
  have rev (X : Finset V) (hX : X∈U.powersetCard k) :
      disjointAverage U h D X=(a*b)*F X := by
    obtain ⟨hx,ck⟩ := Finset.mem_powersetCard.mp hX
    have H₀ (Y : Finset V) (hY : Y∈(U \ X).powersetCard h) : D Y=a*F Y := by
      obtain ⟨hy,ch⟩ := Finset.mem_powersetCard.mp hY
      have E := disjointAverage_harmonic_cast_falling (hy.trans Finset.sdiff_subset) hik
        (by rwa [ch]) f hf
      rw [ch] at E
      exact E
    have H₁ : disjointAverage U h F X=b*F X := by
      have E := disjointAverage_harmonic_cast_falling hx hih (by rwa [ck]) f hf
      rwa [ck] at E
    unfold disjointAverage at *
    rw [Finset.sum_congr rfl H₀,← Finset.mul_sum,mul_div_assoc,H₁,mul_assoc]
    dsimp [a]
    ring
  rw [disjointAverage_adjoint U k h hkh F D]
  unfold sliceDot
  rw [Finset.sum_congr rfl fun X hX=>congrArg (F X*·) (rev X hX)]
  have comm (z : ℝ) : z*(a*b*z)=a*b*(z*z) := by ring
  simp only [comm,← Finset.mul_sum,mul_div_assoc]
  have C : a*b=(fallingRatio k (U.card-h) i:ℝ)*(fallingRatio h (U.card-k) i:ℝ) := by
    dsimp [a,b]
    calc
      _ = ((-1:ℝ)^i*(-1)^i)*((fallingRatio k (U.card-h) i:ℝ)*(fallingRatio h (U.card-k) i:ℝ)) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  rw [C]

#print axioms disjointAverage_squared_harmonic_real

end HTTrees
