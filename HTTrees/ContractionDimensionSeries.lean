module

public import HTTrees.GradedContractionSystem
public import HTTrees.CoeffRank

@[expose] public section

namespace HTTrees.ExactCover

open PowerSeries
open scoped PowerSeries

variable {L V M : Type*} [Field L] [AddCommGroup M] [Module L M]

/-- Only the dimension data through index j are needed to extract the
j-th normalized coefficient. -/
noncomputable def GradedContractionSystem.dimensionPrefix (C : GradedContractionSystem L V M)
    (j : ℕ) : ℤ⟦X⟧ :=
  ∑ i ∈ Finset.range (j+1), PowerSeries.C (Module.finrank L (C.piece i) : ℤ) * ratioSeries^i

private theorem dimSeries_rank_step (f g : ℕ → ℤ) (j : ℕ)
    (h0 : f 0 = g 0) (h : ∀ i < j, f (i+1) = g (i+1) + g i) :
    (1+ratioSeries)*(∑ i ∈ Finset.range (j+1), PowerSeries.C (g i)*ratioSeries^i) =
      (∑ i ∈ Finset.range (j+1), PowerSeries.C (f i)*ratioSeries^i) +
      PowerSeries.C (g j)*ratioSeries^(j+1) := by
  let G (i : ℕ) : ℤ⟦X⟧ := PowerSeries.C (g i)*ratioSeries^i
  let F (i : ℕ) : ℤ⟦X⟧ := PowerSeries.C (f i)*ratioSeries^i
  change (1+ratioSeries)*(∑ i ∈ Finset.range (j+1),G i) =
    (∑ i ∈ Finset.range (j+1),F i) + PowerSeries.C (g j)*ratioSeries^(j+1)
  have he (i : ℕ) : ratioSeries*G i = PowerSeries.C (g i)*ratioSeries^(i+1) := by
    dsimp [G]
    rw [pow_succ]
    ac_rfl
  have H (i : ℕ) (hi : i ∈ Finset.range j) : F (i+1) = G (i+1)+ratioSeries*G i := by
    dsimp only [F,G]
    rw [h i (Finset.mem_range.mp hi),map_add,add_mul,pow_succ]
    ac_rfl
  have hF :
      (∑ i ∈ Finset.range (j+1),F i) =
        (∑ i ∈ Finset.range (j+1),G i)+ratioSeries*∑ i ∈ Finset.range j,G i := by
    rw [Finset.sum_range_succ' F j,Finset.sum_range_succ' G j,Finset.mul_sum]
    rw [Finset.sum_congr rfl H,Finset.sum_add_distrib,
      show F 0=G 0 by simp [F,G,h0]]
    abel
  rw [hF,add_mul,one_mul]
  conv_lhs =>
    arg 2
    rw [Finset.sum_range_succ, mul_add,he]
  abel

theorem GradedContractionSystem.dimensionPrefix_kernel_step [Module.Finite L M]
    (C : GradedContractionSystem L V M) (a : V → L) (j : ℕ)
    (h : ∀ i < j, C.Exact a i) :
    (1+ratioSeries)*(C.kernel a).dimensionPrefix j =
      C.dimensionPrefix j + PowerSeries.C (Module.finrank L ((C.kernel a).piece j) : ℤ)*ratioSeries^(j+1) := by
  apply dimSeries_rank_step
  · rw [C.kernel_piece_zero]
  · intro i hi
    exact_mod_cast C.kernel_rank_step a i (h i hi)

theorem coeff_ratio_pow_zero_of_lt {n j : ℕ} (hj : j < n) :
    coeff j (ratioSeries^n) = 0 := by
  rw [ratioSeries,mul_pow,coeff_X_pow_mul',ite_eq_right (not_le_of_gt hj)]

theorem GradedContractionSystem.coeff_dimensionPrefix_kernel [Module.Finite L M]
    (C : GradedContractionSystem L V M) (a : V → L) (j m : ℕ)
    (h : ∀ i < j, C.Exact a i) :
    coeff j ((1-X)^(m+1)*C.dimensionPrefix j) =
      coeff j ((1-X)^m*(C.kernel a).dimensionPrefix j) := by
  apply coeff_transfer_of_kernel _ _ _ m j (C.dimensionPrefix_kernel_step a j h)
  intro i hi
  rw [coeff_C_mul,coeff_ratio_pow_zero_of_lt (by omega),mul_zero]

theorem GradedContractionSystem.coeff_dimensionPrefix_final
    (C : GradedContractionSystem L V M) (j : ℕ) :
    coeff (j+1) ((1-X)^j*C.dimensionPrefix (j+1)) = (Module.finrank L (C.piece (j+1)) : ℤ) := by
  simpa [GradedContractionSystem.dimensionPrefix] using
    coeff_scale_dimension_succ j (j+1+1) (fun i => (Module.finrank L (C.piece i) : ℤ))

#print axioms GradedContractionSystem.coeff_dimensionPrefix_kernel
#print axioms GradedContractionSystem.coeff_dimensionPrefix_final

end HTTrees.ExactCover
