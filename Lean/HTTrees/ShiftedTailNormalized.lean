module

public import HTTrees.ShiftedQuotaWeights

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

/-- The finite transform is triangular with diagonal one. Agreement
of its values implies agreement of all corresponding coefficients. -/
theorem coeff_eq_of_phi_prefix {H G : ℚ⟦X⟧} {M k : ℕ}
    (h : ∀ i≤k,phi i M H=phi i M G) : coeff k H=coeff k G := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have He := h k le_rfl
    unfold phi at He
    rw [Finset.sum_range_succ,Finset.sum_range_succ] at He
    simp only [Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one] at He
    have Hsub : (∑ i ∈ Finset.range k,coeff i H*((M-i).choose (k-i) : ℚ)) =
        ∑ i ∈ Finset.range k,coeff i G*((M-i).choose (k-i) : ℚ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have Hi := Finset.mem_range.mp hi
      rw [ih i Hi (fun j hj => h j (hj.trans Hi.le))]
    rw [Hsub] at He
    exact add_left_cancel He

/-- Deleting an initial interval lowers the normalization power
by exactly its size, without changing the usable coefficients. -/
theorem shiftedNormalized_tail_coeff {P : Finset (Finset ℕ)} {m q k : ℕ}
    (hd : DownwardFaces P) (hs : ShiftedFaces P) (he : FacesExtendTo P m)
    (hk : q+k≤m) :
    coeff k (shiftedNormalized (shiftedTail P q) (m-q))=coeff k (shiftedNormalized P m) := by
  apply coeff_eq_of_phi_prefix (M:=m-q)
  intro j hj
  rw [phi_eq_subst_coeff (by omega : j≤m-q),phi_eq_subst_coeff (by omega : j≤m-q),
    shiftedNormalized_substitution,← coeff_shiftedTail_divide hd hs he (show q+j≤m by omega)]
  have HP : geom (-1)^q*shiftedFaceSeries P =
      (1+X)^(m-q)*momentSubst (shiftedNormalized P m) := by
    rw [← shiftedNormalized_substitution P m,← show q+(m-q)=m by omega,pow_add,← mul_assoc,← mul_assoc,
      ← mul_pow,mul_comm (geom (-1)),one_add_X_mul_geom_neg,one_pow,one_mul,Nat.add_sub_cancel_left]
  rw [HP]

#print axioms shiftedNormalized_tail_coeff

end HTTrees
