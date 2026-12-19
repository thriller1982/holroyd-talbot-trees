module

public import HTTrees.CappedPrefixProjection

@[expose] public section

namespace HTTrees

open PowerSeries ForestAnalytic
open scoped PowerSeries

/-- Face-count generating function normalized at exponent m. -/
noncomputable def shiftedNormalized (P : Finset (Finset ℕ)) (m : ℕ) : ℚ⟦X⟧ :=
  (1-X)^m * ∑ A ∈ P, ratio^A.card

theorem shiftedNormalized_substitution (P : Finset (Finset ℕ)) (m : ℕ) :
    (1+X)^m * momentSubst (shiftedNormalized P m) = shiftedFaceSeries P := by
  simp only [shiftedNormalized,map_mul,map_pow,map_one,map_sub,momentSubst_X,map_sum,
    momentSubst_ratio,shiftedFaceSeries]
  rw [← mul_assoc,← mul_pow,mul_sub,mul_one,toZ_cancel,add_sub_cancel_right,one_pow,one_mul]

/-- At the stopping prefix, projection fibres have weight equal
to the cumulative coefficients through the number of forced successes. -/
theorem projectionFiber_terminalWeight {P : Finset (Finset ℕ)} {C : Finset ℕ} {k b q : ℕ}
    (hdown : DownwardFaces P) (hshift : ShiftedFaces P) (hext : FacesExtendTo P (k+b))
    (hC : C.card=k) (hBox : C ⊆ Finset.range (k+b)) (hq0 : 0 < q) (hq : q ≤ k+b)
    (hquota : q-prefixCount C q=b) (hb : 0 < b) (hlast : q-1 ∉ C) :
    ((projectionFiber P k b C).card : ℚ) =
      ∑ i ∈ Finset.range (k-prefixCount C q+1), coeff i (shiftedNormalized P (k+b)) := by
  let i := prefixCount C q
  let H := shiftedNormalized P (k+b)
  have hi : i ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq hC
  rw [projectionFiber_coefficient hdown hshift hext hC hBox hq0 hq hquota hb hlast]
  change coeff k (shiftedFaceSeries P*momentSubst (X^i*(1-X)^b)) =
    ∑ u ∈ Finset.range (k-i+1), coeff u H
  have HC := phi_eq_subst_coeff (Nat.le_add_right k b) ((X^i*(1-X)^b)*H)
  rw [map_mul momentSubst,mul_comm (momentSubst (X^i*(1-X)^b)),← mul_assoc,
    shiftedNormalized_substitution] at HC
  rw [← HC,show (X^i*(1-X)^b)*H = X^i*((1-X)^b*H) by ring]
  have HS := phi_X_pow_mul (k-i) (k-i+b) i ((1-X)^b*H)
  rw [Nat.sub_add_cancel hi,show k-i+b+i=k+b by omega] at HS
  rw [HS]
  have Hpass (c : ℕ) : phi (k-i) (k-i+c) ((1-X)^c*H) = phi (k-i) (k-i) H := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [pow_succ',mul_assoc,show k-i+(c+1)=(k-i+c)+1 by omega,
        phi_pascal (Nat.le_add_right _ _),ih]
  rw [Hpass]
  simp [phi]

#print axioms projectionFiber_terminalWeight

end HTTrees
