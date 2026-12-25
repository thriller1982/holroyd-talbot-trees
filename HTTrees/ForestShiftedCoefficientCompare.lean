module

public import HTTrees.ForestTransitionAffine

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem momentSubst_one_sub_X : momentSubst (1-X)=geom (-1) := by
  rw [map_sub,map_one,momentSubst_X]
  have H := one_add_X_mul_geom_neg
  rw [add_mul,one_mul,← toZ] at H
  exact sub_eq_of_eq_add (H.symm)

/-- Taking a factor q removes one failure at a time, before invoking
positivity of the residual slice. -/
theorem phi_qpow_cancel (k m s : ℕ) (hk : k≤m) (T : ℚ⟦X⟧) :
    phi k (m+s) ((1-X)^s*T)=phi k m T := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show m+(s+1)=m+s+1 by omega,pow_succ',mul_assoc,
      phi_pascal (hk.trans (Nat.le_add_right m s)),ih]

theorem phi_mix_X_le_half {k B : ℕ} {S : ℚ⟦X⟧}
    (hS : CoeffNN S) (hKB : k≤B) (hB : 0<B) :
    2*phi k (k+B) (X*S)≤phi k (k+B) S := by
  have H := phi_mix_affine (k:=k) (B:=B) (S:=S) (F:=X) (a:=0) (b:=1/2) hS (by
    intro K hK
    rw [phi_X_eq_binomial_mean K B hB,zero_mul,zero_add]
    apply mul_le_mul_of_nonneg_right _ (by rw [phi_one]; positivity)
    apply (div_le_iff₀ (by positivity)).mpr
    have Hk : (K : ℚ)≤B := by exact_mod_cast hK.trans hKB
    push_cast
    linarith)
  rw [zero_mul,zero_add] at H
  linarith only [H]

variable {V : Type*} [DecidableEq V]

/-- Monotonicity even after division by (1+z)^s, as long as
the binomial exponent has at least s spare failure positions. -/
theorem forest_coeff_geom_pow_compare {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D J : Finset V} (hs : J⊆D) {k m s : ℕ} (hk : k+s≤m)
    (hD : IsAdmissible G D m) (hJ : IsAdmissible G J m) :
    coeff k (independenceSeries G J (X : ℚ⟦X⟧)*(geom (-1))^s) ≤
      coeff k (independenceSeries G D (X : ℚ⟦X⟧)*(geom (-1))^s) := by
  have Hm (A : Finset V) :
      coeff k (independenceSeries G A (X : ℚ⟦X⟧)*(geom (-1))^s)=
      phi k (m-s) (forestH G A m) := by
    rw [← momentSubst_one_sub_X,← map_pow,
      ← forest_phi_actual_coeff G A (hKM:=show k≤m by omega),mul_comm]
    have H := phi_qpow_cancel k (m-s) s (by omega) (forestH G A m)
    rwa [Nat.sub_add_cancel (by omega : s≤m)] at H
  rw [Hm J,Hm D,← sub_nonneg,← phi_sub]
  exact phi_nonneg _ _ (forestCoefficientComparison_of_acyclic hG _ _ _ hs hJ hD)

#print axioms forest_coeff_geom_pow_compare
#print axioms phi_mix_X_le_half

end HTTrees.ForestAnalytic
