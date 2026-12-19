module

public import HTTrees.TreeJ2ExactAmbient
public import HTTrees.TreeJ7Normalization

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries ExactCover
open scoped PowerSeries

/-- All J7 central costs admit the same error allowance as J2.
Only the constant coefficient of the relevant ambient numerator
is needed: both ordinary numerators and the exceptional deletion
numerator have constant coefficient one. -/
theorem j7_error_of_constant_le_one {n r p q : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (hr : 62≤r) (hm : IsAdmissible G Finset.univ (2*r:ℤ)) (hn : 4*r≤n)
    (A : ExteriorAmbient n) (hpq : p+q≤2*r-2)
    (hA : coeff 0 (A.normalization (p+q))≤1) :
    A.cutError p q≤(2/1000000)*c1P G r := by
  rw [ExteriorAmbient.cutError]
  have C : ((p+q).choose p:ℚ)≤((2*r-2).choose (r-1):ℚ) := by
    have H := Nat.choose_le_middle p (2*r-2)
    rw [show (2*r-2)/2=r-1 by omega] at H
    exact_mod_cast (Nat.choose_le_choose p hpq).trans H
  have E := forest_centralCost_cubic_error hG Finset.univ hr hm
    (by simpa using hn)
  have hc : (62:ℚ)≤r := by exact_mod_cast hr
  have hC : (1:ℚ)≤(2/1000000)*3*(r:ℚ)^3 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℚ)≤62) hc 3]
  calc
    _ ≤ 1*((p+q).choose p:ℚ) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ ≤ ((2*r-2).choose (r-1):ℚ) := by rwa [one_mul]
    _ ≤ (2/1000000)*c1P G r := by
      have U := mul_le_mul_of_nonneg_right hC (show (0:ℚ)≤((2*r-2).choose (r-1):ℚ) by positivity)
      have V := mul_le_mul_of_nonneg_left E.le (by norm_num : (0:ℚ)≤2/1000000)
      unfold c1P
      nlinarith only [U,V]

theorem j7_normalized_deletion_constant {V : Type*} [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) (D : Finset V) (m : ℕ) (Q : ℤ⟦X⟧) (hm : 0<m) :
    coeff 0 (dimensionNormalize m (independenceSeries G D X+X*Q))=1 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [dimensionNormalize_add,dimensionNormalize_X_mul,map_add,coeff_zero_X_mul,add_zero,
      dimensionNormalize_forestH]
    exact forestH_coeff_zero_nat G D _

#print axioms j7_error_of_constant_le_one
#print axioms j7_normalized_deletion_constant

end HTTrees.Exterior
