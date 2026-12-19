module

public import HTTrees.ForestShiftedCoefficientCompare
public import HTTrees.QuotaSuccessRatio

@[expose] public section

namespace HTTrees.ForestAnalytic

open ExactCover PowerSeries
open scoped PowerSeries

theorem phi_slice_weighted_first {H : ℚ⟦X⟧} (hH : CoeffNN H) {k M : ℕ} (hk0 : 0<k) (hkM : k≤M) :
    (M : ℚ)*phi k M (X*H)≤(k : ℚ)*phi k M H := by
  have E := quota_nextSuccess_uniform_bound (b:=M-k) hH hk0
  rw [quotaWeight,quotaWeight,show k+(M-k)=M by omega,show k-1+(M-k)=M-1 by omega] at E
  have R := phi_X_mul (k-1) (M-1) H
  rw [show k-1+1=k by omega,show M-1+1=M by omega] at R
  rwa [R]

variable {V : Type*} [DecidableEq V]

/-- At binomial depth M, deleting an isolated optional vertex loses
at most k/M of the shifted rank-k coefficient. -/
theorem c1_isolate_survival {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {v : V} (hv : v∈D) (hi : ∀ w∈D, ¬ G.Adj v w)
    {k m s : ℕ} (hk0 : 0<k) (hkm : k+s≤m) (hm : IsAdmissible G D m) :
    (1-(k : ℚ)/((m-s : ℕ) : ℚ))*
      coeff k (independenceSeries G D (X : ℚ⟦X⟧)*(geom (-1))^s) ≤
      coeff k (independenceSeries G (D.erase v) (X : ℚ⟦X⟧)*(geom (-1))^s) := by
  let H := forestH G D m
  let Z := independenceSeries G D (X : ℚ⟦X⟧)
  let W := independenceSeries G (D.erase v) (X : ℚ⟦X⟧)
  let g : ℚ⟦X⟧ := geom (-1)
  have he (f : ℚ⟦X⟧) : coeff k (Z*g^s*momentSubst f)=phi k (m-s) (H*f) := by
    have Q := phi_qpow_cancel k (m-s) s (by omega) (H*f)
    rw [Nat.sub_add_cancel (by omega : s≤m),
      show (1-X)^s*(H*f)=H*((1-X)^s*f) by ring,
      forest_phi_actual_coeff G D (by omega : k≤m),
      map_mul momentSubst,map_pow,momentSubst_one_sub_X,← mul_assoc] at Q
    exact Q
  have e0 := he 1
  rw [map_one,mul_one,mul_one] at e0
  have e1 := he (1-X)
  rw [momentSubst_one_sub_X,show Z*g^s*g=W*g^s by
    have E : Z=(1+X)*W := independenceSeries_isolated G D hv hi X
    rw [E,show (1+X)*W*g^s*g=((1+X)*g)*(W*g^s) by ring,
      show (1+X)*g=1 from one_add_X_mul_geom_neg,one_mul]] at e1
  change _*coeff k (Z*g^s)≤coeff k (W*g^s)
  rw [e0,e1,mul_comm H,show (1-X)*H=H-X*H by rw [sub_mul,one_mul],phi_sub]
  have F := phi_slice_weighted_first (coeffNN_forestH hG hm) hk0 (show k≤m-s by omega)
  have hM : (0 : ℚ)<((m-s : ℕ) : ℚ) := by exact_mod_cast (show 0<m-s by omega)
  have E := (le_div_iff₀ hM).mpr (show phi k (m-s) (X*H)*((m-s : ℕ) : ℚ)≤(k : ℚ)*phi k (m-s) H from by linarith only [F])
  rw [mul_comm (k : ℚ),mul_div_assoc,mul_comm (phi k (m-s) H)] at E
  rw [sub_mul,one_mul]
  linarith only [E]

#print axioms c1_isolate_survival

end HTTrees.ForestAnalytic
