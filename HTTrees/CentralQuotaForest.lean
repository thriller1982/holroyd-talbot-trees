module

public import HTTrees.CentralQuotaGrowth
public import HTTrees.ForestMiddleMomentFinal

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem forestH_constantCoeff_nat {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) (m : ℕ) :
    constantCoeff (forestH G D m)=1 := by
  classical
  rw [forestH,scaleAt_nat,independenceSeries,map_mul,map_pow,map_sub,map_one,constantCoeff_X,sub_zero,one_pow,one_mul,map_sum]
  simp only [map_pow,ratio,map_mul,constantCoeff_X,zero_mul]
  rw [Finset.sum_eq_single (∅ : Finset V)]
  · simp
  · intro A hA hne
    exact zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
  · intro h
    exact False.elim (h (mem_independentFaces.mpr
      ⟨Finset.empty_subset _,by simp [Independent]⟩))

theorem forestH_coeff_zero_nat {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (D : Finset V) (m : ℕ) :
    coeff 0 (forestH G D m)=1 := by
  rw [coeff_zero_eq_constantCoeff,forestH_constantCoeff_nat]

/-- The central cost lower bound for an admissible induced forest. -/
theorem forest_centralQuota_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r : ℕ}
    (hr : 1≤r) (hm : IsAdmissible G D (2*r)) (hD : 4*r≤D.card) :
    (∑ i ∈ Finset.range r, centralGrowth (2*(r : ℚ)) i *
      (((2*r-1-i).choose (r-1-i) : ℕ) : ℚ)) ≤
      quotaWeight (forestH G D (2*r)) (r-1) r := by
  have E := forest_differential hG D hm
  have HE : (2*(r : ℚ))≤(D.card : ℚ)-((2*r : ℤ) : ℚ) := by
    have HD : (4 : ℚ)*r ≤ D.card := by exact_mod_cast hD
    push_cast
    linarith
  have hmZ : ((2*r : ℕ) : ℤ)=2*(r : ℤ) := by push_cast; rfl
  have H0 : 1≤coeff 0 (forestH G D (2*r)) := by rw [← hmZ,forestH_coeff_zero_nat]
  have HH := centralGrowth_quota_bound (coeffNN_forestH hG hm) E HE H0 (r-1) r
  rwa [show r-1+1=r by omega,show r-1+r=2*r-1 by omega] at HH

theorem forest_centralCost_bound {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {r : ℕ}
    (hr : 1≤r) (hm : IsAdmissible G D (2*r)) (hD : 4*r≤D.card) :
    (∑ i ∈ Finset.range r, centralGrowth (2*(r : ℚ)) i *
      (((2*r-1-i).choose (r-1-i) : ℕ) : ℚ)) ≤ momentL G D r X := by
  rw [momentL_eq_phi]
  have he := phi_X_mul (r-1) (r-1+r) (forestH G D (2*r))
  rw [show r-1+1=r by omega,show r-1+r+1=2*r by omega] at he
  rw [he]
  exact forest_centralQuota_bound hG D hr hm hD

#print axioms forest_centralQuota_bound

end HTTrees.ForestAnalytic
