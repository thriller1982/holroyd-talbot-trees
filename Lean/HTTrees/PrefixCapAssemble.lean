module

public import HTTrees.PrefixFiniteUnified
public import HTTrees.ShiftedQuotaWeights

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- All estimates have the same form once their finite integer tests are
discharged. Separate hypotheses distinguish the disjoint arithmetic regimes. -/
theorem prefix_phi_cap_regular_from_checks {k a i j : ℕ} {s : ℚ}
    (hk : 100 ≤ k) (ha : a ≤ 2) (hij : i+j ≤ 9)
    (hs0 : -6 ≤ s) (hs6 : s ≤ 6)
    (checked : k ≤ 170 → prefixRankCheck k a false = true)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k : ℚ)+s) H)) :
    phi (k-i) (2*k-a-i-j) (X*H) ≤
      (38766/100000+prefixAdjustment false a s i j/(k : ℚ))*phi (k-i) (2*k-a-i-j) H := by
  apply prefix_phi_cap_from_tests false hk ha hij hH hE
  intro K hK
  exact prefix_phi_regular_binomial hk ha hij hK hs0 hs6 (fun h => checked (by omega))

theorem prefix_phi_cap_strong_from_checks {k i j : ℕ}
    (hk : 100 ≤ k) (hij : i+j ≤ 9)
    (checked : k ≤ 170 → prefixRankCheck k 2 false = true)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k : ℚ)-4) H)) :
    phi (k-i) (2*k-2-i-j) (X*H) ≤
      (38766/100000+prefixAdjustment true 2 (-4) i j/(k : ℚ))*phi (k-i) (2*k-2-i-j) H := by
  have hE' : SmoothNN (differentialE (2*(k : ℚ)+(-4)) H) := by simpa [sub_eq_add_neg] using hE
  refine prefix_phi_cap_from_tests true (k:=k) (a:=2) (i:=i) (j:=j) (s:= -4) hk (by omega) hij hH hE' ?_
  intro K hK
  exact prefix_phi_strong_binomial hk hij hK (fun h => checked (by omega))

theorem prefix_phi_cap_extra_from_check {k a i j : ℕ}
    (hk : 62 ≤ k ∨ a=0 ∧ 60 ≤ k) (ha : a ≤ 2) (hij : i+j ≤ 9)
    (checked : prefixRankCheck k a true = true)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k : ℚ)) H)) :
    phi (k-i) (2*k-a-i-j) (X*H) ≤
      (38766/100000+prefixAdjustment false a 0 i j/(k : ℚ))*phi (k-i) (2*k-a-i-j) H := by
  let alt := (a==2) && decide (7≤j)
  have hb : 0 ≤ prefixBudget alt := by cases alt <;> norm_num [prefixBudget]
  have hE' : SmoothNN (differentialE (2*(k : ℚ)+0) H) := by simpa using hE
  apply prefix_phi_cap_from_tests_with_budget false (prefixBudget alt) hb hk ha hij hH hE'
  intro K hK
  exact prefix_phi_extra_binomial (by omega) ha hij hK checked

theorem quota_nextSuccess_eq_phi {k b : ℕ} (hk : 0 < k) (H : ℚ⟦X⟧) :
    quotaWeight H (k-1) b = phi k (k+b) (X*H) := by
  have H := phi_X_mul (k-1) (k-1+b) H
  rw [show k-1+1=k by omega,show k-1+b+1=k+b by omega] at H
  exact H.symm

/-- Translate a coefficient inequality into the actual continuation probability. -/
theorem quota_nextSuccess_cap {k b : ℕ} (hk : 0 < k) {H : ℚ⟦X⟧}
    (hW : 0 < quotaWeight H k b) {c : ℚ}
    (h : phi k (k+b) (X*H) ≤ c*phi k (k+b) H) :
    quotaWeight H (k-1) b / quotaWeight H k b ≤ c := by
  rw [quota_nextSuccess_eq_phi hk]
  exact (div_le_iff₀ hW).2 h

/-- Forest differential condition at any admissible lower parameter. -/
theorem forest_differential_lower {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (D : Finset V) {m : ℤ}
    (hm : IsAdmissible G D m) {q : ℚ} (hq : q ≤ (D.card : ℚ)-m) :
    SmoothNN (differentialE q (forestH G D m)) := by
  have H := forest_differential hG D hm
  have Hp := coeffNN_forestH hG hm
  let d : ℚ := (D.card : ℚ)-m
  have E : differentialE q (forestH G D m) =
      differentialE d (forestH G D m) + C (d-q)*forestH G D m := by
    simp only [differentialE,map_sub]
    ring
  rw [E]
  exact H.add (((coeffNN_C (sub_nonneg.mpr hq)).mul Hp).smooth)

#print axioms prefix_phi_cap_regular_from_checks
#print axioms prefix_phi_cap_strong_from_checks
#print axioms prefix_phi_cap_extra_from_check
#print axioms forest_differential_lower

end HTTrees.ForestAnalytic
