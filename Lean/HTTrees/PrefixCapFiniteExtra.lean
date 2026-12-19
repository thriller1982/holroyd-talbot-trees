module

public import HTTrees.PrefixCapAssemble
public import HTTrees.PrefixFiniteExtraProof

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- The extra small-rank cases of (III), including the budget .265
for a₀=2 and j≥7. All tests are verified in the Lean kernel. -/
theorem prefix_phi_cap_extra {k a i j : ℕ}
    (hk : k ≤ 99) (ha : (a=0 ∧ 60 ≤ k) ∨ (a=2 ∧ 62 ≤ k)) (hij : i+j ≤ 9)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k : ℚ)) H)) :
    phi (k-i) (2*k-a-i-j) (X*H) ≤
      (38766/100000+prefixAdjustment false a 0 i j/(k : ℚ))*phi (k-i) (2*k-a-i-j) H := by
  refine prefix_phi_cap_extra_from_check (by omega) (by omega) hij ?_ hH hE
  rcases ha with ⟨rfl,hk0⟩ | ⟨rfl,hk0⟩
  · exact prefixRankCheck_extra_zero hk0 hk
  · exact prefixRankCheck_extra_two hk0 hk

#print axioms prefix_phi_cap_extra

end HTTrees.ForestAnalytic
