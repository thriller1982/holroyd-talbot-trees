module

public import HTTrees.SpectralDualTranspose
public import HTTrees.SpectralDualWeights

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

theorem spectral_positive_dual {r : ℕ} (H : ℚ⟦X⟧) (c : ℚ)
    (hH : SmoothNN (differentialE c H)) {F : ℚ→ℚ} (hm : Monotone F)
    (hF : ∀ j ≤ r, 0 ≤ F (spectralMomentU r j)) :
    let w := spectralDualW r F
    0 ≤ ∑ j∈Finset.range (r+1), ((j:ℚ)*w (j-1)+(3*(j:ℚ)-c)*w j-
        (j:ℚ)/3*w (j+1))*coeff j H := by
  intro w
  rw [←weighted_E_transpose r w H c
    (spectralDualW_zero r F le_rfl) (spectralDualW_zero r F (by omega))]
  apply weighted_smooth_nonneg r w _ hH
  · intro j hj
    exact spectralDualW_nonneg (hF j hj.le)
  · intro j hj
    exact spectralDualW_smooth_ratio (by omega) hm (hF _ hj.le)

theorem spectral_negative_dual {r : ℕ} (hr : 62 ≤ r) (H : ℚ⟦X⟧) (c d w₀ : ℚ)
    (hw : 0 ≤ w₀) {R₁ R₂ : ℚ⟦X⟧} (h₁ : CoeffNN R₁) (h₂ : CoeffNN R₂)
    (hH : (C c+C d*X)*H-(1-X^2)*derivative H=R₁+(1-X)*R₂) :
    let w := spectralDualW r (spectralNegativeTest w₀)
    0 ≤ ∑ j∈Finset.range (r+1),
        (c*w j-(j:ℚ)*w (j-1)+(d+(j:ℚ))*w (j+1))*coeff j H := by
  intro w
  rw [←weighted_reverse_transpose r w H c d
    (spectralDualW_zero r _ le_rfl) (spectralDualW_zero r _ (by omega))]
  apply weighted_reverse_nonneg r w hH h₁ h₂
  · intro j hj
    exact spectralDualW_nonneg (by unfold spectralNegativeTest; positivity)
  · intro j hj
    exact spectralDualW_reverse_ratio hr (by omega) _ hw

#print axioms spectral_positive_dual
#print axioms spectral_negative_dual
end HTTrees.ForestAnalytic
