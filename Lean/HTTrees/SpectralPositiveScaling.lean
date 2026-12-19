module

public import HTTrees.SpectralScalarDomain

@[expose] public section

namespace HTTrees.SpectralCert

theorem spectral_scale_G11 {P B C V T R J : ℚ} (hP : 0<P)
    (hR : 0≤R) (hSq : R^2≤(17/4)*B*C)
    (h : J<B*V/(B-V)*((B+(17/4)*C+2*R)/T-1-(17/4)))
    (hBV : V<B) (hT : 0<T) :
    0≤P*R ∧ (P*R)^2≤(17/4)*(P*B)*(P*C) ∧
    P*J < (P*B)*(P*V)/(P*B-P*V)*(((P*B)+(17/4)*(P*C)+2*(P*R))/(P*T)-1-(17/4)) := by
  refine ⟨mul_nonneg hP.le hR,?_,?_⟩
  · have H := mul_le_mul_of_nonneg_left hSq (sq_nonneg P)
    nlinarith only [H]
  · have e := mul_lt_mul_of_pos_left h hP
    have H₁ : P*B-P*V=P*(B-V) := by ring
    have H₂ : (P*B)+(17/4)*(P*C)+2*(P*R)=P*(B+(17/4)*C+2*R) := by ring
    rw [H₁,H₂,mul_div_mul_left _ _ hP.ne']
    have E : P*B*(P*V)/(P*(B-V)) = P*(B*V/(B-V)) := by
      field_simp [hP.ne', (sub_pos.mpr hBV).ne']
    rw [E,mul_assoc]
    exact e

#print axioms spectral_scale_G11
end HTTrees.SpectralCert
