module

public import HTTrees.MiddleMomentBounds
public import HTTrees.QuotaSuccessRatio

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

private theorem middle_main_bound {k : ℕ} (hk : 0 < k) {s t b A : ℚ}
    (h : 0 ≤ (k : ℚ)*(A*s-t)-b*s) :
    t ≤ (A-b/k)*s := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  by_contra! hnot
  have hbad := mul_lt_mul_of_pos_left hnot hk'
  have he : (k : ℚ)*((A-b/k)*s) = (k : ℚ)*(A*s)-b*s := by
    field_simp
  rw [he] at hbad
  nlinarith only [hbad,h]

theorem middle_dual_simplified_of_smooth {k : ℕ} (hk : 1 ≤ k)
    {H Ψ : ℚ⟦X⟧} (hE : SmoothNN (differentialE (2*(k : ℚ)) H)) (hΨ : CoeffNN Ψ) :
    phi k (2*k) ((C (k : ℚ)*momentA*Ψ+
      momentX*derivative (differentialPoly*Ψ))*H) ≤ 0 := by
  have Hslope : ((k-1 : ℕ) : ℚ) ≤ rho*((2*k-2 : ℕ) : ℚ) := by
    have Hk : (1 : ℚ) ≤ k := by exact_mod_cast hk
    rw [Nat.cast_sub hk,Nat.cast_one,Nat.cast_sub (show 2≤2*k by omega)]
    push_cast
    norm_num [rho]
    linarith
  have H₀ := phi_differential_dual (k:=k) (M:=2*k) (by omega) Hslope hE hΨ
  have Hcast : ((2*k : ℕ) : ℚ) = 2*(k : ℚ) := by push_cast; rfl
  rw [Hcast] at H₀
  have HH : C (2*k : ℚ)*momentX-(C (k : ℚ)-C (2*k : ℚ)*X)*differentialPoly =
      C (k : ℚ)*momentA := by
    rw [map_mul]
    rw [show (C (2 : ℚ) : ℚ⟦X⟧) = 2 by rw [show (2 : ℚ) = 1+1 by norm_num, map_add,map_one]; norm_num]
    unfold momentA
    ring
  rwa [HH] at H₀

/-- The first-moment estimate in the finite binomial transform
representation of the coefficients. -/
theorem first_middle_moment_of_smooth {r : ℕ} (hr : 1 ≤ r)
    {H : ℚ⟦X⟧} (hnn : CoeffNN H) (hE : SmoothNN (differentialE (2*(r : ℚ)) H)) :
    phi r (2*r) (X*H) ≤ (38766/100000-(25/1000)/(r : ℚ))*phi r (2*r) H := by
  let A : ℚ := 38766/100000
  let b : ℚ := 24636/100000
  let c : ℚ := 25/1000
  let Q : ℚ⟦X⟧ := C (r : ℚ)*momentA*C b+momentX*derivative (differentialPoly*C b)
  have hΨ : CoeffNN (C b) := coeffNN_C (by norm_num [b])
  have hd : phi r (2*r) (Q*H) ≤ 0 := middle_dual_simplified_of_smooth hr hE hΨ
  have ht := firstMoment_average_test hr hnn
  rw [momentCubic_affine,firstMoment_f_series,firstMoment_Y_series] at ht
  change 0 ≤ phi r (2*r)
    (H*(C (r : ℚ)*(C A-X+C b*momentA)+(C b*momentX*derivative differentialPoly-C c))) at ht
  have he : C (r : ℚ)*(C A-X+C b*momentA)+(C b*momentX*derivative differentialPoly-C c) =
      (C (r : ℚ)*(C A-X)-C c)+Q := by
    simp only [Q,Derivation.leibniz,smul_eq_mul,forest_derivative_C,mul_zero,zero_add]
    ring
  rw [he,mul_add,mul_comm H Q,phi_add] at ht
  have hmain : 0 ≤ phi r (2*r) ((C (r : ℚ)*(C A-X)-C c)*H) := by
    rw [mul_comm H (C (r : ℚ)*(C A-X)-C c)] at ht
    linarith
  rw [sub_mul,phi_sub,mul_assoc,phi_C_mul,sub_mul,phi_sub,phi_C_mul,phi_C_mul] at hmain
  exact middle_main_bound hr hmain

/-- The central pivotal class loses at most two fifths per prefix. -/
theorem quota_middle_pivotal_cap {k : ℕ} (hk : 1 ≤ k)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) (hE : SmoothNN (differentialE (2*(k : ℚ)) H))
    (hW : 0 < quotaWeight H k k) :
    quotaWeight H (k-1) k / quotaWeight H k k ≤ 2/5 := by
  have H' := first_middle_moment_of_smooth hk hH hE
  have hk' : (0 : ℚ) < k := by positivity
  have Hc : 38766/100000-(25/1000)/(k : ℚ) ≤ (2/5 : ℚ) := by
    have Hq : (0 : ℚ) ≤ (25/1000)/(k : ℚ) := by positivity
    linarith
  have hEq : quotaWeight H (k-1) k = phi k (2*k) (X*H) := by
    rw [quotaWeight]
    simpa [show k-1+1=k by omega,show k-1+k+1=2*k by omega] using (phi_X_mul (k-1) (k-1+k) H).symm
  have hD : quotaWeight H k k = phi k (2*k) H := by rw [quotaWeight]; congr 2; omega
  rw [hEq,div_le_iff₀ hW,hD]
  exact H'.trans (mul_le_mul_of_nonneg_right Hc (hD ▸ hW.le))

#print axioms quota_middle_pivotal_cap

end HTTrees.ForestAnalytic
