module

public import HTTrees.MiddleMomentBounds
public import HTTrees.PrefixCapAssemble

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

/-- The first-moment proof only needs positivity at the chosen balanced
slice and the differential parameter supplied by the forest order. -/
theorem initial_pair_first_middle_of_smooth {r : ℕ} (hr : 1≤r) {H : ℚ⟦X⟧}
    (hnn : CoeffNN H) (hDiff : SmoothNN (differentialE (2*(r:ℚ)) H)) :
    phi r (2*r) (X*H)≤(388/1000)*phi r (2*r) H := by
  let A : ℚ := 38766/100000
  let b : ℚ := 24636/100000
  let c : ℚ := 25/1000
  let Q : ℚ⟦X⟧ := C (r : ℚ)*momentA*C b+momentX*derivative (differentialPoly*C b)
  have hΨ : CoeffNN (C b) := coeffNN_C (by norm_num [b])
  have hSlope : (((r-1 : ℕ) : ℚ)) ≤ rho*((2*r-2 : ℕ) : ℚ) := by
    rw [show 2*r-2=2*(r-1) by omega,Nat.cast_mul]
    norm_num [rho]
    have Hn : (0 : ℚ) ≤ (↑(r-1) : ℚ) := by exact_mod_cast Nat.zero_le _
    linarith
  have E := phi_differential_dual (k:=r) (M:=2*r) (by omega) hSlope hDiff hΨ
  simp only [Nat.cast_mul,Nat.cast_ofNat] at E
  have E' : C (2*r : ℚ)*momentX-(C (r : ℚ)-C (2*r : ℚ)*X)*differentialPoly =
      C (r : ℚ)*momentA := by
    rw [map_mul]
    rw [show (C (2 : ℚ) : ℚ⟦X⟧) = 2 by rw [show (2 : ℚ) = 1+1 by norm_num,map_add,map_one]; norm_num]
    unfold momentA
    ring
  rw [E'] at E
  have hd : phi r (2*r) (Q*H)≤0 := E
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
  have rp : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have hc : (0:ℚ)≤c := by norm_num [c]
  have h0 := phi_nonneg r (2*r) hnn
  have L := mul_nonneg hc h0
  have U : (r:ℚ)*phi r (2*r) (X*H)≤(r:ℚ)*(A*phi r (2*r) H) := by linarith only [hmain,L]
  have V : phi r (2*r) (X*H)≤A*phi r (2*r) H := (mul_le_mul_iff_right₀ rp).mp U
  exact V.trans (mul_le_mul_of_nonneg_right (by norm_num [A] : A≤388/1000) h0)

theorem initial_pair_first_at_depth {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {m : ℤ} {k : ℕ}
    (hk : 1≤k) (hm : IsAdmissible G D m) (hOrder : (2*(k:ℚ))≤(D.card:ℚ)-m) :
    phi k (2*k) (X*forestH G D m)≤(388/1000)*phi k (2*k) (forestH G D m) :=
  initial_pair_first_middle_of_smooth hk (coeffNN_forestH hG hm) (forest_differential_lower hG D hm hOrder)

#print axioms initial_pair_first_at_depth

end HTTrees.Exterior
