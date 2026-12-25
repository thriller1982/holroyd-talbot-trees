module

public import HTTrees.TreeInitialPairFirstBounds
public import HTTrees.ForestShiftedCoefficientCompare

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

private theorem third_phi_poly_nonneg {k M : ℕ} (hk : 0<k) (hM : k+1≤M)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) : 0≤phi k M (differentialPoly*H) := by
  have E : differentialPoly=1+C (8/3)*X+C (1/3)*momentX := by
    rw [differentialPoly,momentX]
    have Q : (C 3:ℚ⟦X⟧)=C (8/3)+C (1/3) := by rw [← map_add]; norm_num
    rw [Q]
    ring
  have P := HTTrees.phi_pow_prefix H k (M-k) (i:=1) (j:=1) (by omega) (by omega)
  rw [pow_one,pow_one,← momentX,show k+(M-k)=M by omega,quotaWeight] at P
  have L : 0≤phi k M (momentX*H) := by rw [P]; exact phi_nonneg _ _ hH
  rw [E,add_mul,add_mul,one_mul,mul_assoc,mul_assoc,phi_add,phi_add,phi_C_mul,phi_C_mul]
  exact add_nonneg (add_nonneg (phi_nonneg _ _ hH)
    (mul_nonneg (by norm_num) (phi_nonneg _ _ (coeffNN_X.mul hH)))) (mul_nonneg (by norm_num) L)

theorem third_moment_middle_bound {r : ℕ} (hr : 5≤r) {H : ℚ⟦X⟧}
    (hnn : CoeffNN H) (hDiff : SmoothNN (differentialE (2*(r:ℚ)) H)) :
    phi (r-2) (2*r-2) (X*H)≤(38766/100000)*phi (r-2) (2*r-2) H := by
  let k := r-2
  let M := 2*r-2
  let A : ℚ := 38766/100000
  let b : ℚ := 24636/100000
  let c : ℚ := 25/1000
  let Q : ℚ⟦X⟧ := C (r : ℚ)*momentA*C b+momentX*derivative (differentialPoly*C b)
  have hΨ : CoeffNN (C b) := coeffNN_C (by norm_num [b])
  have hSlope : (((k-1 : ℕ) : ℚ)) ≤ rho*((M-2 : ℕ) : ℚ) := by
    have H₀ : (M-2:ℕ)=2*k := by dsimp [k,M]; omega
    rw [H₀,Nat.cast_mul]
    norm_num [rho]
    have Hn : (((k-1:ℕ):ℚ))≤k := by exact_mod_cast Nat.sub_le k 1
    have k0 : (0:ℚ)≤k := by positivity
    linarith
  have E := phi_differential_dual (k:=k) (M:=M) (by dsimp [M,k]; omega) hSlope hDiff hΨ
  have ck : (k:ℚ)=(r:ℚ)-2 := by dsimp [k]; push_cast [Nat.cast_sub (show 2≤r by omega)]; rfl
  have cM : (M:ℚ)=2*(r:ℚ)-2 := by dsimp [M]; push_cast [Nat.cast_sub (show 2≤2*r by omega)]; rfl
  rw [ck,cM] at E
  have E' : C (2*r : ℚ)*momentX-(C ((r:ℚ)-2)-C (2*(r:ℚ)-2)*X)*differentialPoly =
      C (r : ℚ)*momentA+C 2*((1-X)*differentialPoly) := by
    unfold momentA
    simp only [map_mul C,map_sub C]
    rw [show (C (2 : ℚ) : ℚ⟦X⟧) = 2 by rw [show (2 : ℚ) = 1+1 by norm_num,map_add,map_one]; norm_num]
    ring
  rw [E'] at E
  have E'' : ((C (r : ℚ)*momentA+C 2*((1-X)*differentialPoly))*C b+
      momentX*derivative (differentialPoly*C b))*H=
      Q*H+C (2*b)*((1-X)*(differentialPoly*H)) := by
    dsimp only [Q]
    rw [map_mul C]
    ring
  rw [E'',phi_add,phi_C_mul] at E
  have Pos : 0≤phi k M ((1-X)*(differentialPoly*H)) := by
    rw [← show M-1+1=M by dsimp [M]; omega,phi_pascal (by dsimp [k,M]; omega)]
    exact third_phi_poly_nonneg (by dsimp [k]; omega) (by dsimp [k,M]; omega) hnn
  have hd : phi k M (Q*H)≤0 := by
    have W := mul_nonneg (show 0≤2*b by norm_num [b]) Pos
    linarith only [E,W]
  have ht : 0≤phi k M (H*momentCubic (fun i => (r:ℚ)*firstMoment_f i+firstMoment_Y i)) := by
    rw [phi_mixture (by dsimp [k,M]; omega)]
    apply Finset.sum_nonneg
    intro i hi
    have I := Finset.mem_range.mp hi
    rw [show M-i=k-i+r by dsimp [k,M] at *; omega]
    exact mul_nonneg (hnn i) (firstMoment_phi_test (by dsimp [k]; omega) (by omega))
  rw [momentCubic_affine,firstMoment_f_series,firstMoment_Y_series] at ht
  change 0 ≤ phi k M
    (H*(C (r : ℚ)*(C A-X+C b*momentA)+(C b*momentX*derivative differentialPoly-C c))) at ht
  have he : C (r : ℚ)*(C A-X+C b*momentA)+(C b*momentX*derivative differentialPoly-C c) =
      (C (r : ℚ)*(C A-X)-C c)+Q := by
    simp only [Q,Derivation.leibniz,smul_eq_mul,forest_derivative_C,mul_zero,zero_add]
    ring
  rw [he,mul_add,mul_comm H Q,phi_add] at ht
  have hmain : 0 ≤ phi k M ((C (r : ℚ)*(C A-X)-C c)*H) := by
    rw [mul_comm H (C (r : ℚ)*(C A-X)-C c)] at ht
    linarith only [ht,hd]
  rw [sub_mul,phi_sub,mul_assoc,phi_C_mul,sub_mul,phi_sub,phi_C_mul,phi_C_mul] at hmain
  have rp : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have hc : (0:ℚ)≤c := by norm_num [c]
  have h0 := phi_nonneg k M hnn
  have L := mul_nonneg hc h0
  have U : (r:ℚ)*phi k M (X*H)≤(r:ℚ)*(A*phi k M H) := by linarith only [hmain,L]
  exact (mul_le_mul_iff_right₀ rp).mp U

theorem forest_third_moment_upper {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V} {r : ℕ} (hr : 5≤r)
    (hm : IsAdmissible G D (2*r:ℤ)) (hn : 4*r≤D.card) :
    momentL G D r (X^3)≤(38766/100000)*momentL G D r (X^2) := by
  let H := forestH G D (2*r:ℤ)
  have H0 : CoeffNN H := coeffNN_forestH hG hm
  have H1 : SmoothNN (differentialE (2*(r:ℚ)) H) := by
    apply forest_differential_lower hG D hm
    have N : (4:ℚ)*(r:ℚ)≤D.card := by exact_mod_cast hn
    push_cast
    linarith
  have W := third_moment_middle_bound hr H0 H1
  have B (f : ℚ⟦X⟧) : momentL G D r (X^2*f)=phi (r-2) (2*r-2) (f*H) := by
    rw [momentL_eq_phi,mul_assoc]
    have Q := phi_X_pow_mul (r-2) (2*r-2) 2 (f*H)
    rwa [show r-2+2=r by omega,show 2*r-2+2=2*r by omega] at Q
  have B0 := B (1:ℚ⟦X⟧)
  have B1 := B (X:ℚ⟦X⟧)
  rw [mul_one,one_mul] at B0
  rw [mul_comm (X^2) X,← pow_succ' X 2] at B1
  rwa [← B1,← B0] at W

#print axioms forest_third_moment_upper

end HTTrees.Exterior
