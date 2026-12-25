module

public import HTTrees.TreeSingleGeometricSharp
public import HTTrees.ShiftedQuotaWeights

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- The factor cost for x=t(1-t), including the balanced quota. -/
theorem degree_phi_pair (K B : ℕ) (h : K≤B) (hb : 1≤B) :
    phi K (K+B) momentX≤(B:ℚ)/(2*(2*(B:ℚ)-1))*phi K (K+B) 1 := by
  by_cases hk : K=0
  · subst K
    rw [phi_one]
    norm_num [phi,momentX,mul_assoc,coeff_zero_X_mul]
    have bq : (1:ℚ)≤B := by exact_mod_cast hb
    exact div_nonneg (by positivity) (by linarith)
  have f := HTTrees.phi_pow_prefix (1:ℚ⟦X⟧) K B (i:=1) (j:=1) (by omega) hb
  rw [pow_one,pow_one,mul_one] at f
  change phi K (K+B) momentX=phi (K-1) (K-1+(B-1)) 1 at f
  rw [f,phi_one,phi_one,show K-1+(B-1)=K-1+B-1 by omega]
  exact degree_choose_pair_sharp K B h (by omega)

theorem degree_pair_factor_le {B r : ℕ} (hB : r-2≤B) (hr : 62≤r) :
    (B:ℚ)/(2*(2*(B:ℚ)-1))≤1/4+(1/(r:ℚ))/(4*(2-5*(1/(r:ℚ)))) := by
  have P : (0:ℚ)<r := by positivity
  have BB : (r:ℚ)-2≤B := by
    have H : ((r-2:ℕ):ℚ)≤B := by exact_mod_cast hB
    rwa [Nat.cast_sub (by omega)] at H
  have R : (62:ℚ)≤r := by exact_mod_cast hr
  have L : 0<2*(B:ℚ)-1 := by linarith only [BB,R]
  have M : 0<2*(r:ℚ)-5 := by linarith
  have E : 1/4+(1/(r:ℚ))/(4*(2-5*(1/(r:ℚ)))) =
      ((r:ℚ)-2)/(2*(2*(r:ℚ)-5)) := by
    have Z : 4*(2-5*(1/(r:ℚ)))=(4*(2*(r:ℚ)-5))/(r:ℚ) := by
      field_simp [P.ne']
      <;> ring
    rw [Z,div_div_div_cancel_right₀ P.ne']
    field_simp [M.ne']
    <;> ring
  rw [E]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [BB]

/-- Useful three-factor ratio for the two dyadic remainder polynomials. -/
theorem degree_three_factor_scalar {K B : ℚ} (hK : 0≤K) (hB : 59≤B) :
    K*B*(B-1)/((K+B)*(K+B-1)*(K+B-2))≤154/1000 := by
  let N := K+B
  let p := K/N
  have N0 : 0<N := by dsimp [N]; linarith
  have p0 : 0≤p := div_nonneg hK N0.le
  have p1 : p≤1 := (div_le_iff₀ N0).mpr (by dsimp [N]; linarith)
  have R : p*(1-p)^2≤4/27 := by
    have H := mul_nonneg (show 0≤4/3-p by linarith only [p1]) (sq_nonneg (p-1/3))
    nlinarith only [H]
  have Eq : p*(1-p)^2=K*B^2/N^3 := by
    dsimp [p]
    field_simp [N0.ne']
    dsimp [N]
    <;> ring
  rw [Eq] at R
  have N1 : 0<N-1 := by dsimp [N]; linarith
  have N2 : 0<N-2 := by dsimp [N]; linarith
  have I : (B-1)*N≤B*(N-1) := by dsimp [N]; linarith only [hK]
  have J : (B-2)*N≤B*(N-2) := by dsimp [N]; linarith only [hK]
  have M := mul_le_mul I J (mul_nonneg (by linarith) N0.le) (mul_nonneg (by linarith) N1.le)
  have A : K*B*(B-1)/(N*(N-1)*(N-2))≤(K*B^2/N^3)*(B/(B-2)) := by
    have Bp : 0<B-2 := by linarith
    have PP : 0<N*(N-1)*(N-2) := by positivity
    rw [← mul_div_mul_comm]
    apply (div_le_div_iff₀ PP (by positivity)).mpr
    have F := mul_le_mul_of_nonneg_left M (show 0≤K*B*N by positivity)
    nlinarith only [F]
  have E := mul_le_mul_of_nonneg_right R (show 0≤B/(B-2) by exact div_nonneg (by linarith) (by linarith))
  have F : (4/27)*(B/(B-2))≤(154/1000:ℚ) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<B-2)).mpr
    linarith only [hB]
  exact A.trans (E.trans F)

#print axioms degree_phi_pair
#print axioms degree_three_factor_scalar

end HTTrees.ForestAnalytic
