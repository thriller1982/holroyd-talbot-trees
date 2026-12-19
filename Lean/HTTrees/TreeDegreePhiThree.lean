module

public import HTTrees.TreeDegreePhiPairs
public import HTTrees.TreeTerminalBinomialRatio

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

theorem degree_phi_three (K B : ℕ) (hB : 59≤B) :
    phi K (K+B) (X*(1-X)^2)≤(154/1000)*phi K (K+B) 1 := by
  by_cases hk : K=0
  · subst K
    rw [phi_one]
    norm_num [phi,coeff_zero_X_mul]
  let N := K+B
  have E := HTTrees.phi_pow_prefix (1:ℚ⟦X⟧) K B (i:=1) (j:=2) (by omega) (by omega)
  rw [pow_one,mul_one] at E
  rw [E,quotaWeight,phi_one,phi_one,show K-1+(B-2)=N-3 by dsimp [N]; omega]
  have E1 := matching_choose_falling K B 1 (by omega)
  simp only [matchingFalling,Finset.prod_range_one,Nat.sub_zero] at E1
  change (((N-1).choose (K-1):ℕ):ℚ)=((N.choose K):ℚ)*((K:ℚ)/(N:ℕ)) at E1
  have Step (j : ℕ) (hj : j≤2) :
      (((N-(j+1)).choose (K-1):ℕ):ℚ)*((N-j:ℕ):ℚ)=
        (((N-j).choose (K-1):ℕ):ℚ)*((B+1-j:ℕ):ℚ) := by
    have H := Nat.choose_mul_succ_eq (N-(j+1)) (K-1)
    rw [show N-(j+1)+1=N-j by dsimp [N]; omega,
      show N-j-(K-1)=B+1-j by dsimp [N]; omega] at H
    exact_mod_cast H
  have N0 : (0:ℚ)<N := by
    have Kp : 0<N := by dsimp [N]; omega
    exact_mod_cast Kp
  have N1 : (0:ℚ)<((N-1:ℕ):ℚ) := by exact_mod_cast (show 0<N-1 by dsimp [N]; omega)
  have N2 : (0:ℚ)<((N-2:ℕ):ℚ) := by exact_mod_cast (show 0<N-2 by dsimp [N]; omega)
  have S1 := (eq_div_iff N1.ne').mpr (Step 1 (by decide))
  have S2 := (eq_div_iff N2.ne').mpr (Step 2 (by decide))
  rw [show B+1-1=B by omega,E1] at S1
  rw [show B+1-2=B-1 by omega,S1] at S2
  rw [S2,Nat.cast_sub (show 1≤B by omega),Nat.cast_sub (show 2≤N by dsimp [N]; omega),
    Nat.cast_sub (show 1≤N by dsimp [N]; omega)]
  have HP : (N:ℚ)=(K:ℚ)+B := by dsimp [N]; push_cast; rfl
  have H := degree_three_factor_scalar (K:=(K:ℚ)) (B:=(B:ℚ)) (by positivity)
    (by exact_mod_cast hB)
  rw [← HP] at H
  have Np : 0<(N:ℚ)-1 := by linarith only [(show (1:ℚ)<N by exact_mod_cast (show 1<N by dsimp [N]; omega))]
  have Nq : 0<(N:ℚ)-2 := by linarith only [(show (2:ℚ)<N by exact_mod_cast (show 2<N by dsimp [N]; omega))]
  have E : (((N.choose K:ℚ)*((K:ℚ)/N)*(B:ℚ))/((N:ℚ)-1))*((B:ℚ)-1)/((N:ℚ)-2)=
      (N.choose K:ℚ)*((K:ℚ)*(B:ℚ)*((B:ℚ)-1)/((N:ℚ)*((N:ℚ)-1)*((N:ℚ)-2))) := by
    field_simp [N0.ne',Np.ne',Nq.ne']
    <;> ring
  norm_num only [Nat.cast_one,Nat.cast_ofNat]
  rw [E]
  have hh := mul_le_mul_of_nonneg_left H (show 0≤(N.choose K:ℚ) by positivity)
  rw [mul_comm (N.choose K:ℚ) (154/1000:ℚ)] at hh
  norm_num only [show (154/1000:ℚ)=77/500 by norm_num] at hh
  exact hh

#print axioms degree_phi_three

end HTTrees.Exterior
