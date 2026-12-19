module

public import HTTrees.TreeSingleGeometricSharp
public import HTTrees.AtomicAlternatingEndpoint

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem single_R0_finite_split (d : ℕ) :
    momentR₀=X*singleGeom d+momentX^d*momentR₀ := by
  induction d with
  | zero => simp [singleGeom]
  | succ d ih =>
    rw [singleGeom_succ,pow_succ]
    have K := momentR₀_rec
    linear_combination K+momentX*ih

theorem degree_phi_R0_sharp (K B : ℕ) (h : K≤B) (hb : 0<B) :
    phi K (K+B) momentR₀≤(4/3+(35/100)/(B:ℚ))*phi K (K+B) X := by
  by_cases hk : K=0
  · subst K
    norm_num [phi,momentR₀_coeff_zero,coeff_zero_X]
  have Kn : K-1+1=K := by omega
  have E : phi K (K+B) (momentX^K*momentR₀)=0 := by
    have H := phi_momentX_pow_mul (k:=0) (M:=B-K) K (by omega) momentR₀
    rw [zero_add,show B-K+2*K=K+B by omega] at H
    rw [H]
    norm_num [phi,momentR₀_coeff_zero]
  have F : phi K (K+B) (X*singleGeom K)=phi (K-1) (K-1+B) (singleGeom K) := by
    have H := phi_X_mul (K-1) (K-1+B) (singleGeom K)
    rwa [Kn,show K-1+B+1=K+B by omega] at H
  have U : phi K (K+B) X=phi (K-1) (K-1+B) 1 := by
    have H := phi_X_mul (K-1) (K-1+B) (1:ℚ⟦X⟧)
    rwa [Kn,show K-1+B+1=K+B by omega,mul_one] at H
  conv_lhs => rw [single_R0_finite_split K,phi_add,E,add_zero,F]
  rw [U]
  exact phi_singleGeom_sharp K (by omega)

theorem degree_phi_R0_mixture {K B : ℕ} (h : K≤B) (hb : 0<B)
    {H : ℚ⟦X⟧} (hH : CoeffNN H) :
    phi K (K+B) (H*momentR₀)≤(4/3+(35/100)/(B:ℚ))*phi K (K+B) (H*X) := by
  rw [phi_mixture (by omega : K≤K+B),phi_mixture (by omega : K≤K+B),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have I : i≤K := by have H := Finset.mem_range.mp hi; omega
  rw [show K+B-i=K-i+B by omega]
  have R := mul_le_mul_of_nonneg_left (degree_phi_R0_sharp (K-i) B (by omega) hb) (hH i)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using R

#print axioms degree_phi_R0_mixture

end HTTrees.ForestAnalytic
