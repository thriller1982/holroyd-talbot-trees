module

public import HTTrees.MiddleMomentCertificates
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

def chooseMoment (n K j : ℕ) : ℚ := if j ≤ K then (Nat.choose (n-j) (K-j) : ℚ) else 0

theorem chooseMoment_zero (n K : ℕ) : chooseMoment n K 0 = n.choose K := by simp [chooseMoment]

theorem chooseMoment_succ_mul {n K j : ℕ} (hj : j < n) :
    chooseMoment n K (j+1)*((n-j : ℕ) : ℚ) = chooseMoment n K j*((K-j : ℕ) : ℚ) := by
  by_cases hk : j < K
  · have H := Nat.add_one_mul_choose_eq (n-(j+1)) (K-(j+1))
    rw [show n-(j+1)+1=n-j by omega,show K-(j+1)+1=K-j by omega] at H
    rw [chooseMoment,chooseMoment,ite_eq_left (by omega),ite_eq_left (by omega),mul_comm]
    exact_mod_cast H
  · rw [chooseMoment,ite_eq_right (by omega),zero_mul,show K-j=0 by omega,Nat.cast_zero,mul_zero]

noncomputable def momentCubic (W : ℕ → ℚ) : ℚ⟦X⟧ :=
  C (W 0)+C (W 1)*X+C (W 2)*X^2+C (W 3)*X^3

theorem phi_momentCubic {n K : ℕ} (hK : K ≤ n) (W : ℕ → ℚ) :
    phi K n (momentCubic W) =
      W 0*chooseMoment n K 0+W 1*chooseMoment n K 1+W 2*chooseMoment n K 2+W 3*chooseMoment n K 3 := by
  rw [momentCubic,phi_add,phi_add,phi_add,phi_C_mul,phi_C_mul,phi_C_mul]
  have h0 := phi_C_mul K n (W 0) 1
  rw [mul_one,phi_one] at h0
  have h1 := phi_monomial hK 1
  rw [pow_one] at h1
  rw [h0,h1,phi_monomial hK,phi_monomial hK]
  simp [chooseMoment]

theorem chooseMoment_clear {n K : ℕ} (hn : 3 ≤ n) (f Y : ℕ → ℚ) (u : ℚ) :
    let p : ℚ := (K : ℚ)/n
    let W := fun j => ((n : ℚ)*(1-p)+u)*f j+Y j
    ((n : ℚ)-1)*((n : ℚ)-2)*
      (W 0*chooseMoment n K 0+W 1*chooseMoment n K 1+
        W 2*chooseMoment n K 2+W 3*chooseMoment n K 3) =
       chooseMoment n K 0 * momentJ f Y u p n := by
  dsimp only
  let p : ℚ := (K : ℚ)/n
  let F (i : ℕ) := chooseMoment n K i
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hp : (n : ℚ)*p = K := by dsimp [p]; field_simp
  have H0 := chooseMoment_succ_mul (n:=n) (K:=K) (j:=0) (by omega)
  simp only [Nat.sub_zero] at H0
  have h1 : F 1 = F 0*p := by
    change F 1*(n : ℚ) = F 0*(K : ℚ) at H0
    rw [← hp] at H0
    apply (mul_left_injective₀ hn0)
    linear_combination H0
  have h2 : F 2*((n : ℚ)-1) = F 0*p*((n : ℚ)*p-1) := by
    have H := chooseMoment_succ_mul (n:=n) (K:=K) (j:=1) (by omega)
    rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one] at H
    change F 2*((n : ℚ)-1) = F 1*((K-1 : ℕ) : ℚ) at H
    by_cases h : K = 0
    · have h' : (K-1 : ℕ) = 0 := by omega
      have hp0 : p=0 := by simp [p,h]
      rw [h',Nat.cast_zero,mul_zero] at H
      simp only [hp0,mul_zero,zero_mul,H]
    · rw [Nat.cast_sub (show 1 ≤ K by omega),Nat.cast_one,← hp,h1] at H
      exact H
  have h3 : F 3*((n : ℚ)-1)*((n : ℚ)-2) = F 0*p*((n : ℚ)*p-1)*((n : ℚ)*p-2) := by
    have H := chooseMoment_succ_mul (n:=n) (K:=K) (j:=2) (by omega)
    rw [Nat.cast_sub (show 2 ≤ n by omega),Nat.cast_ofNat] at H
    change F 3*((n : ℚ)-2) = F 2*((K-2 : ℕ) : ℚ) at H
    by_cases h : 2 ≤ K
    · rw [Nat.cast_sub h,Nat.cast_ofNat,← hp] at H
      linear_combination ((n : ℚ)-1) * H + ((n : ℚ)*p-2) * h2
    · have h' : (K-2 : ℕ) = 0 := by omega
      rw [h',Nat.cast_zero,mul_zero] at H
      by_cases hK : K = 0
      · have hp0 : p=0 := by simp [p,hK]
        linear_combination ((n : ℚ)-1)*H - (F 0*((n : ℚ)*p-1)*((n : ℚ)*p-2))*hp0
      · have hK' : K=1 := by omega
        have hp1 : (n : ℚ)*p-1=0 := by simp [hp,hK']
        linear_combination ((n : ℚ)-1)*H - (F 0*p*((n : ℚ)*p-2))*hp1
  let W (j : ℕ) := ((n : ℚ)*(1-p)+u)*f j+Y j
  change ((n : ℚ)-1)*((n : ℚ)-2)*(W 0*F 0+W 1*F 1+W 2*F 2+W 3*F 3) =
    F 0*momentJ f Y u p n
  unfold momentJ
  change _ = F 0*((W 0+p*W 1)*((n : ℚ)-1)*((n : ℚ)-2) +
      W 2*p*((n : ℚ)*p-1)*((n : ℚ)-2)+W 3*p*((n : ℚ)*p-1)*((n : ℚ)*p-2))
  linear_combination ((n : ℚ)-1)*((n : ℚ)-2)*W 1*h1 + ((n : ℚ)-2)*W 2*h2 + W 3*h3

#print axioms phi_momentCubic
#print axioms chooseMoment_clear

end HTTrees.ForestAnalytic
