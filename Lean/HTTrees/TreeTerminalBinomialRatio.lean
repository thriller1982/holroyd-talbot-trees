module

public import HTTrees.TreeSupportTerminalGrid

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

def matchingFalling (K B j : ℕ) : ℚ := ∏ i∈Finset.range j, ((K-i:ℕ):ℚ)/((K+B-i:ℕ):ℚ)

theorem matching_choose_falling (K B j : ℕ) (hj : j≤K) :
    (((K+B-j).choose (K-j):ℕ):ℚ)=((K+B).choose K:ℚ)*matchingFalling K B j := by
  induction j with
  | zero => simp [matchingFalling]
  | succ j ih =>
    have h := ih (by omega)
    have N : K+B-j-1+1=K+B-j := by omega
    have M : K-j-1+1=K-j := by omega
    have E := Nat.add_one_mul_choose_eq (K+B-j-1) (K-j-1)
    rw [N,M] at E
    have EQ : ((K+B-j:ℕ):ℚ)*((K+B-j-1).choose (K-j-1):ℚ)=
        ((K+B-j).choose (K-j):ℚ)*((K-j:ℕ):ℚ) := by exact_mod_cast E
    have p : 0<((K+B-j:ℕ):ℚ) := by exact_mod_cast (show 0<K+B-j by omega)
    simp only [matchingFalling] at h
    rw [matchingFalling,Finset.prod_range_succ,← mul_assoc,← h,Nat.sub_succ,Nat.sub_succ,← mul_div_assoc]
    apply (eq_div_iff p.ne').mpr
    simpa only [Nat.pred_eq_sub_one,mul_comm] using EQ

theorem matching_falling_nonneg (K B j : ℕ) : 0≤matchingFalling K B j := by
  unfold matchingFalling
  exact Finset.prod_nonneg fun i _ => by positivity

theorem matching_falling_two_upper (K B : ℕ) (hb : 0<B) :
    matchingFalling K B 2≤((K:ℚ)/(K+B : ℕ))^2 := by
  by_cases z : K=0
  · subst K
    norm_num [matchingFalling,Finset.prod_range_succ]
  have hK : 1≤K := by omega
  have hN : 1≤K+B := by omega
  have lb : 0≤(K:ℚ)/(K+B:ℕ) := by positivity
  have D : ((K-1:ℕ):ℚ)/((K+B-1:ℕ):ℚ)≤(K:ℚ)/(K+B:ℕ) := by
    push_cast [Nat.cast_sub hK,Nat.cast_sub hN]
    have Kp : (1:ℚ)≤K := by exact_mod_cast hK
    have Bp : (0:ℚ)<B := by exact_mod_cast hb
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [Kp,Bp]
  unfold matchingFalling
  rw [Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_range_zero,one_mul,Nat.sub_zero,Nat.sub_zero,pow_two]
  exact mul_le_mul_of_nonneg_left D lb

theorem matching_phi_complement_monomial (K B j : ℕ) (hb : 0<B) :
    phi K (K+B) (X^j*(1-X)) =
      ((K+B).choose K:ℚ)*(((B:ℚ)/((K+B-j:ℕ):ℚ))*matchingFalling K B j) := by
  by_cases H : j≤K
  · have E := Nat.choose_mul_succ_eq (K+B-j-1) (K-j)
    have T : K+B-j-1+1=K+B-j := by omega
    rw [T,show K+B-j-(K-j)=B by omega] at E
    have EQ : ((K+B-j-1).choose (K-j):ℚ)*((K+B-j:ℕ):ℚ)=
        ((K+B-j).choose (K-j):ℚ)*(B:ℚ) := by exact_mod_cast E
    have p : 0<((K+B-j:ℕ):ℚ) := by exact_mod_cast (show 0<K+B-j by omega)
    have C : ((K+B-j-1).choose (K-j):ℚ)=((K+B-j).choose (K-j):ℚ)*((B:ℚ)/((K+B-j:ℕ):ℚ)) := by
      rw [← mul_div_assoc]
      apply (eq_div_iff p.ne').mpr
      exact EQ
    have V := phi_X_pow_mul (K-j) (K+B-j) j (1-X)
    rw [Nat.sub_add_cancel H,Nat.sub_add_cancel (by omega : j≤K+B)] at V
    rw [V,← show K+B-j-1+1=K+B-j by omega]
    have J := phi_pascal (k:=K-j) (M:=K+B-j-1) (by omega) (1:ℚ⟦X⟧)
    rw [mul_one,phi_one] at J
    rw [J,C,matching_choose_falling K B j H]
    rw [T]
    ring
  · have memK : K∈Finset.range j := Finset.mem_range.mpr (by omega)
    have F : matchingFalling K B j=0 := by
      unfold matchingFalling
      exact Finset.prod_eq_zero memK (by simp)
    rw [F,mul_zero,mul_zero,mul_sub,mul_one,← pow_succ,phi_sub,
      phi_monomial (by omega : K≤K+B),phi_monomial (by omega : K≤K+B),
      ite_eq_right H,ite_eq_right (by omega : ¬ j+1≤K),sub_self]

theorem matching_phi_square_upper (K B : ℕ) (hb : 0<B) :
    phi K (K+B) (X^2)≤((K+B).choose K:ℚ)*((K:ℚ)/(K+B:ℕ))^2 := by
  rw [phi_monomial (by omega : K≤K+B)]
  split
  · rename_i h
    rw [matching_choose_falling K B 2 h]
    exact mul_le_mul_of_nonneg_left (matching_falling_two_upper K B hb) (by positivity)
  · positivity

#print axioms matching_phi_complement_monomial
#print axioms matching_phi_square_upper

end HTTrees.Exterior
