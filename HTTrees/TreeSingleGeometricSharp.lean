module

public import HTTrees.SingleVertexGeometric
public import HTTrees.TemplateFirstRowAffine

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

private theorem choose_pair_weight (i j : ℕ) :
    (((i+j).choose i : ℕ) : ℚ)*((i : ℚ)+j+2)*((i : ℚ)+j+1) =
      (((i+j+2).choose (i+1) : ℕ) : ℚ)*((i : ℚ)+1)*((j : ℚ)+1) := by
  have E₀ : ((i : ℚ)+j+1)*((i+j).choose i : ℚ) = ((i+j+1).choose (i+1) : ℚ)*(i+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (i+j) i
  have E₁ : ((i+j+1).choose (i+1) : ℚ)*((i : ℚ)+j+2) =
      ((i+j+2).choose (i+1) : ℚ)*(j+1) := by
    have H := Nat.choose_mul_succ_eq (i+j+1) (i+1)
    rw [show i+j+1+1-(i+1)=j+1 by omega] at H
    exact_mod_cast H
  linear_combination ((i : ℚ)+j+2)*E₀ + ((i : ℚ)+1)*E₁

private theorem phi_singleGeom_zero (B d : ℕ) :
    phi 0 B (singleGeom d) ≤ 1 := by
  cases d with
  | zero => simp [singleGeom,phi]
  | succ d =>
    rw [singleGeom_succ,phi_add,phi_one]
    have E : phi 0 B (momentX*singleGeom d)=0 := by
      simp [momentX,mul_assoc,phi,coeff_zero_X_mul]
    rw [E]
    simp

theorem degree_choose_pair_sharp (K B : ℕ) (h : K≤B) (hK : 1≤K) :
    (((K-1+B-1).choose (K-1):ℕ):ℚ)≤(B:ℚ)/(2*(2*(B:ℚ)-1))*((K+B).choose K:ℚ) := by
  let i := K-1
  let j := B-1
  have Bp : (1:ℚ)≤B := by exact_mod_cast (show 1≤B by omega)
  have Kp : (1:ℚ)≤K := by exact_mod_cast hK
  have KB : (K:ℚ)≤B := by exact_mod_cast h
  have A : ((K-1+B-1).choose (K-1):ℚ)*((K:ℚ)+B)*((K:ℚ)+B-1)=
      ((K+B).choose K:ℚ)*(K:ℚ)*(B:ℚ) := by
    have H := choose_pair_weight i j
    have C : i+j=K-1+B-1 := by dsimp [i,j]; omega
    have D : i+j+2=K+B := by dsimp [i,j]; omega
    have E : i+1=K := by dsimp [i]; omega
    rw [D,E,C] at H
    dsimp [i,j] at H
    push_cast [Nat.cast_sub hK,Nat.cast_sub (show 1≤B by omega)] at H
    linarith only [H]
  have F : (K:ℚ)*(B:ℚ)*(2*(2*(B:ℚ)-1))≤(B:ℚ)*((K:ℚ)+B)*((K:ℚ)+B-1) := by
    have L : 0≤((B:ℚ)-K)*((B:ℚ)-1-K) := by
      by_cases E : K=B
      · subst K; ring_nf; norm_num
      · have K' : (K:ℚ)+1≤B := by exact_mod_cast (show K+1≤B by omega)
        exact mul_nonneg (by linarith) (by linarith)
    have R : 0≤(B:ℚ)*(((B:ℚ)-K)*((B:ℚ)-1-K)) := mul_nonneg (by positivity) L
    nlinarith only [R]
  have DD : 0<((K:ℚ)+B)*((K:ℚ)+B-1) := mul_pos (by linarith) (by linarith)
  have E : ((K-1+B-1).choose (K-1):ℚ)=(((K+B).choose K:ℚ)*(K:ℚ)*(B:ℚ))/(((K:ℚ)+B)*((K:ℚ)+B-1)) := by
    apply (eq_div_iff DD.ne').mpr
    nlinarith only [A]
  rw [E, mul_comm ((B:ℚ)/(2*(2*(B:ℚ)-1))),mul_assoc]
  have D : (K:ℚ)*(B:ℚ)/(((K:ℚ)+B)*((K:ℚ)+B-1))≤(B:ℚ)/(2*(2*(B:ℚ)-1)) :=
    (div_le_div_iff₀ DD (by linarith)).mpr (by nlinarith only [F])
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left D (by positivity)

/-- The sharper S2 geometric bound; induction keeps the actual
failure quota instead of applying the constant .3 pair loss. -/
theorem phi_singleGeom_sharp (d : ℕ) {K B : ℕ} (h : K<B) :
    phi K (K+B) (singleGeom d) ≤ (4/3+(35/100)/(B:ℚ))*phi K (K+B) 1 := by
  induction d generalizing K B with
  | zero => simp [singleGeom,phi]; positivity
  | succ d ih =>
    have BP : (0:ℚ)<B := by exact_mod_cast (show 0<B by omega)
    by_cases small : B≤3
    · have R : (35/100:ℚ)/3≤(35/100)/(B:ℚ) :=
        div_le_div_of_nonneg_left (by norm_num) BP (by exact_mod_cast small)
      exact (phi_singleGeom_bound _ h).trans (mul_le_mul_of_nonneg_right
        (by linarith only [R]) (by rw [phi_one]; positivity))
    by_cases hK : K=0
    · subst K
      rw [zero_add,phi_one]
      norm_num
      have E := phi_singleGeom_zero B (d+1)
      exact E.trans (by linarith only [show (0:ℚ)≤(35/100)/B by positivity])
    have KK : 1≤K := by omega
    have NB : 1≤B := by omega
    have L : phi K (K+B) (momentX*singleGeom d)=phi (K-1) (K-1+B-1) (singleGeom d) := by
      have E := phi_momentX_pow_mul (k:=K-1) (M:=K-1+B-1) 1 (by omega) (singleGeom d)
      rw [pow_one,show K-1+1=K by omega,show K-1+B-1+2*1=K+B by omega] at E
      exact E
    rw [singleGeom_succ,phi_add,phi_one,L]
    have I := ih (K:=K-1) (B:=B-1) (by omega)
    rw [phi_one,show K-1+(B-1)=K-1+B-1 by omega] at I
    have J := degree_choose_pair_sharp K B h.le KK
    have BB : (4:ℚ)≤B := by exact_mod_cast (show 4≤B by omega)
    have bcast : ((B-1:ℕ):ℚ)=(B:ℚ)-1 := Nat.cast_sub NB
    rw [bcast] at I
    have A0 : 0≤(4/3:ℚ)+(35/100)/((B:ℚ)-1) := add_nonneg (by norm_num) (div_nonneg (by norm_num) (by linarith))
    have E := I.trans (mul_le_mul_of_nonneg_left J A0)
    have num : 1+(4/3+(35/100)/((B:ℚ)-1))*((B:ℚ)/(2*(2*(B:ℚ)-1)))≤4/3+(35/100)/(B:ℚ) := by
      have hb1 : 0<(B:ℚ)-1 := by linarith
      have hb2 : 0<2*(B:ℚ)-1 := by linarith
      have R : (4/3+(35/100)/(B:ℚ))-(1+(4/3+(35/100)/((B:ℚ)-1))*
          ((B:ℚ)/(2*(2*(B:ℚ)-1)))) =
          (23*(B:ℚ)^2-86*B+42)/(120*B*((B:ℚ)-1)*(2*(B:ℚ)-1)) := by
        field_simp [BP.ne',hb1.ne',hb2.ne', show (B:ℚ)*2-1≠0 by linarith]
        <;> ring
      apply sub_nonneg.mp
      rw [R]
      exact div_nonneg (by nlinarith only [BB,sq_nonneg ((B:ℚ)-4)]) (by positivity)
    have V := mul_le_mul_of_nonneg_right num (show (0:ℚ)≤(K+B).choose K by positivity)
    nlinarith only [V,E]

#print axioms phi_singleGeom_sharp

end HTTrees.ForestAnalytic
