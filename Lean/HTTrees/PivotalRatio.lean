module

public import HTTrees.ForestMiddleMomentFinal
public import HTTrees.MomentBinom

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

def pivotalNumeratorCoeff : ℕ → ℚ
  | 0 => 1
  | 1 => -3
  | 2 => 4
  | 3 => -3
  | _ => 0

noncomputable def pivotalNumerator := momentCubic pivotalNumeratorCoeff
noncomputable def pivotalRatio : ℚ⟦X⟧ := pivotalNumerator*(1-momentX)⁻¹

theorem pivotalRatio_mul : pivotalRatio*(1-momentX)=pivotalNumerator := by
  rw [pivotalRatio,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [momentX]),mul_one]

theorem pivotalRatio_rec : pivotalRatio=pivotalNumerator+momentX*pivotalRatio := by
  have H := pivotalRatio_mul
  rw [mul_sub,mul_one,mul_comm pivotalRatio] at H
  exact eq_add_of_sub_eq H

private theorem pivotal_numerator_case_large {K B : ℕ} (hK : 2≤ K) (hB : K≤ B) :
    0≤phi K (K+B) pivotalNumerator := by
  let n := K+B
  let p : ℚ := (K : ℚ)/n
  let Y := pivotalNumeratorCoeff
  let w : ℚ := (B : ℚ)-K
  have Hn : (n : ℚ)=2*(K : ℚ)+w := by dsimp [n,w]; push_cast; ring
  have hp0 : (0 : ℚ)< n := by dsimp [n]; positivity
  have hp : (n : ℚ)*p=K := by dsimp [p]; field_simp
  have hw : 0≤w := sub_nonneg.mpr (by exact_mod_cast hB)
  have hk : (2 : ℚ)≤ K := by exact_mod_cast hK
  have HE : (n : ℚ)*momentJ (fun _ => 0) Y 0 p n =
      (K : ℚ)^2*(K-1)+(4*(K : ℚ)^2-7*K+2)*w+3*(K-1)*w^2+w^3 := by
    norm_num [momentJ,Y,pivotalNumeratorCoeff]
    rw [hp,Hn]
    have Hp : (2*(K : ℚ)+w)*p=K := Hn ▸ hp
    linear_combination (-3*((2*(K : ℚ)+w)-1)*((2*(K : ℚ)+w)-2)+
      4*((K : ℚ)-1)*((2*(K : ℚ)+w)-2)-3*((K : ℚ)-1)*((K : ℚ)-2))*Hp
  have Hcoef : 0≤4*(K : ℚ)^2-7*K+2 := by nlinarith
  have HJ : 0≤momentJ (fun _ => 0) Y 0 p n := by
    apply nonneg_of_mul_nonneg_right (a:=(n : ℚ)) _ hp0
    rw [HE]
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg Hcoef hw)) (mul_nonneg (by linarith) (by positivity))) (by positivity)
  have H := chooseMoment_clear (n:=n) (K:=K) (by dsimp [n]; omega) (fun _ => 0) Y 0
  dsimp only at H
  simp only [mul_zero,zero_add] at H
  rw [pivotalNumerator,phi_momentCubic (Nat.le_add_right K B)]
  have hn : (2 : ℚ)< n := by exact_mod_cast (show 2< n by dsimp [n]; omega)
  apply nonneg_of_mul_nonneg_right (a:=((n : ℚ)-1)*((n : ℚ)-2)) _ (mul_pos (by linarith) (by linarith))
  rw [H]
  exact mul_nonneg (by rw [chooseMoment_zero]; positivity) HJ

private theorem pivotal_numerator_zero (B : ℕ) : phi 0 B pivotalNumerator=1 := by
  rw [pivotalNumerator,phi_momentCubic (Nat.zero_le B)]
  simp [pivotalNumeratorCoeff,chooseMoment]

private theorem pivotal_numerator_one (B : ℕ) :
    phi 1 (1+B) pivotalNumerator=(B : ℚ)-2 := by
  rw [pivotalNumerator,phi_momentCubic (Nat.le_add_right 1 B)]
  norm_num [pivotalNumeratorCoeff,chooseMoment,Nat.choose_one_right]
  ring

private theorem pivotalRatio_zero (B : ℕ) : phi 0 B pivotalRatio=1 := by
  rw [pivotalRatio_rec,phi_add,pivotal_numerator_zero,momentX,mul_assoc]
  simp [phi,coeff_zero_X_mul]

theorem pivotalRatio_test {K B : ℕ} (hB : K≤B) :
    0≤phi K (K+B) pivotalRatio := by
  induction K generalizing B with
  | zero =>
    rw [Nat.zero_add,pivotalRatio_zero]
    norm_num
  | succ K ih =>
    obtain ⟨B,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show B≠0 by omega)
    rw [pivotalRatio_rec,phi_add]
    have HM := phi_momentX_pow_mul (k:=K) (M:=K+B) 1 (by omega) pivotalRatio
    rw [pow_one,show K+B+2=K+1+(B+1) by omega] at HM
    rw [HM]
    by_cases hK : 2≤K+1
    · exact add_nonneg (pivotal_numerator_case_large hK hB) (ih (by omega))
    · have h : K=0 := by omega
      subst K
      rw [pivotal_numerator_one,Nat.zero_add,pivotalRatio_zero,Nat.cast_succ]
      have hB : 0 ≤ (B : ℚ) := by positivity
      linarith

theorem pivotalRatio_average {H : ℚ⟦X⟧} (hH : CoeffNN H) (k : ℕ) :
    0≤phi k (2*k) (H*pivotalRatio) := by
  rw [phi_mixture (by omega : k ≤ 2*k)]
  apply Finset.sum_nonneg
  intro i hi
  have hI := Finset.mem_range.mp hi
  rw [show 2*k-i=(k-i)+k by omega]
  exact mul_nonneg (hH i) (pivotalRatio_test (Nat.sub_le ..))

#print axioms pivotalRatio_average

end HTTrees.ForestAnalytic
