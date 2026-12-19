module

public import HTTrees.ForestMiddleMomentFinal
public import HTTrees.QuotaSuccessRatio

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

noncomputable def vertexTemplateF (d : ℕ) : ℚ⟦X⟧ :=
  (C 2*X-X^2)*(∑ i ∈ Finset.range d,momentX^i)

noncomputable def vertexTemplateH (d : ℕ) : ℚ⟦X⟧ := vertexTemplateF d+momentX^d

theorem vertexTemplateF_succ (d : ℕ) :
    vertexTemplateF (d+1)=vertexTemplateF d+(C 2*X-X^2)*momentX^d := by
  rw [vertexTemplateF,Finset.sum_range_succ,mul_add]
  rfl

theorem vertexTemplateH_sub_succ (d : ℕ) :
    vertexTemplateH d-vertexTemplateH (d+1)=momentX^d*((1-X)*(1-C 2*X)) := by
  have HC : (C (2 : ℚ) : ℚ⟦X⟧)=2 := by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one]; norm_num
  rw [vertexTemplateH,vertexTemplateH,vertexTemplateF_succ,pow_succ,momentX,HC]
  ring

private theorem phi_one_sub_double_X {K B : ℕ} (h : K≤ B) :
    0≤phi K (K+B) (1-C 2*X) := by
  rw [phi_sub,phi_C_mul]
  by_cases hk : K=0
  · subst K; simp [phi,coeff_zero_X_mul]
  · have H := quota_nextSuccess_uniform_bound (H:=1) coeffNN_one (b:=B) (by omega : 0<K)
    rw [quotaWeight,quotaWeight] at H
    have Hs := phi_X_mul (K-1) (K-1+B) 1
    rw [mul_one,show K-1+1=K by omega] at Hs
    rw [← Hs] at H
    have HE : (((K-1+B+1 : ℕ) : ℚ))=(K : ℚ)+B := by
      exact_mod_cast (show K-1+B+1=K+B by omega)
    rw [show K-1+B+1=K+B by omega] at H
    have HK : (0 : ℚ)<K := by positivity
    have HB : (K : ℚ)≤ B := by exact_mod_cast h
    have Hpos := phi_nonneg K (K+B) coeffNN_X
    have HM := mul_le_mul_of_nonneg_right (show (K : ℚ)*2≤(K : ℚ)+B by linarith) Hpos
    rw [Nat.cast_add] at H
    rw [mul_assoc] at HM
    have Hd : (K : ℚ)*(2*phi K (K+B) X)≤(K : ℚ)*phi K (K+B) 1 := by linarith
    exact sub_nonneg.mpr ((mul_le_mul_iff_right₀ HK).mp Hd)

/-- The upper continuation h_d is decreasing in binomial transform
as long as one more failure than success is available. -/
theorem vertexTemplateH_phi_antitone_step {K B d : ℕ} (hKB : K<B) :
    phi K (K+B) (vertexTemplateH (d+1))≤phi K (K+B) (vertexTemplateH d) := by
  apply sub_nonneg.mp
  rw [← phi_sub,vertexTemplateH_sub_succ]
  by_cases hd : d≤ K
  · have HE := phi_momentX_pow_mul (k:=K-d) (M:=K-d+(B-d)) d (Nat.le_add_right _ _)
      ((1-X)*(1-C 2*X))
    rw [show K-d+d=K by omega,show K-d+(B-d)+2*d=K+B by omega] at HE
    rw [HE,show K-d+(B-d)=K-d+(B-d-1)+1 by omega,
      phi_pascal (by omega : K-d≤ K-d+(B-d-1))]
    exact phi_one_sub_double_X (by omega : K-d≤ B-d-1)
  · rw [momentX,mul_pow,mul_assoc,phi_X_pow_zero_of_lt (by omega : K<d)]

theorem phi_vertexTemplate_nonnegative_term {K B i : ℕ} (hKB : K≤ B) :
    0≤phi K (K+B) ((C 2*X-X^2)*momentX^i) := by
  by_cases hi : i≤ K
  · have HE := phi_momentX_pow_mul (k:=K-i) (M:=K-i+(B-i)) i (Nat.le_add_right _ _) (C 2*X-X^2)
    rw [show K-i+i=K by omega,show K-i+(B-i)+2*i=K+B by omega] at HE
    rw [mul_comm,HE,show C 2*X-X^2=X+momentX by
      have HC : (C (2 : ℚ) : ℚ⟦X⟧)=2 := by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one]; norm_num
      rw [HC,momentX]; ring,phi_add]
    have Hp := phi_nonneg (K-i) (K-i+(B-i)) coeffNN_X
    have Hx : 0≤phi (K-i) (K-i+(B-i)) momentX := by
      by_cases h : K-i=0
      · rw [h,momentX]; simp [phi,coeff_zero_X_mul]
      · have HM := phi_momentX_pow_mul (k:=K-i-1) (M:=K-i+(B-i)-2) 1
          (by omega) (1 : ℚ⟦X⟧)
        simp only [pow_one,mul_one] at HM
        rw [show K-i-1+1=K-i by omega,show K-i+(B-i)-2+2=K-i+(B-i) by omega] at HM
        rw [HM,phi_one]
        positivity
    exact add_nonneg Hp Hx
  · have Hlt : K < i := by omega
    rw [mul_comm (C 2*X-X^2) (momentX^i),momentX,mul_pow,mul_assoc,phi_X_pow_zero_of_lt Hlt]

/-- Nonnegative summands in f_d, including the balanced diagonal. -/
theorem vertexTemplateF_phi_mono {K B : ℕ} (hKB : K≤ B) :
    Monotone (fun d => phi K (K+B) (vertexTemplateF d)) :=
  monotone_nat_of_le_succ (fun i => by
    rw [vertexTemplateF_succ,phi_add]
    exact le_add_of_nonneg_right (phi_vertexTemplate_nonnegative_term hKB))

#print axioms vertexTemplateH_phi_antitone_step
#print axioms vertexTemplateF_phi_mono

end HTTrees.ForestAnalytic
