module

public import HTTrees.TemplateFirstRowAffine
public import HTTrees.TemplateConsequences
public import HTTrees.ForestTransitionAffine
public import HTTrees.ForestVertexMeanBound

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- The higher-rank tangents at 0.37 and R for the two quadratic slices. -/
theorem template_sharper_tangent (right : Bool) {K r : ℕ} (hr : 30≤r) :
    let B := r-1+(if right then 1 else 0)
    let g := if right then vertexTemplateH 1 else vertexTemplateF 1
    let L : ℚ := if right then 3-4*templateR else 126/100
    let C0 : ℚ := if right then 2*templateR^2 else templateD1C
    let c : ℚ := if right then 308/1000 else 16/100
    phi K (K+B) g ≤ L*phi K (K+B) X+(C0+c/(r : ℚ))*phi K (K+B) 1 := by
  let B := r-1+(if right then 1 else 0)
  let n := K+B
  let p : ℚ := (K : ℚ)/n
  let q : ℚ := if K=0 then 0 else (K : ℚ)*((K : ℚ)-1)/((n : ℚ)*((n : ℚ)-1))
  have HB : 2≤B := by dsimp [B]; cases right <;> simp <;> omega
  have Hx := phi_X_eq_binomial_mean K B (by omega)
  obtain ⟨H1,H2⟩ := chooseMoments_two_normalized (K:=K) HB
  have Hq : phi K (K+B) (X^2) = q*phi K (K+B) 1 := by
    rw [phi_monomial (Nat.le_add_right K B),← chooseMoment,phi_one]
    exact H2.trans (by rw [chooseMoment_zero,mul_comm])
  have HD : p^2-q≤(4/27)/((B : ℚ)-1) := templateMoment_two_deficit (K:=K) HB
  have hφ : 0≤phi K (K+B) 1 := by rw [phi_one]; positivity
  have Hr : (30 : ℚ)≤r := by exact_mod_cast hr
  have Hrp : (0 : ℚ)<r := by positivity
  have HC2 : (C (2 : ℚ) : ℚ⟦X⟧)=2 := by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one]; norm_num
  have HC3 : (C (3 : ℚ) : ℚ⟦X⟧)=3 := by rw [show (3:ℚ)=2+1 by norm_num,map_add,map_one,HC2]; norm_num
  dsimp only
  cases right
  · have Hcast : (B : ℚ)=(r : ℚ)-1 := by change ((r-1 : ℕ) : ℚ)=_; rw [Nat.cast_sub (by omega),Nat.cast_one]
    have Hp : p^2-q≤(16/100)/(r : ℚ) := by
      rw [Hcast] at HD
      refine HD.trans ((div_le_div_iff₀ (by linarith) Hrp).mpr ?_)
      linarith
    have H := mul_le_mul_of_nonneg_right
      (show 2*p-q≤(126/100)*p+templateD1C+(16/100)/(r : ℚ) by
        unfold templateD1C
        nlinarith only [Hp,sq_nonneg (p-37/100)]) hφ
    change phi K (K+B) (vertexTemplateF 1) ≤ _
    simp only [vertexTemplateF,Finset.sum_range_one,pow_zero,mul_one,phi_sub,phi_C_mul]
    rw [Hx,Hq]
    change 2*(p*phi K (K+B) 1)-q*phi K (K+B) 1 ≤
      (126/100)*(p*phi K (K+B) 1)+(templateD1C+(16/100)/(r : ℚ))*phi K (K+B) 1
    linear_combination H
  · have Hcast : (B : ℚ)=(r : ℚ) := by change ((r-1+1 : ℕ) : ℚ)=_; exact_mod_cast Nat.sub_add_cancel (by omega : 1≤r)
    have Hp : 2*(p^2-q)≤(308/1000)/(r : ℚ) := by
      rw [Hcast] at HD
      refine (mul_le_mul_of_nonneg_left HD (by norm_num : (0 : ℚ)≤2)).trans ?_
      rw [← mul_div_assoc]
      exact (div_le_div_iff₀ (by linarith) Hrp).mpr (by linarith)
    have H := mul_le_mul_of_nonneg_right
      (show 3*p-2*q≤(3-4*templateR)*p+2*templateR^2+(308/1000)/(r : ℚ) by
        nlinarith only [Hp,sq_nonneg (p-templateR)]) hφ
    change phi K (K+B) (vertexTemplateH 1) ≤ _
    have E : vertexTemplateH 1=C 3*X-C 2*X^2 := by
      simp only [vertexTemplateH,vertexTemplateF,Finset.sum_range_one,pow_zero,mul_one,pow_one,momentX,HC2,HC3]
      ring
    rw [E,phi_sub,phi_C_mul,phi_C_mul,Hx,Hq]
    change 3*(p*phi K (K+B) 1)-2*(q*phi K (K+B) 1) ≤
      (3-4*templateR)*(p*phi K (K+B) 1)+(2*templateR^2+(308/1000)/(r : ℚ))*phi K (K+B) 1
    linear_combination H

#print axioms template_sharper_tangent

end HTTrees.ForestAnalytic
