module

public import HTTrees.TemplateFirstRow
public import HTTrees.TemplateTailMonotonicity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem template_firstRow_affine (right : Bool) {K r : ℕ} (hK : K<r) (hr : 5≤r) :
    let B := r-1+(if right then 1 else 0)
    let g := if right then vertexTemplateH 1 else vertexTemplateF 1
    let C0 : ℚ := if right then 3003125/10000000 else 75625/1000000
    phi K (K+B) g ≤ (145/100)*phi K (K+B) X+(C0+(34/100)/(r : ℚ))*phi K (K+B) 1 := by
  let B := r-1+(if right then 1 else 0)
  let g := if right then vertexTemplateH 1 else vertexTemplateF 1
  let C0 : ℚ := if right then 3003125/10000000 else 75625/1000000
  change phi K (K+B) g ≤ _
  have H := template_firstRow_phi_test right hK hr
  have HC2 : (C (2 : ℚ) : ℚ⟦X⟧)=2 := by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one]; norm_num
  have HC3 : (C (3 : ℚ) : ℚ⟦X⟧)=3 := by rw [show (3:ℚ)=2+1 by norm_num,map_add,map_one,HC2]; norm_num
  have HE : momentCubic (row1W right r) =
      C (r : ℚ)*(C (145/100)*X+C C0-g)+C (34/100) := by
    cases right <;>
      simp only [momentCubic,row1W,ite_true,ite_false,Bool.false_eq_true,vertexTemplateH,
        vertexTemplateF,Finset.sum_range_one,pow_zero,pow_one,mul_one,momentX,C0,g] <;>
      simp only [map_add,map_sub,map_mul,map_natCast,map_zero,zero_mul,add_zero,HC2,HC3] <;> ring
  change 0≤phi K (K+B) (momentCubic (row1W right r)) at H
  rw [HE,phi_add,phi_C_mul,phi_sub,phi_add,phi_C_mul,
    show C C0=C C0*1 by simp,phi_C_mul,show (C (34/100 : ℚ) : ℚ⟦X⟧)=C (34/100)*1 by simp,phi_C_mul] at H
  have hp : (0 : ℚ)<r := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  have hdiv : ((34/100)/(r : ℚ))*(r : ℚ)=34/100 := by field_simp
  linear_combination H-phi K (K+B) 1*hdiv

#print axioms template_firstRow_affine

end HTTrees.ForestAnalytic
