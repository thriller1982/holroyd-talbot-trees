module

public import HTTrees.ForestTransitionAffine
public import HTTrees.TemplateConsequences
public import HTTrees.TemplateFirstRowAffine
public import HTTrees.TemplateBalanced
public import Mathlib.Tactic.LinearCombination
public import HTTrees.VertexAffine2LFull
public import HTTrees.VertexAffine2RFull
public import HTTrees.VertexAffine3LFull
public import HTTrees.VertexAffine3RFull
public import HTTrees.VertexAffine4LFull
public import HTTrees.VertexAffine4RFull
public import HTTrees.VertexAffine5LFull
public import HTTrees.VertexAffine5RFull

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

def templateRow (d : ℕ) : Fin 5 := ⟨min (d-1) 4,by omega⟩

theorem vertexTemplateH_phi_antitone {K B : ℕ} (h : K<B) :
    Antitone (fun d => phi K (K+B) (vertexTemplateH d)) :=
  antitone_nat_of_succ_le (fun _ => vertexTemplateH_phi_antitone_step h)

theorem vertexTemplateF_phi_le_H {K B : ℕ} (h : K≤B) (d : ℕ) :
    phi K (K+B) (vertexTemplateF d) ≤ phi K (K+B) (vertexTemplateH d) := by
  rw [vertexTemplateH,phi_add]
  have hn := phi_vertex_prefix K B d d h le_rfl
  rw [← mul_pow,← momentX] at hn
  have hp : (0 : ℚ)≤transitionPrefix K B d d := by positivity
  rw [← hn] at hp
  exact le_add_of_nonneg_right hp

theorem vertex_template_table (right : Bool) {K r d : ℕ} (hr : 5≤r) (hK : K<r) (hd : 1≤d) :
    let B := r-1+(if right then 1 else 0)
    let f := if right then vertexTemplateH d else vertexTemplateF d
    let C0 := if right then templateC1 (templateRow d) else templateC0 (templateRow d)
    phi K (K+B) f ≤ templateLambda (templateRow d)*phi K (K+B) X+
      (C0+templateC (templateRow d) (decide (r≤8))/(r : ℚ))*phi K (K+B) 1 := by
  dsimp only
  by_cases hd5 : d<5
  · interval_cases d
    · simpa [templateRow,templateLambda,templateC0,templateC1,templateC] using
        template_firstRow_affine right hK hr
    · cases right
      · have H := vertexAffine2L_affine hK hr (Or.inl (by decide))
        dsimp only at H
        simp only [Bool.false_eq_true,ite_false,ite_true]
        rw [phi_X_eq_binomial_mean K (r-1+0) (by omega)]
        norm_num [templateRow,templateLambda,templateC0,templateC1,templateC,vertexAffineError,Nat.lt_succ_iff] at H ⊢
        linear_combination H
      · have H := vertexAffine2R_affine hK hr (Or.inl (by decide))
        dsimp only at H
        simp only [Bool.false_eq_true,ite_false,ite_true]
        rw [phi_X_eq_binomial_mean K (r-1+1) (by omega)]
        norm_num [templateRow,templateLambda,templateC0,templateC1,templateC,vertexAffineError,Nat.lt_succ_iff] at H ⊢
        linear_combination H
    · cases right
      · have H := vertexAffine3L_affine hK hr (Or.inl (by decide))
        dsimp only at H
        simp only [Bool.false_eq_true,ite_false,ite_true]
        rw [phi_X_eq_binomial_mean K (r-1+0) (by omega)]
        norm_num [templateRow,templateLambda,templateC0,templateC1,templateC,vertexAffineError,Nat.lt_succ_iff] at H ⊢
        linear_combination H
      · have H := vertexAffine3R_affine hK hr (Or.inl (by decide))
        dsimp only at H
        simp only [Bool.false_eq_true,ite_false,ite_true]
        rw [phi_X_eq_binomial_mean K (r-1+1) (by omega)]
        norm_num [templateRow,templateLambda,templateC0,templateC1,templateC,vertexAffineError,Nat.lt_succ_iff] at H ⊢
        linear_combination H
    · cases right
      · have H := vertexAffine4L_affine hK hr (Or.inl (by decide))
        dsimp only at H
        simp only [Bool.false_eq_true,ite_false,ite_true]
        rw [phi_X_eq_binomial_mean K (r-1+0) (by omega)]
        norm_num [templateRow,templateLambda,templateC0,templateC1,templateC,vertexAffineError,Nat.lt_succ_iff] at H ⊢
        linear_combination H
      · have H := vertexAffine4R_affine hK hr (Or.inl (by decide))
        dsimp only at H
        simp only [Bool.false_eq_true,ite_false,ite_true]
        rw [phi_X_eq_binomial_mean K (r-1+1) (by omega)]
        norm_num [templateRow,templateLambda,templateC0,templateC1,templateC,vertexAffineError,Nat.lt_succ_iff] at H ⊢
        linear_combination H
  · have hrow : templateRow d=4 := by apply Fin.ext; simp [templateRow,Nat.min_eq_right (by omega : 4≤d-1)]
    rw [hrow]
    cases right
    · let B := r-1
      change phi K (K+B) (vertexTemplateF d) ≤ _
      have hb : 0<B := by dsimp [B]; omega
      by_cases h : K<B
      · have H := vertexAffine5L_affine hK hr (Or.inr (show K<r-1+0 from h))
        dsimp only at H
        have E := (vertexTemplateF_phi_le_H h.le d).trans (vertexTemplateH_phi_antitone h (show 5≤d by omega))
        refine E.trans ?_
        change _ ≤ templateLambda 4*phi K (K+B) X+(templateC0 4+templateC 4 (decide (r≤8))/(r : ℚ))*phi K (K+B) 1
        rw [phi_X_eq_binomial_mean K B hb]
        norm_num [B,templateRow,templateLambda,templateC0,templateC1,templateC,vertexAffineError,Nat.lt_succ_iff] at H ⊢
        linear_combination H
      · have he : K=B := by dsimp [B] at *; omega
        have hrB : r=B+1 := by dsimp [B]; omega
        have HB := vertexTemplateF_balanced_affine (m:=B) (d:=d) (by dsimp [B]; omega)
        rw [he]
        change phi B (B+B) (vertexTemplateF d) ≤ templateLambda 4*phi B (B+B) X+
          (templateC0 4+templateC 4 (decide (r≤8))/(r : ℚ))*phi B (B+B) 1
        rw [phi_X_eq_binomial_mean B B hb,← two_mul,phi_one]
        have Hhalf : (B : ℚ)/((2*B : ℕ) : ℚ)=1/2 := by
          have hb' : (0 : ℚ)<B := by exact_mod_cast hb
          push_cast
          field_simp
        rw [Hhalf]
        have Hc : templateC 4 (decide (r≤8)) = (if B<8 then (49/100 : ℚ) else 35/100) := by
          by_cases hB : B<8
          · have hR : r≤8 := by omega
            norm_num [templateC,hB,hR]
          · have hR : ¬r≤8 := by omega
            norm_num [templateC,hB,hR]
        rw [Hc,show (r : ℚ)=(B : ℚ)+1 by exact_mod_cast hrB]
        norm_num [templateCentral,templateLambda,templateC0] at HB ⊢
        linear_combination HB
    · let B := r-1+1
      have h : K<B := by dsimp [B]; omega
      have E := vertexTemplateH_phi_antitone h (show 5≤d by omega)
      have H := vertexAffine5R_affine hK hr (Or.inr (show K<r-1+1 from h))
      dsimp only at H
      change phi K (K+B) (vertexTemplateH d) ≤ _
      refine E.trans ?_
      change _ ≤ templateLambda 4*phi K (K+B) X+(templateC1 4+templateC 4 (decide (r≤8))/(r : ℚ))*phi K (K+B) 1
      rw [phi_X_eq_binomial_mean K B (by dsimp [B]; omega)]
      norm_num [B,templateRow,templateLambda,templateC0,templateC1,templateC,vertexAffineError,Nat.lt_succ_iff] at H ⊢
      linear_combination H

#print axioms vertex_template_table

end HTTrees.ForestAnalytic
