module

public import HTTrees.TemplateTailMonotonicity
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

theorem vertexTemplateF_succ_left (d : ℕ) :
    vertexTemplateF (d+1)-1=(1-X)*(C 2*X-1)+momentX*(vertexTemplateF d-1) := by
  induction d with
  | zero =>
    have HC : (C (2 : ℚ) : ℚ⟦X⟧)=2 := by rw [show (2:ℚ)=1+1 by norm_num,map_add,map_one]; norm_num
    simp [vertexTemplateF,momentX,HC]
    ring
  | succ d ih =>
    rw [vertexTemplateF_succ (d+1),vertexTemplateF_succ d,pow_succ]
    linear_combination ih-vertexTemplateF_succ d

def templateCentral (m : ℕ) : ℚ := ((2*m).choose m : ℚ)

noncomputable def vertexTemplateBalancedExcess (m : ℕ) : ℚ :=
  phi m (2*m) (vertexTemplateF m)-templateCentral m

theorem vertexTemplateBalancedExcess_step (m : ℕ) :
    vertexTemplateBalancedExcess (m+1)=vertexTemplateBalancedExcess m+templateCentral m/((m : ℚ)+1) := by
  have H := congrArg (phi (m+1) (2*(m+1))) (vertexTemplateF_succ_left m)
  have HM := phi_momentX_pow_mul (k:=m) (M:=2*m) 1 (by omega) (vertexTemplateF m-1)
  simp only [pow_one] at HM
  rw [show 2*m+2*1=2*(m+1) by omega] at HM
  have HX := phi_X_mul m (2*m) (1 : ℚ⟦X⟧)
  rw [mul_one] at HX
  rw [phi_sub,phi_one,phi_add,HM,phi_sub,phi_one,
    show 2*(m+1)=2*m+1+1 by omega,
    phi_pascal (by omega : m+1≤2*m+1),phi_sub,phi_C_mul,
    HX,phi_one,phi_one] at H
  have HP : (2*m+1).choose (m+1)=(2*m).choose m+(2*m).choose (m+1) := Nat.choose_succ_succ _ _
  rw [HP,Nat.cast_add] at H
  have HQ := Nat.choose_succ_right_eq (2*m) m
  rw [show 2*m-m=m by omega] at HQ
  have HC := (show (((2*m).choose (m+1) : ℕ) : ℚ)*((m : ℚ)+1)=
      ((2*m).choose m : ℚ)*(m : ℚ) by exact_mod_cast HQ)
  have HE : ((2*m).choose m : ℚ)-((2*m).choose (m+1) : ℚ)=
      ((2*m).choose m : ℚ)/((m : ℚ)+1) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -HC
  rw [vertexTemplateBalancedExcess,vertexTemplateBalancedExcess,templateCentral,templateCentral]
  rw [show 2*(m+1)=2*m+1+1 by omega]
  linear_combination H+HE

theorem templateCentral_step (m : ℕ) :
    templateCentral (m+1)=((4*(m : ℚ)+2)/((m : ℚ)+1))*templateCentral m := by
  have HS := Nat.choose_symm (show m+1≤2*m+1 by omega)
  rw [show 2*m+1-(m+1)=m by omega] at HS
  have HT := Nat.choose_mul_succ_eq (2*m) m
  rw [show 2*m+1-m=m+1 by omega] at HT
  have HC := (show ((2*m).choose m : ℚ)*((2*m+1 : ℕ) : ℚ)=
        ((2*m+1).choose m : ℚ)*((m+1 : ℕ) : ℚ) by exact_mod_cast HT)
  push_cast at HC
  rw [templateCentral,templateCentral,show 2*(m+1)=2*m+1+1 by omega,
    Nat.choose_succ_succ,← HS,Nat.cast_add]
  field_simp
  linear_combination -2*HC

theorem vertexTemplateBalancedExcess_le (m : ℕ) (hm : 2≤m) :
    vertexTemplateBalancedExcess m ≤ (3/5/((m : ℚ)+1))*templateCentral m := by
  have HB : vertexTemplateBalancedExcess 0 = 0-1 := by
    norm_num [vertexTemplateBalancedExcess,phi,vertexTemplateF,templateCentral]
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m<3
    · interval_cases m <;>
      norm_num [vertexTemplateBalancedExcess_step,HB,templateCentral,Nat.choose]
    · have hp : (3 : ℚ)≤ m := by exact_mod_cast (show 3≤m by omega)
      have hc : 0≤templateCentral m := by unfold templateCentral; positivity
      have HI := ih (by omega)
      rw [vertexTemplateBalancedExcess_step,templateCentral_step]
      have HF : ((3/5/((m : ℚ)+1))+(1/((m : ℚ)+1))) ≤
          (3/5/((m : ℚ)+1+1))*((4*(m : ℚ)+2)/((m : ℚ)+1)) := by
        have h1 : 0 < (m : ℚ)+1 := by positivity
        have h2 : 0 < (m : ℚ)+1+1 := by positivity
        field_simp
        nlinarith
      have H := mul_le_mul_of_nonneg_right HF hc
      push_cast
      linear_combination HI+H

theorem vertexTemplateF_phi_stable (K B d : ℕ) (hd : K≤d) :
    phi K (K+B) (vertexTemplateF d)=phi K (K+B) (vertexTemplateF K) := by
  induction d with
  | zero => simp [show K=0 by omega]
  | succ d ih =>
    by_cases h : K≤d
    · rw [vertexTemplateF_succ,phi_add,ih h]
      have HX : (C 2*X-X^2)*momentX^d=X^(d+1)*((C 2-X)*(1-X)^d) := by
        rw [momentX,mul_pow,pow_succ]
        ring
      rw [HX,phi_X_pow_zero_of_lt (by omega : K<d+1),add_zero]
    · rw [show d+1=K by omega]

/-- Diagonal case of the final affine row, for either error column. -/
theorem vertexTemplateF_balanced_affine {m d : ℕ} (hm : 4≤m) :
    phi m (2*m) (vertexTemplateF d) ≤
      (10311/10000+(if m<8 then 49/100 else 35/100)/((m : ℚ)+1))*templateCentral m := by
  have Hh : phi m (m+m) (vertexTemplateF d) ≤ phi m (m+m) (vertexTemplateF m) := by
    by_cases h : d≤m
    · exact vertexTemplateF_phi_mono (K:=m) (B:=m) le_rfl h
    · exact (vertexTemplateF_phi_stable m m d (by omega)).le
  rw [← two_mul] at Hh
  have H := vertexTemplateBalancedExcess_le m (by omega)
  rw [vertexTemplateBalancedExcess] at H
  have hc : 0≤templateCentral m := by unfold templateCentral; positivity
  have hs : (1:ℚ)+3/5/((m:ℚ)+1) ≤
      10311/10000+(if m<8 then 49/100 else 35/100)/((m : ℚ)+1) := by
    by_cases hg : m<8
    · rw [if_pos hg]
      have ht : (5:ℚ)≤(m : ℚ)+1 := by exact_mod_cast (show 5≤m+1 by omega)
      have hpo : 0 < (m : ℚ)+1 := by positivity
      field_simp
      linarith
    · rw [if_neg hg]
      have ht : (9:ℚ)≤(m : ℚ)+1 := by exact_mod_cast (show 9≤m+1 by omega)
      have hpo : 0 < (m : ℚ)+1 := by positivity
      field_simp
      linarith
  have HP := mul_le_mul_of_nonneg_right hs hc
  linear_combination Hh+H+HP

#print axioms vertexTemplateF_balanced_affine

end HTTrees.ForestAnalytic
