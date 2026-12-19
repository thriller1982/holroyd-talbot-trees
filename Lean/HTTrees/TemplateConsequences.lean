module

public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

namespace HTTrees.ForestAnalytic

def templateR : ℚ := 38766/100000

def templateQ0 (u : ℚ) : ℚ := 1-(1/2-u)/(61234/100000)

def templateLambda : Fin 5 → ℚ
  | 0 => 145/100
  | 1 => 176/100
  | 2 => 186/100
  | 3 => 188/100
  | 4 => 188/100

def templateC0 : Fin 5 → ℚ
  | 0 => 75625/1000000
  | 1 => 929/10000
  | 2 => 883/10000
  | 3 => 886/10000
  | 4 => 911/10000

def templateC1 : Fin 5 → ℚ
  | 0 => 3003125/10000000
  | 1 => 1475/10000
  | 2 => 1011/10000
  | 3 => 916/10000
  | 4 => 911/10000

def templateC (row : Fin 5) (small : Bool) : ℚ :=
  if row=0 then 34/100 else if small then 49/100 else 35/100

def templateAThreshold (row : Fin 5) : ℚ := if row=0 then 362/1000 else 372/1000

private theorem inv_nat_ge_of_le {r l : ℕ} (hr : 0<r) (hl : r≤l) :
    (1 : ℚ)/(l : ℚ)≤1/(r : ℚ) := by
  apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hr) (by exact_mod_cast hl)

theorem template_line_a_lower (row : Fin 5) (small : Bool)
    {a Q Y z : ℚ} (hz : 0<z) (hY : Y≤Q)
    (hQ : templateQ0 a+53/100*z≤Q)
    (hl : Q<templateLambda row*a+templateC0 row+
        (templateC1 row-templateC0 row)*Y+templateC row small*z) :
    templateAThreshold row<a := by
  fin_cases row <;> cases small <;>
    norm_num [templateAThreshold,templateQ0,templateLambda,templateC0,templateC1,templateC] at * <;>
    linarith

theorem template_line_rank_ge_nine (row : Fin 5) {r : ℕ}
    (hr : 5≤ r) {a Q Y : ℚ} (hY : Y≤Q)
    (ha : a≤templateR-(35/100)/(r : ℚ))
    (hQ : templateQ0 a+(53/100)/(r : ℚ)≤Q)
    (hl : Q<templateLambda row*a+templateC0 row+
        (templateC1 row-templateC0 row)*Y+templateC row (decide (r≤8))/(r : ℚ)) :
    9≤ r := by
  by_contra! h
  have H : (1 : ℚ)/8≤1/(r : ℚ) := inv_nat_ge_of_le (r:=r) (l:=8) (by omega) (by omega)
  have he : decide (r≤8)=true := decide_eq_true (by omega)
  rw [he] at hl
  have H' := template_line_a_lower row true (z:=1/(r : ℚ)) (by positivity) hY
    (by simpa only [div_mul_eq_mul_div,one_mul,mul_one_div] using hQ)
    (by simpa only [div_mul_eq_mul_div,one_mul,mul_one_div] using hl)
  fin_cases row <;> norm_num [templateAThreshold,templateR,div_eq_mul_inv] at * <;> linarith

/-- Linear consequences of the certified affine template bounds. The row
with d=1 still needs the sharper link substitution. -/
theorem template_line_large_consequences (row : Fin 5) {r : ℕ} (hr : 9≤ r)
    {a Q Y : ℚ} (hY : Y≤Q)
    (ha : a≤templateR-(35/100)/(r : ℚ))
    (hQ : templateQ0 a+(53/100)/(r : ℚ)≤Q)
    (hl : Q<templateLambda row*a+templateC0 row+
        (templateC1 row-templateC0 row)*Y+templateC row false/(r : ℚ)) :
    templateAThreshold row<a ∧
      (if row=0 then Q<823/1000 ∧ 30≤ r ∧ 774/1000<Y
       else Q<82/100 ∧ 71≤ r) := by
  let z : ℚ := 1/(r : ℚ)
  have hz : 0<z := by positivity
  have Ha : a≤templateR-35/100*z := by simpa [z,div_eq_mul_inv] using ha
  have HQ : templateQ0 a+53/100*z≤Q := by simpa [z,div_eq_mul_inv] using hQ
  have HL : Q<templateLambda row*a+templateC0 row+
      (templateC1 row-templateC0 row)*Y+templateC row false*z := by simpa [z,div_eq_mul_inv] using hl
  have ha0 := template_line_a_lower row false hz hY HQ HL
  refine ⟨ha0,?_⟩
  have inv_ge (m : ℕ) (hm : r≤m) : (1 : ℚ)/(m : ℚ)≤z :=
    inv_nat_ge_of_le (by omega) hm
  fin_cases row <;>
    norm_num [templateAThreshold,templateQ0,templateLambda,templateC0,templateC1,templateC,templateR] at *
  · refine ⟨by linarith,?_,by linarith⟩
    by_contra! h
    have H := inv_ge 29 (by omega)
    norm_num at H
    linarith
  all_goals
    refine ⟨by linarith,?_⟩
    by_contra! h
    have H := inv_ge 70 (by omega)
    norm_num at H
    linarith

def templateD1C : ℚ := 1369/10000
def templateD1C' : ℚ := (3-126/100)*templateR-2*templateR^2
def templateD1c' : ℚ := 308/1000-(115/1000)*(3-4*templateR-126/100)
def templateD1B : ℚ := 1-templateD1C'+templateD1C

/-- The sharper d=1 tangent line, after using the vertex-link mean. -/
theorem template_D1_final {r : ℕ} (hr : 30≤ r) {a Q Y : ℚ} (hY : Y≤Q)
    (ha : a≤templateR-(35/100)/(r : ℚ))
    (hQ : templateQ0 a+(53/100)/(r : ℚ)≤Q)
    (hline : Q<126/100*a+(1-Y)*(templateD1C+(16/100)/(r : ℚ))+
      Y*(templateD1C'+templateD1c'/(r : ℚ))) :
    Q<82/100 ∧ 62≤ r := by
  let z : ℚ := 1/(r : ℚ)
  have hz : 0<z := by positivity
  have hz30 : z≤1/30 := by
    exact inv_nat_ge_of_le (by decide : 0<30) hr
  have Ha : a≤templateR-35/100*z := by simpa [z,div_eq_mul_inv] using ha
  have HQ : templateQ0 a+53/100*z≤Q := by simpa [z,div_eq_mul_inv] using hQ
  let B := templateD1B-(templateD1c'-16/100)*z
  have HB : 0<B := by
    dsimp [B]
    norm_num [templateD1B,templateD1c',templateD1C',templateD1C,templateR]
    linarith
  have HC : 0≤(templateD1C'+templateD1c'*z)-(templateD1C+16/100*z) := by
    norm_num [templateD1c',templateD1C',templateD1C,templateR]
    linarith
  have HL : Q<126/100*a+(1-Y)*(templateD1C+16/100*z)+
      Y*(templateD1C'+templateD1c'*z) := by simpa [z,div_eq_mul_inv] using hline
  have Hsub : B*Q<126/100*a+templateD1C+16/100*z := by
    have H := mul_le_mul_of_nonneg_left hY HC
    dsimp [B,templateD1B]
    nlinarith only [H,HL]
  have Htop : Q<82/100 := by
    apply (mul_lt_mul_iff_right₀ HB).mp
    exact Hsub.trans_le (by
      dsimp [B]
      norm_num [templateD1B,templateD1c',templateD1C',templateD1C,templateR] at Ha ⊢
      linarith only [Ha,hz])
  refine ⟨Htop,?_⟩
  have Hc : 0<126/100*a+templateD1C+16/100*z-B*(templateQ0 a+53/100*z) := by
    linarith [mul_le_mul_of_nonneg_left HQ HB.le]
  have Hp : 0≤126/100-B/(61234/100000) := by
    dsimp [B]
    norm_num [templateD1B,templateD1c',templateD1C',templateD1C,templateR]
    linarith
  have Hm := mul_le_mul_of_nonneg_left Ha Hp
  have Hupper : 0<126/100*(templateR-35/100*z)+templateD1C+16/100*z-
      B*(templateQ0 (templateR-35/100*z)+53/100*z) := by
    unfold templateQ0 at Hc ⊢
    nlinarith only [Hc,Hm]
  by_contra! hn
  have Hinv : (1:ℚ)/61≤z := inv_nat_ge_of_le (r:=r) (l:=61) (by omega) (by omega)
  have Hz2 := sq_nonneg z
  dsimp [B] at Hupper
  norm_num [templateR,templateD1C,templateD1C',templateD1B,templateD1c',templateQ0] at *
  nlinarith only [Hupper,Hinv,Hz2]

#print axioms template_line_large_consequences
#print axioms template_D1_final

end HTTrees.ForestAnalytic
