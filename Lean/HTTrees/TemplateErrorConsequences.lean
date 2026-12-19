module

public import HTTrees.TemplateConsequences

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem template_error_a_above_point32 (row : Fin 5) {r : ℕ} (hr : 22≤r)
    {a Q Y η : ℚ} (ha : 0≤a) (hY : Y≤Q) (hη : η≤12/10000)
    (hQ : a≤32/100 → 1/(1+32/100+1/27)≤Q)
    (hl : Q<templateLambda row*a+templateC0 row+
        (templateC1 row-templateC0 row)*Y+(templateC row false+η)/(r : ℚ)) :
    32/100<a := by
  by_contra! h
  have Hq := hQ h
  let z : ℚ := 1/(r : ℚ)
  have hz : 0≤z := by positivity
  have hz22 : z≤1/22 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hr)
  have L : Q<templateLambda row*a+templateC0 row+
      (templateC1 row-templateC0 row)*Y+(templateC row false+12/10000)*z := by
    exact hl.trans_le (add_le_add le_rfl (by
      change (templateC row false+η)/(r:ℚ)≤(templateC row false+12/10000)*z
      have E : (templateC row false+η)/(r:ℚ)=(templateC row false+η)*z := div_eq_mul_one_div _ _
      rw [E]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hη) hz))
  fin_cases row <;>
    norm_num [templateLambda,templateC0,templateC1,templateC] at L Hq <;> linarith

theorem template_error_R4 (row : Fin 5) {r : ℕ} (hr : 22≤r)
    {a Q Y η : ℚ} (hY : Y≤Q) (hη : η≤12/10000)
    (ha : a≤templateR-(35/100)/(r : ℚ)) (hQ : templateQ0 a+(53/100)/(r : ℚ)≤Q)
    (hl : Q<templateLambda row*a+templateC0 row+
        (templateC1 row-templateC0 row)*Y+(templateC row false+η)/(r : ℚ)) :
    templateAThreshold row<a ∧ 29≤r ∧
      (η≤5/100000 → 30≤r ∧ (row≠0 → 71≤r)) ∧
      (if row=0 then Q<823/1000 ∧ 774/1000<Y else Q<82/100) ∧
      (η≤5/100000 → Q<(145/100*a+75625/1000000)/(7753125/10000000)+(44/100)/(r : ℚ)) := by
  let z : ℚ := 1/(r : ℚ)
  have hz : 0<z := by positivity
  have Ha : a≤templateR-35/100*z := by simpa [z,div_eq_mul_inv] using ha
  have HQ : templateQ0 a+53/100*z≤Q := by simpa [z,div_eq_mul_inv] using hQ
  have L (e : ℚ) (he : η≤e) : Q<templateLambda row*a+templateC0 row+
      (templateC1 row-templateC0 row)*Y+(templateC row false+e)*z := by
    exact hl.trans_le (add_le_add le_rfl (by
      change (templateC row false+η)/(r:ℚ)≤(templateC row false+e)*z
      have E : (templateC row false+η)/(r:ℚ)=(templateC row false+η)*z := div_eq_mul_one_div _ _
      rw [E]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl he) hz.le))
  have HL := L _ hη
  have inv_ge (m : ℕ) (hm : r≤m) : (1:ℚ)/(m:ℚ)≤z :=
    div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0<r by omega)) (by exact_mod_cast hm)
  have Hthreshold : templateAThreshold row<a := by
    fin_cases row <;>
      norm_num [templateAThreshold,templateQ0,templateLambda,templateC0,templateC1,templateC] at HQ HL ⊢ <;>
      linarith only [HQ,HL,hY,hz]
  have H29 : 29≤r := by
    by_contra! h
    have H := inv_ge 28 (by omega)
    fin_cases row <;>
      norm_num [templateQ0,templateR,templateLambda,templateC0,templateC1,templateC] at HQ HL Ha H <;>
      linarith only [HQ,HL,Ha,H,hY]
  have Fine (he : η≤5/100000) : 30≤r ∧ (row≠0 → 71≤r) := by
    have HF := L _ he
    have H30 : 30≤r := by
      by_contra! h
      have H := inv_ge 29 (by omega)
      fin_cases row <;>
        norm_num [templateQ0,templateR,templateLambda,templateC0,templateC1,templateC] at HQ HF Ha H <;>
        linarith only [HQ,HF,Ha,H,hY]
    refine ⟨H30,?_⟩
    intro hrow
    by_contra! h
    have H := inv_ge 70 (by omega)
    fin_cases row <;>
      norm_num [templateQ0,templateR,templateLambda,templateC0,templateC1,templateC] at HQ HF Ha H hrow <;>
      linarith only [HQ,HF,Ha,H,hY]
  have Top : if row=0 then Q<823/1000 ∧ 774/1000<Y else Q<82/100 := by
    fin_cases row <;>
      norm_num [templateAThreshold,templateQ0,templateR,templateLambda,templateC0,templateC1,templateC] at HQ HL Ha Hthreshold ⊢
    · exact ⟨by linarith only [HL,Ha,hY,hz],by linarith only [HL,Ha,HQ,hz,Hthreshold]⟩
    all_goals linarith only [HL,Ha,hY,hz]
  refine ⟨Hthreshold,H29,Fine,Top,?_⟩
  intro he
  have HF := L _ he
  have ha' : (362/1000:ℚ)<a := lt_of_le_of_lt (by unfold templateAThreshold; split <;> norm_num) Hthreshold
  rw [div_eq_mul_one_div (44/100 : ℚ)]
  have Hz : (r:ℚ)⁻¹=z := by simp [z]
  rw [← Hz] at HF Ha hz
  fin_cases row <;>
    norm_num [templateQ0,templateR,templateLambda,templateC0,templateC1,templateC] at HF Ha ⊢ <;>
    linarith only [HF,Ha,hY,hz,ha']

theorem template_D1_final_error {r : ℕ} (hr : 30≤ r) {a Q Y : ℚ} (hY : Y≤Q)
    (ha : a≤templateR-(35/100)/(r : ℚ))
    (hQ : templateQ0 a+(53/100)/(r : ℚ)≤Q)
    (hline : Q<126/100*a+(1-Y)*(templateD1C+(16/100)/(r : ℚ))+
      Y*(templateD1C'+templateD1c'/(r : ℚ))+(5/100000)/(r : ℚ)) :
    Q<82/100 ∧ 62≤ r := by
  let z : ℚ := 1/(r : ℚ)
  have hz : 0<z := by positivity
  have hz30 : z≤1/30 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hr)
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
      Y*(templateD1C'+templateD1c'*z)+5/100000*z := by simpa [z,div_eq_mul_inv] using hline
  have Hsub : B*Q<126/100*a+templateD1C+16005/100000*z := by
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
  have Hc : 0<126/100*a+templateD1C+16005/100000*z-B*(templateQ0 a+53/100*z) := by
    linarith [mul_le_mul_of_nonneg_left HQ HB.le]
  have Hp : 0≤126/100-B/(61234/100000) := by
    dsimp [B]
    norm_num [templateD1B,templateD1c',templateD1C',templateD1C,templateR]
    linarith
  have Hm := mul_le_mul_of_nonneg_left Ha Hp
  have Hupper : 0<126/100*(templateR-35/100*z)+templateD1C+16005/100000*z-
      B*(templateQ0 (templateR-35/100*z)+53/100*z) := by
    unfold templateQ0 at Hc ⊢
    nlinarith only [Hc,Hm]
  by_contra! hn
  have Hinv : (1:ℚ)/61≤z := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0<r by omega)) (by exact_mod_cast (show r≤61 by omega))
  have Hz2 := sq_nonneg z
  dsimp [B] at Hupper
  norm_num [templateR,templateD1C,templateD1C',templateD1B,templateD1c',templateQ0] at *
  nlinarith only [Hupper,Hinv,Hz2]

#print axioms template_error_R4
#print axioms template_D1_final_error

end HTTrees.ForestAnalytic
