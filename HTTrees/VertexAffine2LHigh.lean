module

public import HTTrees.ClearedMomentForward

@[expose] public section

namespace HTTrees.ForestAnalytic

open scoped Polynomial

def vertexAffine2L_f : ℕ → ℚ
  | 0 => (929/10000)
  | 1 => (-6/25)
  | 2 => (-1/1)
  | 3 => 3
  | 4 => (-1/1)
  | _ => 0

def vertexAffine2L_Y : ℕ → ℚ
  | 0 => 35/100
  | _ => 0

noncomputable def vertexAffine2L_poly (p : ℚ) : ℚ[X] := clearedMomentPoly 4 vertexAffine2L_f vertexAffine2L_Y 1 p

def vertexAffine2L_row0 (p : ℚ) : ℚ := (368485716/125)+(-1036515264/125)*p^1+(-165187584/5)*p^2+137986048*p^3+(-132120576/1)*p^4+33554432*p^5

private theorem vertexAffine2L_exact0 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[0] (vertexAffine2L_poly p).eval 32 = vertexAffine2L_row0 p := by
  have H := clearedMoment_forward_eval 4 0 32 vertexAffine2L_f vertexAffine2L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2L_poly,H]
  norm_num [vertexAffine2L_f,vertexAffine2L_Y,vertexAffine2L_row0,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2L_positive0_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2L_row0 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row0 p = (368485716/125)*u^0*(1-u)^5+(1583299764/125)*u^1*(1-u)^4+(2390236296/125)*u^2*(1-u)^3+(1625271464/125)*u^3*(1-u)^2+(506092516/125)*u^4*(1-u)^1+(2413572/5)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive0_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2L_row0 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row0 p = (2413572/5)*u^0*(1-u)^5+(199498492/125)*u^1*(1-u)^4+(245674568/125)*u^2*(1-u)^3+(149977752/125)*u^3*(1-u)^2+(56477268/125)*u^4*(1-u)^1+(13142892/125)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive0_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2L_row0 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row0 p = (13142892/125)*u^0*(1-u)^5+(74951652/125)*u^1*(1-u)^4+(223875288/125)*u^2*(1-u)^3+(350168872/125)*u^3*(1-u)^2+(260692028/125)*u^4*(1-u)^1+(72717684/125)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_nonneg0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[0] (vertexAffine2L_poly p).eval 32 := by
  rw [vertexAffine2L_exact0]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2L_positive0_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine2L_positive0_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine2L_positive0_2 p (by linarith) h1

def vertexAffine2L_row1 (p : ℚ) : ℚ := (12446004/25)+(-185032668/125)*p^1+(-26191098/5)*p^2+22832027*p^3+(-22049154/1)*p^4+5580961*p^5

private theorem vertexAffine2L_exact1 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[1] (vertexAffine2L_poly p).eval 32 = vertexAffine2L_row1 p := by
  have H := clearedMoment_forward_eval 4 1 32 vertexAffine2L_f vertexAffine2L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2L_poly,H]
  norm_num [vertexAffine2L_f,vertexAffine2L_Y,vertexAffine2L_row1,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2L_positive1_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2L_row1 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row1 p = (12446004/25)*u^0*(1-u)^5+(264891933/125)*u^1*(1-u)^4+(3170751531/1000)*u^2*(1-u)^3+(17060750647/8000)*u^3*(1-u)^2+(10466313871/16000)*u^4*(1-u)^1+(9786517797/128000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive1_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2L_row1 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row1 p = (9786517797/128000)*u^0*(1-u)^5+(63067255987/256000)*u^1*(1-u)^4+(74496240233/256000)*u^2*(1-u)^3+(85902055059/512000)*u^3*(1-u)^2+(127000966329/2048000)*u^4*(1-u)^1+(63515429751/4096000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive1_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2L_row1 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row1 p = (63515429751/4096000)*u^0*(1-u)^5+(95288091213/1024000)*u^1*(1-u)^4+(37369317789/128000)*u^2*(1-u)^3+(14973021839/32000)*u^3*(1-u)^2+(5629244303/16000)*u^4*(1-u)^1+(393963477/4000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_nonneg1 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[1] (vertexAffine2L_poly p).eval 32 := by
  rw [vertexAffine2L_exact1]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2L_positive1_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine2L_positive1_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine2L_positive1_2 p (by linarith) h1

def vertexAffine2L_row2 (p : ℚ) : ℚ := (8123736/125)+(-127121504/625)*p^1+(-16054804/25)*p^2+2925986*p^3+(-2850140/1)*p^4+719070*p^5

private theorem vertexAffine2L_exact2 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[2] (vertexAffine2L_poly p).eval 32 = vertexAffine2L_row2 p := by
  have H := clearedMoment_forward_eval 4 2 32 vertexAffine2L_f vertexAffine2L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2L_poly,H]
  norm_num [vertexAffine2L_f,vertexAffine2L_Y,vertexAffine2L_row2,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2L_positive2_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2L_row2 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row2 p = (8123736/125)*u^0*(1-u)^5+(171313024/625)*u^1*(1-u)^4+(1015918659/2500)*u^2*(1-u)^3+(5402295433/20000)*u^3*(1-u)^2+(3257908269/40000)*u^4*(1-u)^1+(2973332823/320000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive2_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2L_row2 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row2 p = (2973332823/320000)*u^0*(1-u)^5+(18536726193/640000)*u^1*(1-u)^4+(20638743587/640000)*u^2*(1-u)^3+(21638222001/1280000)*u^3*(1-u)^2+(30645414131/5120000)*u^4*(1-u)^1+(17188690269/10240000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive2_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2L_row2 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row2 p = (17188690269/10240000)*u^0*(1-u)^5+(27649018607/2560000)*u^1*(1-u)^4+(11572711271/320000)*u^2*(1-u)^3+(4785391421/80000)*u^3*(1-u)^2+(1823304917/40000)*u^4*(1-u)^1+(128300823/10000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_nonneg2 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[2] (vertexAffine2L_poly p).eval 32 := by
  rw [vertexAffine2L_exact2]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2L_positive2_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine2L_positive2_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine2L_positive2_2 p (by linarith) h1

def vertexAffine2L_row3 (p : ℚ) : ℚ := (769368/125)+(-12628248/625)*p^1+(-1428048/25)*p^2+272538*p^3+(-267792/1)*p^4+67350*p^5

private theorem vertexAffine2L_exact3 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[3] (vertexAffine2L_poly p).eval 32 = vertexAffine2L_row3 p := by
  have H := clearedMoment_forward_eval 4 3 32 vertexAffine2L_f vertexAffine2L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2L_poly,H]
  norm_num [vertexAffine2L_f,vertexAffine2L_Y,vertexAffine2L_row3,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2L_positive3_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2L_row3 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row3 p = (769368/125)*u^0*(1-u)^5+(16077138/625)*u^1*(1-u)^4+(23608827/625)*u^2*(1-u)^3+(495793821/20000)*u^3*(1-u)^2+(18324783/2500)*u^4*(1-u)^1+(259724811/320000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive3_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2L_row3 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row3 p = (259724811/320000)*u^0*(1-u)^5+(1550299941/640000)*u^1*(1-u)^4+(1580533719/640000)*u^2*(1-u)^3+(1385694837/1280000)*u^3*(1-u)^2+(1754857047/5120000)*u^4*(1-u)^1+(1240136673/10240000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive3_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2L_row3 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row3 p = (1240136673/10240000)*u^0*(1-u)^5+(2222913159/2560000)*u^1*(1-u)^4+(1019166027/320000)*u^2*(1-u)^3+(439082877/80000)*u^3*(1-u)^2+(170224329/40000)*u^4*(1-u)^1+(12068031/10000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_nonneg3 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[3] (vertexAffine2L_poly p).eval 32 := by
  rw [vertexAffine2L_exact3]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2L_positive3_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine2L_positive3_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine2L_positive3_2 p (by linarith) h1

def vertexAffine2L_row4 (p : ℚ) : ℚ := (94071/250)+(-807534/625)*p^1+(-81984/25)*p^2+16416*p^3+(-16272/1)*p^4+4080*p^5

private theorem vertexAffine2L_exact4 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[4] (vertexAffine2L_poly p).eval 32 = vertexAffine2L_row4 p := by
  have H := clearedMoment_forward_eval 4 4 32 vertexAffine2L_f vertexAffine2L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2L_poly,H]
  norm_num [vertexAffine2L_f,vertexAffine2L_Y,vertexAffine2L_row4,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2L_positive4_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2L_row4 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row4 p = (94071/250)*u^0*(1-u)^5+(974004/625)*u^1*(1-u)^4+(1416141/625)*u^2*(1-u)^3+(1832973/1250)*u^3*(1-u)^2+(4239231/10000)*u^4*(1-u)^1+(1809291/40000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive4_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2L_row4 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row4 p = (1809291/40000)*u^0*(1-u)^5+(10182441/80000)*u^1*(1-u)^4+(9004119/80000)*u^2*(1-u)^3+(5048937/160000)*u^3*(1-u)^2+(3641847/640000)*u^4*(1-u)^1+(6095733/1280000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive4_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2L_row4 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row4 p = (6095733/1280000)*u^0*(1-u)^5+(13418409/320000)*u^1*(1-u)^4+(7060977/40000)*u^2*(1-u)^3+(3211977/10000)*u^3*(1-u)^2+(1273179/5000)*u^4*(1-u)^1+(45573/625)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_nonneg4 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[4] (vertexAffine2L_poly p).eval 32 := by
  rw [vertexAffine2L_exact4]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2L_positive4_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine2L_positive4_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine2L_positive4_2 p (by linarith) h1

def vertexAffine2L_row5 (p : ℚ) : ℚ := (2787/250)+(-9987/250)*p^1+(-456/5)*p^2+480*p^3+(-480/1)*p^4+120*p^5

private theorem vertexAffine2L_exact5 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[5] (vertexAffine2L_poly p).eval 32 = vertexAffine2L_row5 p := by
  have H := clearedMoment_forward_eval 4 5 32 vertexAffine2L_f vertexAffine2L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2L_poly,H]
  norm_num [vertexAffine2L_f,vertexAffine2L_Y,vertexAffine2L_row5,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2L_positive5_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2L_row5 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row5 p = (2787/250)*u^0*(1-u)^5+(45753/1000)*u^1*(1-u)^4+(8229/125)*u^2*(1-u)^3+(20979/500)*u^3*(1-u)^2+(11817/1000)*u^4*(1-u)^1+(19251/16000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive5_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (5/16)) :
    0 ≤ vertexAffine2L_row5 p := by
  let u := (p-(1/4))/(1/16)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row5 p = (19251/16000)*u^0*(1-u)^5+(292203/64000)*u^1*(1-u)^4+(851319/128000)*u^2*(1-u)^3+(2359779/512000)*u^3*(1-u)^2+(6171903/4096000)*u^4*(1-u)^1+(3054447/16384000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive5_2 (p : ℚ) (h0 : (5/16) ≤ p) (h1 : p ≤ (11/32)) :
    0 ≤ vertexAffine2L_row5 p := by
  let u := (p-(5/16))/(1/32)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row5 p = (3054447/16384000)*u^0*(1-u)^5+(21129093/32768000)*u^1*(1-u)^4+(27080907/32768000)*u^2*(1-u)^3+(31108581/65536000)*u^3*(1-u)^2+(30628971/262144000)*u^4*(1-u)^1+(5362497/524288000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive5_3 (p : ℚ) (h0 : (11/32) ≤ p) (h1 : p ≤ (45/128)) :
    0 ≤ vertexAffine2L_row5 p := by
  let u := (p-(11/32))/(1/128)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row5 p = (5362497/524288000)*u^0*(1-u)^5+(72804483/2097152000)*u^1*(1-u)^4+(182167029/4194304000)*u^2*(1-u)^3+(407082579/16777216000)*u^3*(1-u)^2+(799101093/134217728000)*u^4*(1-u)^1+(340392711/536870912000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive5_4 (p : ℚ) (h0 : (45/128) ≤ p) (h1 : p ≤ (23/64)) :
    0 ≤ vertexAffine2L_row5 p := by
  let u := (p-(45/128))/(1/128)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row5 p = (340392711/536870912000)*u^0*(1-u)^5+(103761369/268435456000)*u^1*(1-u)^4+(133889499/67108864000)*u^2*(1-u)^3+(335011713/33554432000)*u^3*(1-u)^2+(414663507/33554432000)*u^4*(1-u)^1+(77450517/16777216000)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive5_5 (p : ℚ) (h0 : (23/64) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2L_row5 p := by
  let u := (p-(23/64))/(1/64)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row5 p = (77450517/16777216000)*u^0*(1-u)^5+(93386781/2097152000)*u^1*(1-u)^4+(20817249/131072000)*u^2*(1-u)^3+(4181877/16384000)*u^3*(1-u)^2+(774297/4096000)*u^4*(1-u)^1+(5397/102400)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_positive5_6 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2L_row5 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2L_row5 p = (5397/102400)*u^0*(1-u)^5+(110007/128000)*u^1*(1-u)^4+(73341/16000)*u^2*(1-u)^3+(35931/4000)*u^3*(1-u)^2+(3663/500)*u^4*(1-u)^1+(531/250)*u^5*(1-u)^0 := by dsimp [vertexAffine2L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2L_nonneg5 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[5] (vertexAffine2L_poly p).eval 32 := by
  rw [vertexAffine2L_exact5]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2L_positive5_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (5/16)
    · exact vertexAffine2L_positive5_1 p (by linarith) h_1
    · have hL_1 : (5/16) ≤ p := by linarith
      by_cases h_2 : p ≤ (11/32)
      · exact vertexAffine2L_positive5_2 p (by linarith) h_2
      · have hL_2 : (11/32) ≤ p := by linarith
        by_cases h_3 : p ≤ (45/128)
        · exact vertexAffine2L_positive5_3 p (by linarith) h_3
        · have hL_3 : (45/128) ≤ p := by linarith
          by_cases h_4 : p ≤ (23/64)
          · exact vertexAffine2L_positive5_4 p (by linarith) h_4
          · have hL_4 : (23/64) ≤ p := by linarith
            by_cases h_5 : p ≤ (3/8)
            · exact vertexAffine2L_positive5_5 p (by linarith) h_5
            · have hL_5 : (3/8) ≤ p := by linarith
              exact vertexAffine2L_positive5_6 p (by linarith) h1

theorem vertexAffine2L_high (p : ℚ) (hp0 : 0 ≤ p) (hp : p ≤ 1/2) (n : ℕ) (hn : 32 ≤ n) :
    0 ≤ (vertexAffine2L_poly p).eval (n : ℚ) := by
  apply polynomial_eval_nonneg_of_forward (d:=5) (n₀:=32) (by exact natDegree_clearedMomentPoly _ _ _ _ _) hn
  intro s hs
  interval_cases s
  · exact vertexAffine2L_nonneg0 p hp0 hp
  · exact vertexAffine2L_nonneg1 p hp0 hp
  · exact vertexAffine2L_nonneg2 p hp0 hp
  · exact vertexAffine2L_nonneg3 p hp0 hp
  · exact vertexAffine2L_nonneg4 p hp0 hp
  · exact vertexAffine2L_nonneg5 p hp0 hp

#print axioms vertexAffine2L_high

end HTTrees.ForestAnalytic
