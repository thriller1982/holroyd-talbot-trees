module

public import HTTrees.ClearedMomentForward

@[expose] public section

namespace HTTrees.ForestAnalytic

open scoped Polynomial

def vertexAffine2R_f : ℕ → ℚ
  | 0 => (59/400)
  | 1 => (-6/25)
  | 2 => (-2/1)
  | 3 => 5
  | 4 => (-2/1)
  | _ => 0

def vertexAffine2R_Y : ℕ → ℚ
  | 0 => 35/100
  | _ => 0

noncomputable def vertexAffine2R_poly (p : ℚ) : ℚ[X] := clearedMomentPoly 4 vertexAffine2R_f vertexAffine2R_Y 0 p

def vertexAffine2R_row0 (p : ℚ) : ℚ := (21878064/5)+(-8610688/1)*p^1+(-337270784/5)*p^2+236617728*p^3+(-231735296/1)*p^4+67108864*p^5

private theorem vertexAffine2R_exact0 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[0] (vertexAffine2R_poly p).eval 32 = vertexAffine2R_row0 p := by
  have H := clearedMoment_forward_eval 4 0 32 vertexAffine2R_f vertexAffine2R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2R_poly,H]
  norm_num [vertexAffine2R_f,vertexAffine2R_Y,vertexAffine2R_row0,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2R_positive0_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2R_row0 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row0 p = (21878064/5)*u^0*(1-u)^5+19725392*u^1*(1-u)^4+(154647776/5)*u^2*(1-u)^3+(109447968/5)*u^3*(1-u)^2+(35544048/5)*u^4*(1-u)^1+864528*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive0_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2R_row0 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row0 p = 864528*u^0*(1-u)^5+(14647776/5)*u^1*(1-u)^4+(17989248/5)*u^2*(1-u)^3+(9764768/5)*u^3*(1-u)^2+(2359216/5)*u^4*(1-u)^1+53760*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive0_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2R_row0 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row0 p = 53760*u^0*(1-u)^5+(328784/5)*u^1*(1-u)^4+328608*u^2*(1-u)^3+(5482176/5)*u^3*(1-u)^2+(5877088/5)*u^4*(1-u)^1+(1988208/5)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_nonneg0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[0] (vertexAffine2R_poly p).eval 32 := by
  rw [vertexAffine2R_exact0]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2R_positive0_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine2R_positive0_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine2R_positive0_2 p (by linarith) h1

def vertexAffine2R_row1 (p : ℚ) : ℚ := (3741948/5)+(-1582352/1)*p^1+(-54690808/5)*p^2+39306558*p^3+(-38654692/1)*p^4+11161922*p^5

private theorem vertexAffine2R_exact1 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[1] (vertexAffine2R_poly p).eval 32 = vertexAffine2R_row1 p := by
  have H := clearedMoment_forward_eval 4 1 32 vertexAffine2R_f vertexAffine2R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2R_poly,H]
  norm_num [vertexAffine2R_f,vertexAffine2R_Y,vertexAffine2R_row1,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2R_positive1_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2R_row1 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row1 p = (3741948/5)*u^0*(1-u)^5+3346360*u^1*(1-u)^4+(52179089/10)*u^2*(1-u)^3+(587780427/160)*u^3*(1-u)^2+(379528239/320)*u^4*(1-u)^1+(73337289/512)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive1_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2R_row1 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row1 p = (73337289/512)*u^0*(1-u)^5+(2464070763/5120)*u^1*(1-u)^4+(2985777969/5120)*u^2*(1-u)^3+(3165837803/10240)*u^3*(1-u)^2+(2936357089/40960)*u^4*(1-u)^1+(131039619/16384)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive1_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2R_row1 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row1 p = (131039619/16384)*u^0*(1-u)^5+(169816693/20480)*u^1*(1-u)^4+(28455705/512)*u^2*(1-u)^3+(122331831/640)*u^3*(1-u)^2+(65409239/320)*u^4*(1-u)^1+(5510781/80)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_nonneg1 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[1] (vertexAffine2R_poly p).eval 32 := by
  rw [vertexAffine2R_exact1]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2R_positive1_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine2R_positive1_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine2R_positive1_2 p (by linarith) h1

def vertexAffine2R_row2 (p : ℚ) : ℚ := (2474544/25)+(-1114816/5)*p^1+(-34329104/25)*p^2+5057452*p^3+(-4994280/1)*p^4+1438140*p^5

private theorem vertexAffine2R_exact2 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[2] (vertexAffine2R_poly p).eval 32 = vertexAffine2R_row2 p := by
  have H := clearedMoment_forward_eval 4 2 32 vertexAffine2R_f vertexAffine2R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2R_poly,H]
  norm_num [vertexAffine2R_f,vertexAffine2R_Y,vertexAffine2R_row2,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2R_positive2_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2R_row2 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row2 p = (2474544/25)*u^0*(1-u)^5+439168*u^1*(1-u)^4+(17025791/25)*u^2*(1-u)^3+(190770883/400)*u^3*(1-u)^2+(122411031/800)*u^4*(1-u)^1+(23470611/1280)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive2_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2R_row2 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row2 p = (23470611/1280)*u^0*(1-u)^5+(781007577/12800)*u^1*(1-u)^4+(931325051/12800)*u^2*(1-u)^3+(958082057/25600)*u^3*(1-u)^2+(836938171/102400)*u^4*(1-u)^1+(35717121/40960)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive2_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2R_row2 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row2 p = (35717121/40960)*u^0*(1-u)^5+(27994927/51200)*u^1*(1-u)^4+(8856687/1280)*u^2*(1-u)^3+(40629329/1600)*u^3*(1-u)^2+(21835941/800)*u^4*(1-u)^1+(1837999/200)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_nonneg2 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[2] (vertexAffine2R_poly p).eval 32 := by
  rw [vertexAffine2R_exact2]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2R_positive2_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine2R_positive2_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine2R_positive2_2 p (by linarith) h1

def vertexAffine2R_row3 (p : ℚ) : ℚ := (237528/25)+(-113232/5)*p^1+(-3130998/25)*p^2+472992*p^3+(-469038/1)*p^4+134700*p^5

private theorem vertexAffine2R_exact3 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[3] (vertexAffine2R_poly p).eval 32 = vertexAffine2R_row3 p := by
  have H := clearedMoment_forward_eval 4 3 32 vertexAffine2R_f vertexAffine2R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2R_poly,H]
  norm_num [vertexAffine2R_f,vertexAffine2R_Y,vertexAffine2R_row3,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2R_positive3_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2R_row3 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row3 p = (237528/25)*u^0*(1-u)^5+41844*u^1*(1-u)^4+(12907461/200)*u^2*(1-u)^3+(8989923/200)*u^3*(1-u)^2+(45841713/3200)*u^4*(1-u)^1+(2178417/1280)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive3_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2R_row3 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row3 p = (2178417/1280)*u^0*(1-u)^5+(71697849/12800)*u^1*(1-u)^4+(83882037/12800)*u^2*(1-u)^3+(83008509/25600)*u^3*(1-u)^2+(66346977/102400)*u^4*(1-u)^1+(2592297/40960)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive3_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (7/16)) :
    0 ≤ vertexAffine2R_row3 p := by
  let u := (p-(3/8))/(1/16)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row3 p = (2592297/40960)*u^0*(1-u)^5+(61728321/409600)*u^1*(1-u)^4+(119137137/409600)*u^2*(1-u)^3+(96862749/163840)*u^3*(1-u)^2+(1942782369/3276800)*u^4*(1-u)^1+(1345205229/6553600)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive3_3 (p : ℚ) (h0 : (7/16) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2R_row3 p := by
  let u := (p-(7/16))/(1/16)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row3 p = (1345205229/6553600)*u^0*(1-u)^5+(9342273/6400)*u^1*(1-u)^4+(207798447/51200)*u^2*(1-u)^3+(8716731/1600)*u^3*(1-u)^2+(5648277/1600)*u^4*(1-u)^1+(22161/25)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_nonneg3 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[3] (vertexAffine2R_poly p).eval 32 := by
  rw [vertexAffine2R_exact3]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2R_positive3_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine2R_positive3_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      by_cases h_2 : p ≤ (7/16)
      · exact vertexAffine2R_positive3_2 p (by linarith) h_2
      · have hL_2 : (7/16) ≤ p := by linarith
        exact vertexAffine2R_positive3_3 p (by linarith) h1

def vertexAffine2R_row4 (p : ℚ) : ℚ := (14724/25)+(-7386/5)*p^1+(-184584/25)*p^2+28608*p^3+(-28488/1)*p^4+8160*p^5

private theorem vertexAffine2R_exact4 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[4] (vertexAffine2R_poly p).eval 32 = vertexAffine2R_row4 p := by
  have H := clearedMoment_forward_eval 4 4 32 vertexAffine2R_f vertexAffine2R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2R_poly,H]
  norm_num [vertexAffine2R_f,vertexAffine2R_Y,vertexAffine2R_row4,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2R_positive4_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2R_row4 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row4 p = (14724/25)*u^0*(1-u)^5+(5151/2)*u^1*(1-u)^4+(197547/50)*u^2*(1-u)^3+(136821/50)*u^3*(1-u)^2+(692751/800)*u^4*(1-u)^1+(8151/80)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive4_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2R_row4 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row4 p = (8151/80)*u^0*(1-u)^5+(529899/1600)*u^1*(1-u)^4+(151503/400)*u^2*(1-u)^3+(570309/3200)*u^3*(1-u)^2+(198501/6400)*u^4*(1-u)^1+(12807/5120)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive4_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (7/16)) :
    0 ≤ vertexAffine2R_row4 p := by
  let u := (p-(3/8))/(1/16)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row4 p = (12807/5120)*u^0*(1-u)^5+(166521/51200)*u^1*(1-u)^4+(398787/51200)*u^2*(1-u)^3+(577929/20480)*u^3*(1-u)^2+(13669719/409600)*u^4*(1-u)^1+(9994029/819200)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive4_3 (p : ℚ) (h0 : (7/16) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2R_row4 p := by
  let u := (p-(7/16))/(1/16)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row4 p = (9994029/819200)*u^0*(1-u)^5+(18150213/204800)*u^1*(1-u)^4+(797511/3200)*u^2*(1-u)^3+(538473/1600)*u^3*(1-u)^2+(5469/25)*u^4*(1-u)^1+(2751/50)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_nonneg4 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[4] (vertexAffine2R_poly p).eval 32 := by
  rw [vertexAffine2R_exact4]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2R_positive4_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine2R_positive4_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      by_cases h_2 : p ≤ (7/16)
      · exact vertexAffine2R_positive4_2 p (by linarith) h_2
      · have hL_2 : (7/16) ≤ p := by linarith
        exact vertexAffine2R_positive4_3 p (by linarith) h1

def vertexAffine2R_row5 (p : ℚ) : ℚ := (177/10)+(-93/2)*p^1+(-1056/5)*p^2+840*p^3+(-840/1)*p^4+240*p^5

private theorem vertexAffine2R_exact5 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[5] (vertexAffine2R_poly p).eval 32 = vertexAffine2R_row5 p := by
  have H := clearedMoment_forward_eval 4 5 32 vertexAffine2R_f vertexAffine2R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine2R_poly,H]
  norm_num [vertexAffine2R_f,vertexAffine2R_Y,vertexAffine2R_row5,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine2R_positive5_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine2R_row5 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row5 p = (177/10)*u^0*(1-u)^5+(615/8)*u^1*(1-u)^4+(1173/10)*u^2*(1-u)^3+(3231/40)*u^3*(1-u)^2+(4059/160)*u^4*(1-u)^1+(189/64)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive5_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine2R_row5 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row5 p = (189/64)*u^0*(1-u)^5+(6057/640)*u^1*(1-u)^4+(6741/640)*u^2*(1-u)^3+(5937/1280)*u^3*(1-u)^2+(3261/5120)*u^4*(1-u)^1+(57/2048)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive5_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (25/64)) :
    0 ≤ vertexAffine2R_row5 p := by
  let u := (p-(3/8))/(1/64)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row5 p = (57/2048)*u^0*(1-u)^5+(6303/81920)*u^1*(1-u)^4+(21777/327680)*u^2*(1-u)^3+(41247/2621440)*u^3*(1-u)^2+(5661/8388608)*u^4*(1-u)^1+(768339/335544320)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive5_3 (p : ℚ) (h0 : (25/64) ≤ p) (h1 : p ≤ (13/32)) :
    0 ≤ vertexAffine2R_row5 p := by
  let u := (p-(25/64))/(1/64)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row5 p = (768339/335544320)*u^0*(1-u)^5+(745695/33554432)*u^1*(1-u)^4+(4275207/41943040)*u^2*(1-u)^3+(4088163/20971520)*u^3*(1-u)^2+(3387183/20971520)*u^4*(1-u)^1+(101859/2097152)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive5_4 (p : ℚ) (h0 : (13/32) ≤ p) (h1 : p ≤ (7/16)) :
    0 ≤ vertexAffine2R_row5 p := by
  let u := (p-(13/32))/(1/32)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row5 p = (101859/2097152)*u^0*(1-u)^5+(2126121/5242880)*u^1*(1-u)^4+(334167/262144)*u^2*(1-u)^3+(1227393/655360)*u^3*(1-u)^2+(852219/655360)*u^4*(1-u)^1+(113157/327680)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_positive5_5 (p : ℚ) (h0 : (7/16) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine2R_row5 p := by
  let u := (p-(7/16))/(1/16)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine2R_row5 p = (113157/327680)*u^0*(1-u)^5+(52821/20480)*u^1*(1-u)^4+(9423/1280)*u^2*(1-u)^3+(3207/320)*u^3*(1-u)^2+(1047/160)*u^4*(1-u)^1+(33/20)*u^5*(1-u)^0 := by dsimp [vertexAffine2R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine2R_nonneg5 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[5] (vertexAffine2R_poly p).eval 32 := by
  rw [vertexAffine2R_exact5]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine2R_positive5_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine2R_positive5_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      by_cases h_2 : p ≤ (25/64)
      · exact vertexAffine2R_positive5_2 p (by linarith) h_2
      · have hL_2 : (25/64) ≤ p := by linarith
        by_cases h_3 : p ≤ (13/32)
        · exact vertexAffine2R_positive5_3 p (by linarith) h_3
        · have hL_3 : (13/32) ≤ p := by linarith
          by_cases h_4 : p ≤ (7/16)
          · exact vertexAffine2R_positive5_4 p (by linarith) h_4
          · have hL_4 : (7/16) ≤ p := by linarith
            exact vertexAffine2R_positive5_5 p (by linarith) h1

theorem vertexAffine2R_high (p : ℚ) (hp0 : 0 ≤ p) (hp : p ≤ 1/2) (n : ℕ) (hn : 32 ≤ n) :
    0 ≤ (vertexAffine2R_poly p).eval (n : ℚ) := by
  apply polynomial_eval_nonneg_of_forward (d:=5) (n₀:=32) (by exact natDegree_clearedMomentPoly _ _ _ _ _) hn
  intro s hs
  interval_cases s
  · exact vertexAffine2R_nonneg0 p hp0 hp
  · exact vertexAffine2R_nonneg1 p hp0 hp
  · exact vertexAffine2R_nonneg2 p hp0 hp
  · exact vertexAffine2R_nonneg3 p hp0 hp
  · exact vertexAffine2R_nonneg4 p hp0 hp
  · exact vertexAffine2R_nonneg5 p hp0 hp

#print axioms vertexAffine2R_high

end HTTrees.ForestAnalytic
