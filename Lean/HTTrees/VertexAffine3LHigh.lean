module

public import HTTrees.ClearedMomentForward

@[expose] public section

namespace HTTrees.ForestAnalytic

open scoped Polynomial

def vertexAffine3L_f : ℕ → ℚ
  | 0 => (883/10000)
  | 1 => (-7/50)
  | 2 => (-1/1)
  | 3 => 1
  | 4 => 4
  | 5 => (-4/1)
  | 6 => 1
  | _ => 0

def vertexAffine3L_Y : ℕ → ℚ
  | 0 => 35/100
  | _ => 0

noncomputable def vertexAffine3L_poly (p : ℚ) : ℚ[X] := clearedMomentPoly 6 vertexAffine3L_f vertexAffine3L_Y 1 p

def vertexAffine3L_row0 (p : ℚ) : ℚ := (266194806192/125)+(-517388899968/125)*p^1+(-104532424704/5)*p^2+22188163072*p^3+145187930112*p^4+(-276756955136/1)*p^5+167503724544*p^6+(-34359738368/1)*p^7

private theorem vertexAffine3L_exact0 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[0] (vertexAffine3L_poly p).eval 32 = vertexAffine3L_row0 p := by
  have H := clearedMoment_forward_eval 6 0 32 vertexAffine3L_f vertexAffine3L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3L_poly,H]
  norm_num [vertexAffine3L_f,vertexAffine3L_Y,vertexAffine3L_row0,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3L_positive0_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3L_row0 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row0 p = (266194806192/125)*u^0*(1-u)^7+(1734016418352/125)*u^1*(1-u)^6+(930135133296/25)*u^2*(1-u)^5+(1320657305968/25)*u^3*(1-u)^4+(1068158429776/25)*u^4*(1-u)^3+(2455474779152/125)*u^5*(1-u)^2+(594187573392/125)*u^6*(1-u)^1+(2352412944/5)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive0_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3L_row0 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row0 p = (2352412944/5)*u^0*(1-u)^7+(320414611104/125)*u^1*(1-u)^6+(718812404624/125)*u^2*(1-u)^5+(171294073312/25)*u^3*(1-u)^4+(117156108016/25)*u^4*(1-u)^3+(47034356832/25)*u^5*(1-u)^2+(55687992624/125)*u^6*(1-u)^1+(7032451104/125)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive0_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3L_row0 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row0 p = (7032451104/125)*u^0*(1-u)^7+(42766322832/125)*u^1*(1-u)^6+(157641765408/125)*u^2*(1-u)^5+(15749762128/5)*u^3*(1-u)^4+(121038242144/25)*u^4*(1-u)^3+(535708477744/125)*u^5*(1-u)^2+(250018352352/125)*u^6*(1-u)^1+(47662877808/125)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_nonneg0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[0] (vertexAffine3L_poly p).eval 32 := by
  rw [vertexAffine3L_exact0]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3L_positive0_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3L_positive0_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3L_positive0_2 p (by linarith) h1

def vertexAffine3L_row1 (p : ℚ) : ℚ := (67956244272/125)+(-5517475632/5)*p^1+(-5386504428/1)*p^2+6969537500*p^3+33500716563*p^4+(-66499576867/1)*p^5+40422618465*p^6+(-8258704609/1)*p^7

private theorem vertexAffine3L_exact1 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[1] (vertexAffine3L_poly p).eval 32 = vertexAffine3L_row1 p := by
  have H := clearedMoment_forward_eval 6 1 32 vertexAffine3L_f vertexAffine3L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3L_poly,H]
  norm_num [vertexAffine3L_f,vertexAffine3L_Y,vertexAffine3L_row1,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3L_positive1_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3L_row1 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row1 p = (67956244272/125)*u^0*(1-u)^7+(441209487204/125)*u^1*(1-u)^6+(4712374910673/500)*u^2*(1-u)^5+(5326103224739/400)*u^3*(1-u)^4+(68545060892699/6400)*u^4*(1-u)^3+(626306139649213/128000)*u^5*(1-u)^2+(601699220030709/512000)*u^6*(1-u)^1+(236143784578023/2048000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive1_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3L_row1 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row1 p = (236143784578023/2048000)*u^0*(1-u)^7+(2552222596015647/4096000)*u^1*(1-u)^6+(11329729677422707/8192000)*u^2*(1-u)^5+(5323470327959263/3276800)*u^3*(1-u)^4+(7146953957986001/6553600)*u^4*(1-u)^3+(28092343373023581/65536000)*u^5*(1-u)^2+(13176322179349329/131072000)*u^6*(1-u)^1+(3418278569739369/262144000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive1_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3L_row1 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row1 p = (3418278569739369/262144000)*u^0*(1-u)^7+(5375813904413127/65536000)*u^1*(1-u)^6+(5204565065363589/16384000)*u^2*(1-u)^5+(668046608145647/819200)*u^3*(1-u)^4+(258937657052543/204800)*u^4*(1-u)^3+(286754922090901/256000)*u^5*(1-u)^2+(33398012156823/64000)*u^6*(1-u)^1+(1587740213241/16000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_nonneg1 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[1] (vertexAffine3L_poly p).eval 32 := by
  rw [vertexAffine3L_exact1]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3L_positive1_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3L_positive1_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3L_positive1_2 p (by linarith) h1

def vertexAffine3L_row2 (p : ℚ) : ℚ := (14335504344/125)+(-30367448424/125)*p^1+(-5707199752/5)*p^2+1713513312*p^3+6395116282*p^4+(-13247688570/1)*p^5+8088571582*p^6+(-1646202558/1)*p^7

private theorem vertexAffine3L_exact2 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[2] (vertexAffine3L_poly p).eval 32 = vertexAffine3L_row2 p := by
  have H := clearedMoment_forward_eval 6 2 32 vertexAffine3L_f vertexAffine3L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3L_poly,H]
  norm_num [vertexAffine3L_f,vertexAffine3L_Y,vertexAffine3L_row2,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3L_positive2_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3L_row2 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row2 p = (14335504344/125)*u^0*(1-u)^7+(92756668302/125)*u^1*(1-u)^6+(493153837951/250)*u^2*(1-u)^5+(13864957123/5)*u^3*(1-u)^4+(7097340209077/3200)*u^4*(1-u)^3+(64421680264483/64000)*u^5*(1-u)^2+(61393045961931/256000)*u^6*(1-u)^1+(23860005173721/1024000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive2_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3L_row2 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row2 p = (23860005173721/1024000)*u^0*(1-u)^7+(255487924800417/2048000)*u^1*(1-u)^6+(223997710561193/819200)*u^2*(1-u)^5+(517102893258977/1638400)*u^3*(1-u)^4+(677422357303663/3276800)*u^4*(1-u)^3+(2582953805095907/32768000)*u^5*(1-u)^2+(1189553652252399/65536000)*u^6*(1-u)^1+(63667838538027/26214400)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive2_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3L_row2 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row2 p = (63667838538027/26214400)*u^0*(1-u)^7+(519410348289273/32768000)*u^1*(1-u)^6+(532688734518587/8192000)*u^2*(1-u)^5+(70655604983249/409600)*u^3*(1-u)^4+(27717550878593/102400)*u^4*(1-u)^3+(6157752753967/25600)*u^5*(1-u)^2+(3584820824937/32000)*u^6*(1-u)^1+(170167126023/8000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_nonneg2 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[2] (vertexAffine3L_poly p).eval 32 := by
  rw [vertexAffine3L_exact2]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3L_positive2_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3L_positive2_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3L_positive2_2 p (by linarith) h1

def vertexAffine3L_row3 (p : ℚ) : ℚ := (486515736/25)+(-1074639312/25)*p^1+(-193837044/1)*p^2+327454242*p^3+982799478*p^4+(-2129545428/1)*p^5+1306127190*p^6+(-264837006/1)*p^7

private theorem vertexAffine3L_exact3 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[3] (vertexAffine3L_poly p).eval 32 = vertexAffine3L_row3 p := by
  have H := clearedMoment_forward_eval 6 3 32 vertexAffine3L_f vertexAffine3L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3L_poly,H]
  norm_num [vertexAffine3L_f,vertexAffine3L_Y,vertexAffine3L_row3,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3L_positive3_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3L_row3 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row3 p = (486515736/25)*u^0*(1-u)^7+(3136950324/25)*u^1*(1-u)^6+(33208004427/100)*u^2*(1-u)^5+(74314964781/160)*u^3*(1-u)^4+(47276923659/128)*u^4*(1-u)^3+(1065379528341/6400)*u^5*(1-u)^2+(2012910229107/51200)*u^6*(1-u)^1+(773741403261/204800)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive3_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3L_row3 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row3 p = (773741403261/204800)*u^0*(1-u)^7+(8196928552053/409600)*u^1*(1-u)^6+(35399733627537/819200)*u^2*(1-u)^5+(15990639622629/327680)*u^3*(1-u)^4+(4054801826511/131072)*u^4*(1-u)^3+(73909989320127/6553600)*u^5*(1-u)^2+(32939325199611/13107200)*u^6*(1-u)^1+(9171526515219/26214400)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive3_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3L_row3 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row3 p = (9171526515219/26214400)*u^0*(1-u)^7+(15630680203461/6553600)*u^1*(1-u)^6+(3443804747103/327680)*u^2*(1-u)^5+(2377336274409/81920)*u^3*(1-u)^4+(947372908797/20480)*u^4*(1-u)^3+(1057864336311/25600)*u^5*(1-u)^2+(123305531169/6400)*u^6*(1-u)^1+(1169994699/320)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_nonneg3 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[3] (vertexAffine3L_poly p).eval 32 := by
  rw [vertexAffine3L_exact3]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3L_positive3_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3L_positive3_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3L_positive3_2 p (by linarith) h1

def vertexAffine3L_row4 (p : ℚ) : ℚ := (319135824/125)+(-734331312/125)*p^1+(-126859056/5)*p^2+47262984*p^3+116820480*p^4+(-265437000/1)*p^5+163554480*p^6+(-33043920/1)*p^7

private theorem vertexAffine3L_exact4 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[4] (vertexAffine3L_poly p).eval 32 = vertexAffine3L_row4 p := by
  have H := clearedMoment_forward_eval 6 4 32 vertexAffine3L_f vertexAffine3L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3L_poly,H]
  norm_num [vertexAffine3L_f,vertexAffine3L_Y,vertexAffine3L_row4,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3L_positive4_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3L_row4 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row4 p = (319135824/125)*u^0*(1-u)^7+(410073588/25)*u^1*(1-u)^6+(5402138061/125)*u^2*(1-u)^5+(12027576897/200)*u^3*(1-u)^4+(2376883137/50)*u^4*(1-u)^3+(340290816027/16000)*u^5*(1-u)^2+(6368466627/1280)*u^6*(1-u)^1+(60441283179/128000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive4_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3L_row4 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row4 p = (60441283179/128000)*u^0*(1-u)^7+(632420284059/256000)*u^1*(1-u)^6+(2682489120447/512000)*u^2*(1-u)^5+(235711609287/40960)*u^3*(1-u)^4+(1428605347869/409600)*u^4*(1-u)^3+(4858064193633/4096000)*u^5*(1-u)^2+(2036397359493/8192000)*u^6*(1-u)^1+(601087910229/16384000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive4_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3L_row4 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row4 p = (601087910229/16384000)*u^0*(1-u)^7+(217121801211/819200)*u^1*(1-u)^6+(1315631537871/1024000)*u^2*(1-u)^5+(190985267361/51200)*u^3*(1-u)^4+(77643185991/12800)*u^4*(1-u)^3+(87351524961/16000)*u^5*(1-u)^2+(2041431141/800)*u^6*(1-u)^1+(484438419/1000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_nonneg4 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[4] (vertexAffine3L_poly p).eval 32 := by
  rw [vertexAffine3L_exact4]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3L_positive4_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3L_positive4_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3L_positive4_2 p (by linarith) h1

def vertexAffine3L_row5 (p : ℚ) : ℚ := (30380112/125)+(-72747408/125)*p^1+(-12018744/5)*p^2+4867680*p^3+10075920*p^4+(-24073560/1)*p^5+14903040*p^6+(-3000480/1)*p^7

private theorem vertexAffine3L_exact5 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[5] (vertexAffine3L_poly p).eval 32 = vertexAffine3L_row5 p := by
  have H := clearedMoment_forward_eval 6 5 32 vertexAffine3L_f vertexAffine3L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3L_poly,H]
  norm_num [vertexAffine3L_f,vertexAffine3L_Y,vertexAffine3L_row5,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3L_positive5_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3L_row5 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row5 p = (30380112/125)*u^0*(1-u)^7+(194473932/125)*u^1*(1-u)^6+(204032781/50)*u^2*(1-u)^5+(141222378/25)*u^3*(1-u)^4+(1775112441/400)*u^4*(1-u)^3+(31520102841/16000)*u^5*(1-u)^2+(3648582633/8000)*u^6*(1-u)^1+(546231159/12800)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive5_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3L_row5 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row5 p = (546231159/12800)*u^0*(1-u)^7+(28165610631/128000)*u^1*(1-u)^6+(116872957467/256000)*u^2*(1-u)^5+(49532232507/102400)*u^3*(1-u)^4+(56300025597/204800)*u^4*(1-u)^3+(34041207321/409600)*u^5*(1-u)^2+(62533474977/4096000)*u^6*(1-u)^1+(20577006549/8192000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive5_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3L_row5 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row5 p = (20577006549/8192000)*u^0*(1-u)^7+(40752785433/2048000)*u^1*(1-u)^6+(14195145267/128000)*u^2*(1-u)^5+(879307899/2560)*u^3*(1-u)^4+(3665584329/6400)*u^4*(1-u)^3+(4165160661/8000)*u^5*(1-u)^2+(244305081/1000)*u^6*(1-u)^1+(5804883/125)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_nonneg5 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[5] (vertexAffine3L_poly p).eval 32 := by
  rw [vertexAffine3L_exact5]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3L_positive5_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3L_positive5_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3L_positive5_2 p (by linarith) h1

def vertexAffine3L_row6 (p : ℚ) : ℚ := (1867257/125)+(-929682/25)*p^1+(-146736/1)*p^2+319680*p^3+560880*p^4+(-1413360/1)*p^5+879120*p^6+(-176400/1)*p^7

private theorem vertexAffine3L_exact6 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[6] (vertexAffine3L_poly p).eval 32 = vertexAffine3L_row6 p := by
  have H := clearedMoment_forward_eval 6 6 32 vertexAffine3L_f vertexAffine3L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3L_poly,H]
  norm_num [vertexAffine3L_f,vertexAffine3L_Y,vertexAffine3L_row6,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3L_positive6_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3L_row6 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row6 p = (1867257/125)*u^0*(1-u)^7+(23817393/250)*u^1*(1-u)^6+(31093407/125)*u^2*(1-u)^5+(17125983/50)*u^3*(1-u)^4+(106942599/400)*u^4*(1-u)^3+(941595633/8000)*u^5*(1-u)^2+(861998229/32000)*u^6*(1-u)^1+(317414583/128000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive6_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3L_row6 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row6 p = (317414583/128000)*u^0*(1-u)^7+(3217713327/256000)*u^1*(1-u)^6+(12993013827/512000)*u^2*(1-u)^5+(5247811503/204800)*u^3*(1-u)^4+(5406963201/409600)*u^4*(1-u)^3+(12923247501/4096000)*u^5*(1-u)^2+(3100983489/8192000)*u^6*(1-u)^1+(1433062809/16384000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive6_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3L_row6 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row6 p = (1433062809/16384000)*u^0*(1-u)^7+(3465228087/4096000)*u^1*(1-u)^6+(6102916389/1024000)*u^2*(1-u)^5+(1030596687/51200)*u^3*(1-u)^4+(443372463/12800)*u^4*(1-u)^3+(510228261/16000)*u^5*(1-u)^2+(60177663/4000)*u^6*(1-u)^1+(2866041/1000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_nonneg6 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[6] (vertexAffine3L_poly p).eval 32 := by
  rw [vertexAffine3L_exact6]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3L_positive6_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3L_positive6_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3L_positive6_2 p (by linarith) h1

def vertexAffine3L_row7 (p : ℚ) : ℚ := (55629/125)+(-143829/125)*p^1+(-21672/5)*p^2+10080*p^3+15120*p^4+(-40320/1)*p^5+25200*p^6+(-5040/1)*p^7

private theorem vertexAffine3L_exact7 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[7] (vertexAffine3L_poly p).eval 32 = vertexAffine3L_row7 p := by
  have H := clearedMoment_forward_eval 6 7 32 vertexAffine3L_f vertexAffine3L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3L_poly,H]
  norm_num [vertexAffine3L_f,vertexAffine3L_Y,vertexAffine3L_row7,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3L_positive7_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3L_row7 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row7 p = (55629/125)*u^0*(1-u)^7+(1413783/500)*u^1*(1-u)^6+(918603/125)*u^2*(1-u)^5+(40257/4)*u^3*(1-u)^4+(3121209/400)*u^4*(1-u)^3+(6809229/2000)*u^5*(1-u)^2+(24619707/32000)*u^6*(1-u)^1+(8896797/128000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive7_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (5/16)) :
    0 ≤ vertexAffine3L_row7 p := by
  let u := (p-(1/4))/(1/16)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row7 p = (8896797/128000)*u^0*(1-u)^7+(212909067/512000)*u^1*(1-u)^6+(2152244241/2048000)*u^2*(1-u)^5+(2377981179/1638400)*u^3*(1-u)^4+(1547220591/1310720)*u^4*(1-u)^3+(73916289153/131072000)*u^5*(1-u)^2+(76633740603/524288000)*u^6*(1-u)^1+(33199019469/2097152000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive7_2 (p : ℚ) (h0 : (5/16) ≤ p) (h1 : p ≤ (11/32)) :
    0 ≤ vertexAffine3L_row7 p := by
  let u := (p-(5/16))/(1/32)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row7 p = (33199019469/2097152000)*u^0*(1-u)^7+(390644446437/4194304000)*u^1*(1-u)^6+(1939645982673/8388608000)*u^2*(1-u)^5+(1051041984741/3355443200)*u^3*(1-u)^4+(66935819475/268435456)*u^4*(1-u)^3+(7803572177583/67108864000)*u^5*(1-u)^2+(3936173208219/134217728000)*u^6*(1-u)^1+(827419728051/268435456000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive7_3 (p : ℚ) (h0 : (11/32) ≤ p) (h1 : p ≤ (23/64)) :
    0 ≤ vertexAffine3L_row7 p := by
  let u := (p-(11/32))/(1/64)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row7 p = (827419728051/268435456000)*u^0*(1-u)^7+(9503467872633/536870912000)*u^1*(1-u)^6+(45894381816087/1073741824000)*u^2*(1-u)^5+(24084677593809/429496729600)*u^3*(1-u)^4+(7392294926289/171798691840)*u^4*(1-u)^3+(165427233979707/8589934592000)*u^5*(1-u)^2+(80000124401421/17179869184000)*u^6*(1-u)^1+(16284090054519/34359738368000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive7_4 (p : ℚ) (h0 : (23/64) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3L_row7 p := by
  let u := (p-(23/64))/(1/64)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row7 p = (16284090054519/34359738368000)*u^0*(1-u)^7+(8497126495053/4294967296000)*u^1*(1-u)^6+(342404733951/107374182400)*u^2*(1-u)^5+(38344008213/13421772800)*u^3*(1-u)^4+(4224139857/1677721600)*u^4*(1-u)^3+(2703035223/1048576000)*u^5*(1-u)^2+(214704441/131072000)*u^6*(1-u)^1+(1329111/3276800)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_positive7_5 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3L_row7 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3L_row7 p = (1329111/3276800)*u^0*(1-u)^7+(50991381/4096000)*u^1*(1-u)^6+(150817779/1024000)*u^2*(1-u)^5+(28785393/51200)*u^3*(1-u)^4+(12886461/12800)*u^4*(1-u)^3+(3013227/3200)*u^5*(1-u)^2+(1789389/4000)*u^6*(1-u)^1+(85491/1000)*u^7*(1-u)^0 := by dsimp [vertexAffine3L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3L_nonneg7 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[7] (vertexAffine3L_poly p).eval 32 := by
  rw [vertexAffine3L_exact7]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3L_positive7_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (5/16)
    · exact vertexAffine3L_positive7_1 p (by linarith) h_1
    · have hL_1 : (5/16) ≤ p := by linarith
      by_cases h_2 : p ≤ (11/32)
      · exact vertexAffine3L_positive7_2 p (by linarith) h_2
      · have hL_2 : (11/32) ≤ p := by linarith
        by_cases h_3 : p ≤ (23/64)
        · exact vertexAffine3L_positive7_3 p (by linarith) h_3
        · have hL_3 : (23/64) ≤ p := by linarith
          by_cases h_4 : p ≤ (3/8)
          · exact vertexAffine3L_positive7_4 p (by linarith) h_4
          · have hL_4 : (3/8) ≤ p := by linarith
            exact vertexAffine3L_positive7_5 p (by linarith) h1

theorem vertexAffine3L_high (p : ℚ) (hp0 : 0 ≤ p) (hp : p ≤ 1/2) (n : ℕ) (hn : 32 ≤ n) :
    0 ≤ (vertexAffine3L_poly p).eval (n : ℚ) := by
  apply polynomial_eval_nonneg_of_forward (d:=7) (n₀:=32) (by exact natDegree_clearedMomentPoly _ _ _ _ _) hn
  intro s hs
  interval_cases s
  · exact vertexAffine3L_nonneg0 p hp0 hp
  · exact vertexAffine3L_nonneg1 p hp0 hp
  · exact vertexAffine3L_nonneg2 p hp0 hp
  · exact vertexAffine3L_nonneg3 p hp0 hp
  · exact vertexAffine3L_nonneg4 p hp0 hp
  · exact vertexAffine3L_nonneg5 p hp0 hp
  · exact vertexAffine3L_nonneg6 p hp0 hp
  · exact vertexAffine3L_nonneg7 p hp0 hp

#print axioms vertexAffine3L_high

end HTTrees.ForestAnalytic
