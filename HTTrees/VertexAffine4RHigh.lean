module

public import HTTrees.ClearedMomentForward

@[expose] public section

namespace HTTrees.ForestAnalytic

open scoped Polynomial

def vertexAffine4R_f : ℕ → ℚ
  | 0 => (229/2500)
  | 1 => (-3/25)
  | 2 => (-1/1)
  | 3 => 1
  | 4 => 1
  | 5 => 7
  | 6 => (-14/1)
  | 7 => 9
  | 8 => (-2/1)
  | _ => 0

def vertexAffine4R_Y : ℕ → ℚ
  | 0 => 35/100
  | _ => 0

noncomputable def vertexAffine4R_poly (p : ℚ) : ℚ[X] := clearedMomentPoly 8 vertexAffine4R_f vertexAffine4R_Y 0 p

def vertexAffine4R_row0 (p : ℚ) : ℚ := (6957749425536/5)+(-12016966619136/5)*p^1+(-14369242185728/1)*p^2+34446999027712*p^3+(-75608128225280/1)*p^4+381653243396096*p^5+(-822113648771072/1)*p^6+806113821851648*p^7+(-379331511582720/1)*p^8+70368744177664*p^9

private theorem vertexAffine4R_exact0 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[0] (vertexAffine4R_poly p).eval 32 = vertexAffine4R_row0 p := by
  have H := clearedMoment_forward_eval 8 0 32 vertexAffine4R_f vertexAffine4R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4R_poly,H]
  norm_num [vertexAffine4R_f,vertexAffine4R_Y,vertexAffine4R_row0,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4R_positive0_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4R_row0 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row0 p = (6957749425536/5)*u^0*(1-u)^9+11923100635008*u^1*(1-u)^8+(221954657897984/5)*u^2*(1-u)^7+(471590639928832/5)*u^3*(1-u)^6+(628811052645632/5)*u^4*(1-u)^5+(544063437317376/5)*u^5*(1-u)^4+60911332863488*u^6*(1-u)^3+(106079009263104/5)*u^7*(1-u)^2+(20823085775232/5)*u^8*(1-u)^1+(1755962554752/5)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive0_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4R_row0 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row0 p = (1755962554752/5)*u^0*(1-u)^9+(13293951601536/5)*u^1*(1-u)^8+(43814204599296/5)*u^2*(1-u)^7+(82275998628352/5)*u^3*(1-u)^6+19347804649728*u^4*(1-u)^5+(73713116678912/5)*u^5*(1-u)^4+(36445807338496/5)*u^6*(1-u)^3+(11391769335296/5)*u^7*(1-u)^2+(2107910658432/5)*u^8*(1-u)^1+37614955392*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive0_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4R_row0 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row0 p = 37614955392*u^0*(1-u)^9+(1277435326848/5)*u^1*(1-u)^8+(4747966682624/5)*u^2*(1-u)^7+(13339219728384/5)*u^3*(1-u)^6+(28086828155648/5)*u^4*(1-u)^5+8159336074496*u^5*(1-u)^4+(38664234428928/5)*u^6*(1-u)^3+(22702467917824/5)*u^7*(1-u)^2+(7491132203904/5)*u^8*(1-u)^1+(1062435523968/5)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_nonneg0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[0] (vertexAffine4R_poly p).eval 32 := by
  rw [vertexAffine4R_exact0]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4R_positive0_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4R_positive0_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4R_positive0_2 p (by linarith) h1

def vertexAffine4R_row1 (p : ℚ) : ℚ := (62071810399872/125)+(-111217903834272/125)*p^1+(-25294542929024/5)*p^2+11621486079284*p^3+(-20923953188488/1)*p^4+115871485627534*p^5+(-259645751422708/1)*p^6+257472041082364*p^7+(-121349956511076/1)*p^8+22454224626242*p^9

private theorem vertexAffine4R_exact1 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[1] (vertexAffine4R_poly p).eval 32 = vertexAffine4R_row1 p := by
  have H := clearedMoment_forward_eval 8 1 32 vertexAffine4R_f vertexAffine4R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4R_poly,H]
  norm_num [vertexAffine4R_f,vertexAffine4R_Y,vertexAffine4R_row1,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4R_positive1_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4R_row1 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row1 p = (62071810399872/125)*u^0*(1-u)^9+(106168363528056/25)*u^1*(1-u)^8+(1972626643400248/125)*u^2*(1-u)^7+(66904734375387929/2000)*u^3*(1-u)^6+(177919769050216223/4000)*u^4*(1-u)^5+(2455026329704164219/64000)*u^5*(1-u)^4+(547663212054529987/25600)*u^6*(1-u)^3+(3798827133053683623/512000)*u^7*(1-u)^2+(2968136790299837811/2048000)*u^8*(1-u)^1+(1991031805603401813/16384000)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive1_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4R_row1 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row1 p = (1991031805603401813/16384000)*u^0*(1-u)^9+(30012764428893146463/32768000)*u^1*(1-u)^8+(49193627383912800909/16384000)*u^2*(1-u)^7+(183550935890304621971/32768000)*u^3*(1-u)^6+(34252020615324797667/5242880)*u^4*(1-u)^5+(1291849865015310218873/262144000)*u^5*(1-u)^4+(630887316335969615689/262144000)*u^6*(1-u)^3+(389005620917542259743/524288000)*u^7*(1-u)^2+(569661930105577080573/4194304000)*u^8*(1-u)^1+(20380995803592237051/1677721600)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive1_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4R_row1 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row1 p = (20380995803592237051/1677721600)*u^0*(1-u)^9+(173741440528036793361/2097152000)*u^1*(1-u)^8+(41706642967009691473/131072000)*u^2*(1-u)^7+(30565384840621441107/32768000)*u^3*(1-u)^6+(33057361418490384677/16384000)*u^4*(1-u)^5+(2428555676741610719/819200)*u^5*(1-u)^4+(1443549585848568321/512000)*u^6*(1-u)^3+(211926202075364507/128000)*u^7*(1-u)^2+(69846355759122567/128000)*u^8*(1-u)^1+(2472525687328641/32000)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_nonneg1 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[1] (vertexAffine4R_poly p).eval 32 := by
  rw [vertexAffine4R_exact1]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4R_positive1_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4R_positive1_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4R_positive1_2 p (by linarith) h1

def vertexAffine4R_row2 (p : ℚ) : ℚ := (3786084675072/25)+(-7026987823872/25)*p^1+(-1526358631328/1)*p^2+3403634551992*p^3+(-4890788688912/1)*p^4+30134092600836*p^5+(-70433313885144/1)*p^6+70653304749192*p^7+(-33354938491960/1)*p^8+6156792102780*p^9

private theorem vertexAffine4R_exact2 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[2] (vertexAffine4R_poly p).eval 32 = vertexAffine4R_row2 p := by
  have H := clearedMoment_forward_eval 8 2 32 vertexAffine4R_f vertexAffine4R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4R_poly,H]
  norm_num [vertexAffine4R_f,vertexAffine4R_Y,vertexAffine4R_row2,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4R_positive2_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4R_row2 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row2 p = (3786084675072/25)*u^0*(1-u)^9+(6463603023936/5)*u^1*(1-u)^8+(119860137293398/25)*u^2*(1-u)^7+(2027817561245327/200)*u^3*(1-u)^6+(5377357589323899/400)*u^4*(1-u)^5+(73956462310213097/6400)*u^5*(1-u)^4+(16436036738892161/2560)*u^6*(1-u)^3+(113512060788416949/51200)*u^7*(1-u)^2+(88239553126838793/204800)*u^8*(1-u)^1+(58838709403713519/1638400)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive2_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4R_row2 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row2 p = (58838709403713519/1638400)*u^0*(1-u)^9+(882728728885554669/3276800)*u^1*(1-u)^8+(1438533397919868567/1638400)*u^2*(1-u)^7+(5329073790210115273/3276800)*u^3*(1-u)^6+(985457766395614009/524288)*u^4*(1-u)^5+(36737888638143151899/26214400)*u^5*(1-u)^4+(17679312017065162507/26214400)*u^6*(1-u)^3+(10715876189610568109/52428800)*u^7*(1-u)^2+(15467015641056548199/419430400)*u^8*(1-u)^1+(554219829592785153/167772160)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive2_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4R_row2 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row2 p = (554219829592785153/167772160)*u^0*(1-u)^9+(4736438345309391843/209715200)*u^1*(1-u)^8+(1180434309793200899/13107200)*u^2*(1-u)^7+(906974241256927241/3276800)*u^3*(1-u)^6+(1009734548071814751/1638400)*u^4*(1-u)^5+(75116691727240237/81920)*u^5*(1-u)^4+(44842470135352723/51200)*u^6*(1-u)^3+(6588291045931041/12800)*u^7*(1-u)^2+(2169891535592421/12800)*u^8*(1-u)^1+(76720199682483/3200)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_nonneg2 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[2] (vertexAffine4R_poly p).eval 32 := by
  rw [vertexAffine4R_exact2]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4R_positive2_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4R_positive2_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4R_positive2_2 p (by linarith) h1

def vertexAffine4R_row3 (p : ℚ) : ℚ := (4864177672704/125)+(-9339960327504/125)*p^1+(-1943725633968/5)*p^2+851010149460*p^3+(-946888768770/1)*p^4+6613508312544*p^5+(-16171972492872/1)*p^6+16414954091184*p^7+(-7762701064422/1)*p^8+1429482979020*p^9

private theorem vertexAffine4R_exact3 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[3] (vertexAffine4R_poly p).eval 32 = vertexAffine4R_row3 p := by
  have H := clearedMoment_forward_eval 8 3 32 vertexAffine4R_f vertexAffine4R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4R_poly,H]
  norm_num [vertexAffine4R_f,vertexAffine4R_Y,vertexAffine4R_row3,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4R_positive3_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4R_row3 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row3 p = (4864177672704/125)*u^0*(1-u)^9+(8288521794492/25)*u^1*(1-u)^8+(153393404259261/125)*u^2*(1-u)^7+(5177821316659953/2000)*u^3*(1-u)^6+(54765935611959219/16000)*u^4*(1-u)^5+(46920588321603027/16000)*u^5*(1-u)^4+(20775814208842167/12800)*u^6*(1-u)^3+(71423140079675409/128000)*u^7*(1-u)^2+(441828778217242329/4096000)*u^8*(1-u)^1+(73190123834662233/8192000)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive3_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4R_row3 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row3 p = (73190123834662233/8192000)*u^0*(1-u)^9+(1092475787101395633/16384000)*u^1*(1-u)^8+(1769224933275539469/8192000)*u^2*(1-u)^7+(6502418952237143361/16384000)*u^3*(1-u)^6+(1190168849323493607/2621440)*u^4*(1-u)^5+(43773995118776936943/131072000)*u^5*(1-u)^4+(20694674557997944449/131072000)*u^6*(1-u)^3+(12273945142594937613/262144000)*u^7*(1-u)^2+(17370301074948717393/2097152000)*u^8*(1-u)^1+(622576296428165541/838860800)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive3_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4R_row3 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row3 p = (622576296428165541/838860800)*u^0*(1-u)^9+(665352016519920747/131072000)*u^1*(1-u)^8+(1387319082991238043/65536000)*u^2*(1-u)^7+(562584065030186181/8192000)*u^3*(1-u)^6+(1292918730506065107/8192000)*u^4*(1-u)^5+(24379177115893251/102400)*u^5*(1-u)^4+(58513077913850211/256000)*u^6*(1-u)^3+(4304293973474631/32000)*u^7*(1-u)^2+(2834704731245097/64000)*u^8*(1-u)^1+(6258820321341/1000)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_nonneg3 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[3] (vertexAffine4R_poly p).eval 32 := by
  rw [vertexAffine4R_exact3]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4R_positive3_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4R_positive3_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4R_positive3_2 p (by linarith) h1

def vertexAffine4R_row4 (p : ℚ) : ℚ := (1032957386496/125)+(-2049797637696/125)*p^1+(-409653305472/5)*p^2+177768002448*p^3+(-147779826552/1)*p^4+1200732304944*p^5+(-3081985987584/1)*p^6+3166233399840*p^7+(-1499981163912/1)*p^8+275586121440*p^9

private theorem vertexAffine4R_exact4 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[4] (vertexAffine4R_poly p).eval 32 = vertexAffine4R_row4 p := by
  have H := clearedMoment_forward_eval 8 4 32 vertexAffine4R_f vertexAffine4R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4R_poly,H]
  norm_num [vertexAffine4R_f,vertexAffine4R_Y,vertexAffine4R_row4,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4R_positive4_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4R_row4 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row4 p = (1032957386496/125)*u^0*(1-u)^9+(1756833413808/25)*u^1*(1-u)^8+(32446787348664/125)*u^2*(1-u)^7+(273145828411893/500)*u^3*(1-u)^6+(2880792811046589/4000)*u^4*(1-u)^5+(4919813569155849/8000)*u^5*(1-u)^4+(33906448103061/100)*u^6*(1-u)^3+(7426065373206333/64000)*u^7*(1-u)^2+(22842974927624499/1024000)*u^8*(1-u)^1+(939686234615487/512000)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive4_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4R_row4 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row4 p = (939686234615487/512000)*u^0*(1-u)^9+(27900081741611799/2048000)*u^1*(1-u)^8+(1402361935462101/32000)*u^2*(1-u)^7+(163485753819114633/2048000)*u^3*(1-u)^6+(14788186414747743/163840)*u^4*(1-u)^5+(1070676050821292229/16384000)*u^5*(1-u)^4+(123821191649669793/4096000)*u^6*(1-u)^3+(285591713693640489/32768000)*u^7*(1-u)^2+(196593224277469227/131072000)*u^8*(1-u)^1+(14068947580086123/104857600)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive4_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4R_row4 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row4 p = (14068947580086123/104857600)*u^0*(1-u)^9+(239916192548937081/262144000)*u^1*(1-u)^8+(33080364421909779/8192000)*u^2*(1-u)^7+(57197896320319497/4096000)*u^3*(1-u)^6+(34038047184930921/1024000)*u^4*(1-u)^5+(5213008528347699/102400)*u^5*(1-u)^4+(1573300467102183/32000)*u^6*(1-u)^3+(463843144100397/16000)*u^7*(1-u)^2+(76386922361391/8000)*u^8*(1-u)^1+(5394276182961/4000)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_nonneg4 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[4] (vertexAffine4R_poly p).eval 32 := by
  rw [vertexAffine4R_exact4]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4R_positive4_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4R_positive4_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4R_positive4_2 p (by linarith) h1

def vertexAffine4R_row5 (p : ℚ) : ℚ := (35296240896/25)+(-72317112096/25)*p^1+(-13903262952/1)*p^2+30136073760*p^3+(-17865412080/1)*p^4+175433257080*p^5+(-474426435840/1)*p^6+493431801240*p^7+(-234186046920/1)*p^8+42930856080*p^9

private theorem vertexAffine4R_exact5 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[5] (vertexAffine4R_poly p).eval 32 = vertexAffine4R_row5 p := by
  have H := clearedMoment_forward_eval 8 5 32 vertexAffine4R_f vertexAffine4R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4R_poly,H]
  norm_num [vertexAffine4R_f,vertexAffine4R_Y,vertexAffine4R_row5,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4R_positive5_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4R_row5 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row5 p = (35296240896/25)*u^0*(1-u)^9+(59917378008/5)*u^1*(1-u)^8+(2208613199403/50)*u^2*(1-u)^7+(2318369415867/25)*u^3*(1-u)^6+(48761163546657/400)*u^4*(1-u)^5+(331978297405023/3200)*u^5*(1-u)^4+(9115762194213/160)*u^6*(1-u)^3+(993566880516507/51200)*u^7*(1-u)^2+(759682895494599/204800)*u^8*(1-u)^1+(124115271808023/409600)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive5_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4R_row5 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row5 p = (124115271808023/409600)*u^0*(1-u)^9+(1831746547827423/819200)*u^1*(1-u)^8+(2924276031547689/409600)*u^2*(1-u)^7+(10549035460226541/819200)*u^3*(1-u)^6+(1883028231929637/131072)*u^4*(1-u)^5+(66891229619971533/6553600)*u^5*(1-u)^4+(30114316610881569/6553600)*u^6*(1-u)^3+(16723458935437053/13107200)*u^7*(1-u)^2+(22116517306798983/104857600)*u^8*(1-u)^1+(787573355783571/41943040)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive5_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4R_row5 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row5 p = (787573355783571/41943040)*u^0*(1-u)^9+(832767731466357/6553600)*u^1*(1-u)^8+(3965612666049891/6553600)*u^2*(1-u)^7+(3707369286714969/1638400)*u^3*(1-u)^6+(1147744626850071/204800)*u^4*(1-u)^5+(178753567435149/20480)*u^5*(1-u)^4+(217264454636157/25600)*u^6*(1-u)^3+(32108271842019/6400)*u^7*(1-u)^2+(5291123901957/3200)*u^8*(1-u)^1+(93393949743/400)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_nonneg5 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[5] (vertexAffine4R_poly p).eval 32 := by
  rw [vertexAffine4R_exact5]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4R_positive5_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4R_positive5_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4R_positive5_2 p (by linarith) h1

def vertexAffine4R_row6 (p : ℚ) : ℚ := (23315507712/125)+(-49280162112/125)*p^1+(-9126083664/5)*p^2+3977494560*p^3+(-1569818160/1)*p^4+19809912240*p^5+(-56682118080/1)*p^6+59697817200*p^7+(-28385864640/1)*p^8+5192510400*p^9

private theorem vertexAffine4R_exact6 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[6] (vertexAffine4R_poly p).eval 32 = vertexAffine4R_row6 p := by
  have H := clearedMoment_forward_eval 8 6 32 vertexAffine4R_f vertexAffine4R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4R_poly,H]
  norm_num [vertexAffine4R_f,vertexAffine4R_Y,vertexAffine4R_row6,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4R_positive6_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4R_row6 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row6 p = (23315507712/125)*u^0*(1-u)^9+(39503905776/25)*u^1*(1-u)^8+(726538447683/125)*u^2*(1-u)^7+(3042987034023/250)*u^3*(1-u)^6+(31907629336329/2000)*u^4*(1-u)^5+(108248462952003/8000)*u^5*(1-u)^4+(11841874420797/1600)*u^6*(1-u)^3+(321111883972827/128000)*u^7*(1-u)^2+(61011544153491/128000)*u^8*(1-u)^1+(19784443497939/512000)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive6_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4R_row6 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row6 p = (19784443497939/512000)*u^0*(1-u)^9+(290133797830389/1024000)*u^1*(1-u)^8+(229687373811051/256000)*u^2*(1-u)^7+(204858743302161/128000)*u^3*(1-u)^6+(288030010964931/163840)*u^4*(1-u)^5+(10001193690699369/8192000)*u^5*(1-u)^4+(135903294868131/256000)*u^6*(1-u)^3+(1146007084696677/8192000)*u^7*(1-u)^2+(2847209916646719/131072000)*u^8*(1-u)^1+(100308795430653/52428800)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive6_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4R_row6 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row6 p = (100308795430653/52428800)*u^0*(1-u)^9+(833342938866333/65536000)*u^1*(1-u)^8+(1111490130479301/16384000)*u^2*(1-u)^7+(1148573926832409/4096000)*u^3*(1-u)^6+(744289558800687/1024000)*u^4*(1-u)^5+(59049630519039/51200)*u^5*(1-u)^4+(72325609499727/64000)*u^6*(1-u)^3+(10721722536459/16000)*u^7*(1-u)^2+(221086556019/1000)*u^8*(1-u)^1+(7805653137/250)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_nonneg6 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[6] (vertexAffine4R_poly p).eval 32 := by
  rw [vertexAffine4R_exact6]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4R_positive6_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4R_positive6_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4R_positive6_2 p (by linarith) h1

def vertexAffine4R_row7 (p : ℚ) : ℚ := (447100416/25)+(-974108016/25)*p^1+(-173934432/1)*p^2+382994640*p^3+(-89192880/1)*p^4+1621211760*p^5+(-4931826480/1)*p^6+5261150160*p^7+(-2506402080/1)*p^8+457531200*p^9

private theorem vertexAffine4R_exact7 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[7] (vertexAffine4R_poly p).eval 32 = vertexAffine4R_row7 p := by
  have H := clearedMoment_forward_eval 8 7 32 vertexAffine4R_f vertexAffine4R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4R_poly,H]
  norm_num [vertexAffine4R_f,vertexAffine4R_Y,vertexAffine4R_row7,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4R_positive7_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4R_row7 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row7 p = (447100416/25)*u^0*(1-u)^9+(756075348/5)*u^1*(1-u)^8+(13875626394/25)*u^2*(1-u)^7+(115939513053/100)*u^3*(1-u)^6+(606061601397/400)*u^4*(1-u)^5+(2049015120579/1600)*u^5*(1-u)^4+(892935508689/1280)*u^6*(1-u)^3+(6023012086161/25600)*u^7*(1-u)^2+(2274281470251/51200)*u^8*(1-u)^1+(365740775127/102400)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive7_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4R_row7 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row7 p = (365740775127/102400)*u^0*(1-u)^9+(5326437987927/204800)*u^1*(1-u)^8+(2089159307109/25600)*u^2*(1-u)^7+(3680012235123/25600)*u^3*(1-u)^6+(5080603144995/32768)*u^4*(1-u)^5+(171542058918867/1638400)*u^5*(1-u)^4+(35628576179553/819200)*u^6*(1-u)^3+(17384614549911/1638400)*u^7*(1-u)^2+(38748248425467/26214400)*u^8*(1-u)^1+(1332277487919/10485760)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive7_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4R_row7 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row7 p = (1332277487919/10485760)*u^0*(1-u)^9+(2650529816361/3276800)*u^1*(1-u)^8+(17225219205243/3276800)*u^2*(1-u)^7+(20389424296437/819200)*u^3*(1-u)^6+(13935038197941/204800)*u^4*(1-u)^5+(1128817449837/10240)*u^5*(1-u)^4+(1394616550761/12800)*u^6*(1-u)^3+(207499650687/3200)*u^7*(1-u)^2+(4284895167/200)*u^8*(1-u)^1+(605364039/200)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_nonneg7 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[7] (vertexAffine4R_poly p).eval 32 := by
  rw [vertexAffine4R_exact7]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4R_positive7_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4R_positive7_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4R_positive7_2 p (by linarith) h1

def vertexAffine4R_row8 (p : ℚ) : ℚ := (138416544/125)+(-310633344/125)*p^1+(-53520768/5)*p^2+23909760*p^3+(-2459520/1)*p^4+85478400*p^5+(-278006400/1)*p^6+300464640*p^7+(-143418240/1)*p^8+26127360*p^9

private theorem vertexAffine4R_exact8 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[8] (vertexAffine4R_poly p).eval 32 = vertexAffine4R_row8 p := by
  have H := clearedMoment_forward_eval 8 8 32 vertexAffine4R_f vertexAffine4R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4R_poly,H]
  norm_num [vertexAffine4R_f,vertexAffine4R_Y,vertexAffine4R_row8,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4R_positive8_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4R_row8 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row8 p = (138416544/125)*u^0*(1-u)^9+(233618112/25)*u^1*(1-u)^8+(4278102696/125)*u^2*(1-u)^7+(8913871638/125)*u^3*(1-u)^6+(23228918181/250)*u^4*(1-u)^5+(19564789923/250)*u^5*(1-u)^4+(33961119507/800)*u^6*(1-u)^3+(28485283491/2000)*u^7*(1-u)^2+(170948122821/64000)*u^8*(1-u)^1+(13625029971/64000)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive8_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4R_row8 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row8 p = (13625029971/64000)*u^0*(1-u)^9+(49231921599/32000)*u^1*(1-u)^8+(305820958653/64000)*u^2*(1-u)^7+(530982746091/64000)*u^3*(1-u)^6+(179341257249/20480)*u^4*(1-u)^5+(91346746869/16000)*u^5*(1-u)^4+(2280565252413/1024000)*u^6*(1-u)^3+(491407498953/1024000)*u^7*(1-u)^2+(869293287891/16384000)*u^8*(1-u)^1+(6960376773/1638400)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive8_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4R_row8 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row8 p = (6960376773/1638400)*u^0*(1-u)^9+(383574531249/16384000)*u^1*(1-u)^8+(31068515079/128000)*u^2*(1-u)^7+(89840310147/64000)*u^3*(1-u)^6+(130859417367/32000)*u^4*(1-u)^5+(43404118821/6400)*u^5*(1-u)^4+(6768232191/1000)*u^6*(1-u)^3+(2022587469/500)*u^7*(1-u)^2+(167370966/125)*u^8*(1-u)^1+(47323269/250)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_nonneg8 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[8] (vertexAffine4R_poly p).eval 32 := by
  rw [vertexAffine4R_exact8]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4R_positive8_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4R_positive8_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4R_positive8_2 p (by linarith) h1

def vertexAffine4R_row9 (p : ℚ) : ℚ := (4154976/125)+(-9598176/125)*p^1+(-1596672/5)*p^2+725760*p^3+2177280*p^5+(-7620480/1)*p^6+8346240*p^7+(-3991680/1)*p^8+725760*p^9

private theorem vertexAffine4R_exact9 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[9] (vertexAffine4R_poly p).eval 32 = vertexAffine4R_row9 p := by
  have H := clearedMoment_forward_eval 8 9 32 vertexAffine4R_f vertexAffine4R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4R_poly,H]
  norm_num [vertexAffine4R_f,vertexAffine4R_Y,vertexAffine4R_row9,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4R_positive9_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4R_row9 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row9 p = (4154976/125)*u^0*(1-u)^9+(6999048/25)*u^1*(1-u)^8+(127887984/125)*u^2*(1-u)^7+(265784652/125)*u^3*(1-u)^6+(345266712/125)*u^4*(1-u)^5+(1159076709/500)*u^5*(1-u)^4+(1001638953/800)*u^6*(1-u)^3+(6684709437/16000)*u^7*(1-u)^2+(4979210859/64000)*u^8*(1-u)^1+(786190293/128000)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive9_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4R_row9 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row9 p = (786190293/128000)*u^0*(1-u)^9+(11268716193/256000)*u^1*(1-u)^8+(17300302299/128000)*u^2*(1-u)^7+(59081566131/256000)*u^3*(1-u)^6+(9720172287/40960)*u^4*(1-u)^5+(302813329203/2048000)*u^5*(1-u)^4+(107801009379/2048000)*u^6*(1-u)^3+(36755927523/4096000)*u^7*(1-u)^2+(13289719653/32768000)*u^8*(1-u)^1+(195662061/13107200)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive9_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (13/32)) :
    0 ≤ vertexAffine4R_row9 p := by
  let u := (p-(3/8))/(1/32)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row9 p = (195662061/13107200)*u^0*(1-u)^9+(17444524419/262144000)*u^1*(1-u)^8+(101349135657/262144000)*u^2*(1-u)^7+(2200084450263/1048576000)*u^3*(1-u)^6+(52968355050303/8388608000)*u^4*(1-u)^5+(14567208294429/1342177280)*u^5*(1-u)^4+(749927570215509/67108864000)*u^6*(1-u)^3+(1843530350073363/268435456000)*u^7*(1-u)^2+(10023358541605353/4294967296000)*u^8*(1-u)^1+(5816921857158699/17179869184000)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive9_3 (p : ℚ) (h0 : (13/32) ≤ p) (h1 : p ≤ (7/16)) :
    0 ≤ vertexAffine4R_row9 p := by
  let u := (p-(13/32))/(1/32)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row9 p = (5816921857158699/17179869184000)*u^0*(1-u)^9+(6461115926243517/1717986918400)*u^1*(1-u)^8+(19632983948300331/1073741824000)*u^2*(1-u)^7+(27447768658187829/536870912000)*u^3*(1-u)^6+(48704934060505989/536870912000)*u^4*(1-u)^5+(28476289484691111/268435456000)*u^5*(1-u)^4+(1098480976325523/13421772800)*u^6*(1-u)^3+(1349416141370073/33554432000)*u^7*(1-u)^2+(767149201560483/67108864000)*u^8*(1-u)^1+(48095805735369/33554432000)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_positive9_4 (p : ℚ) (h0 : (7/16) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4R_row9 p := by
  let u := (p-(7/16))/(1/16)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4R_row9 p = (48095805735369/33554432000)*u^0*(1-u)^9+(6642969416181/419430400)*u^1*(1-u)^8+(20071287392877/262144000)*u^2*(1-u)^7+(6973657190577/32768000)*u^3*(1-u)^6+(768690853497/2048000)*u^4*(1-u)^5+(223306303059/512000)*u^5*(1-u)^4+(855841707/2560)*u^6*(1-u)^3+(1305391059/8000)*u^7*(1-u)^2+(92119923/2000)*u^8*(1-u)^1+(716688/125)*u^9*(1-u)^0 := by dsimp [vertexAffine4R_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4R_nonneg9 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[9] (vertexAffine4R_poly p).eval 32 := by
  rw [vertexAffine4R_exact9]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4R_positive9_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4R_positive9_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      by_cases h_2 : p ≤ (13/32)
      · exact vertexAffine4R_positive9_2 p (by linarith) h_2
      · have hL_2 : (13/32) ≤ p := by linarith
        by_cases h_3 : p ≤ (7/16)
        · exact vertexAffine4R_positive9_3 p (by linarith) h_3
        · have hL_3 : (7/16) ≤ p := by linarith
          exact vertexAffine4R_positive9_4 p (by linarith) h1

theorem vertexAffine4R_high (p : ℚ) (hp0 : 0 ≤ p) (hp : p ≤ 1/2) (n : ℕ) (hn : 32 ≤ n) :
    0 ≤ (vertexAffine4R_poly p).eval (n : ℚ) := by
  apply polynomial_eval_nonneg_of_forward (d:=9) (n₀:=32) (by exact natDegree_clearedMomentPoly _ _ _ _ _) hn
  intro s hs
  interval_cases s
  · exact vertexAffine4R_nonneg0 p hp0 hp
  · exact vertexAffine4R_nonneg1 p hp0 hp
  · exact vertexAffine4R_nonneg2 p hp0 hp
  · exact vertexAffine4R_nonneg3 p hp0 hp
  · exact vertexAffine4R_nonneg4 p hp0 hp
  · exact vertexAffine4R_nonneg5 p hp0 hp
  · exact vertexAffine4R_nonneg6 p hp0 hp
  · exact vertexAffine4R_nonneg7 p hp0 hp
  · exact vertexAffine4R_nonneg8 p hp0 hp
  · exact vertexAffine4R_nonneg9 p hp0 hp

#print axioms vertexAffine4R_high

end HTTrees.ForestAnalytic
