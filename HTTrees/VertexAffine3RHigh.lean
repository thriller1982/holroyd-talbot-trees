module

public import HTTrees.ClearedMomentForward

@[expose] public section

namespace HTTrees.ForestAnalytic

open scoped Polynomial

def vertexAffine3R_f : ℕ → ℚ
  | 0 => (1011/10000)
  | 1 => (-7/50)
  | 2 => (-1/1)
  | 3 => 0
  | 4 => 7
  | 5 => (-7/1)
  | 6 => 2
  | _ => 0

def vertexAffine3R_Y : ℕ → ℚ
  | 0 => 35/100
  | _ => 0

noncomputable def vertexAffine3R_poly (p : ℚ) : ℚ[X] := clearedMomentPoly 6 vertexAffine3R_f vertexAffine3R_Y 0 p

def vertexAffine3R_row0 (p : ℚ) : ℚ := (292399160256/125)+(-549718150656/125)*p^1+(-85150756864/5)*p^2+(-21385510912/1)*p^3+287394758656*p^4+(-481841643520/1)*p^5+303868936192*p^6+(-68719476736/1)*p^7

private theorem vertexAffine3R_exact0 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[0] (vertexAffine3R_poly p).eval 32 = vertexAffine3R_row0 p := by
  have H := clearedMoment_forward_eval 6 0 32 vertexAffine3R_f vertexAffine3R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3R_poly,H]
  norm_num [vertexAffine3R_f,vertexAffine3R_Y,vertexAffine3R_row0,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3R_positive0_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3R_row0 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row0 p = (292399160256/125)*u^0*(1-u)^7+(1909364584128/125)*u^1*(1-u)^6+(5182757081792/125)*u^2*(1-u)^5+59724149440*u^3*(1-u)^4+(1225630889536/25)*u^4*(1-u)^3+(2860017124416/125)*u^5*(1-u)^2+(702526943808/125)*u^6*(1-u)^1+(70412956992/125)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive0_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3R_row0 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row0 p = (70412956992/125)*u^0*(1-u)^7+(388072576512/125)*u^1*(1-u)^6+(176129050368/25)*u^2*(1-u)^5+(211780234048/25)*u^3*(1-u)^4+(144817374016/25)*u^4*(1-u)^3+(282446164352/125)*u^5*(1-u)^2+(60642452352/125)*u^6*(1-u)^1+(1272704832/25)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive0_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3R_row0 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row0 p = (1272704832/25)*u^0*(1-u)^7+(28446885888/125)*u^1*(1-u)^6+(89272765568/125)*u^2*(1-u)^5+(48722879424/25)*u^3*(1-u)^4+(84966787392/25)*u^4*(1-u)^3+(82493941376/25)*u^5*(1-u)^2+(204726889728/125)*u^6*(1-u)^1+(40662030528/125)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_nonneg0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[0] (vertexAffine3R_poly p).eval 32 := by
  rw [vertexAffine3R_exact0]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3R_positive0_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3R_positive0_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3R_positive0_2 p (by linarith) h1

def vertexAffine3R_row1 (p : ℚ) : ℚ := (3002214096/5)+(-5835759936/5)*p^1+(-4584864256/1)*p^2+(-3208837526/1)*p^3+67522934540*p^4+(-115834078376/1)*p^5+73239710756*p^6+(-16517409218/1)*p^7

private theorem vertexAffine3R_exact1 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[1] (vertexAffine3R_poly p).eval 32 = vertexAffine3R_row1 p := by
  have H := clearedMoment_forward_eval 6 1 32 vertexAffine3R_f vertexAffine3R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3R_poly,H]
  norm_num [vertexAffine3R_f,vertexAffine3R_Y,vertexAffine3R_row1,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3R_positive1_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3R_row1 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row1 p = (3002214096/5)*u^0*(1-u)^7+(19556558688/5)*u^1*(1-u)^6+(52860086032/5)*u^2*(1-u)^5+(484984657717/32)*u^3*(1-u)^4+(792154092395/64)*u^4*(1-u)^3+(3676336476873/640)*u^5*(1-u)^2+(7178117487597/5120)*u^6*(1-u)^1+(5713002989379/40960)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive1_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3R_row1 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row1 p = (5713002989379/40960)*u^0*(1-u)^7+(62548122876183/81920)*u^1*(1-u)^6+(56278836259707/32768)*u^2*(1-u)^5+(133745067404735/65536)*u^3*(1-u)^4+(179926193508613/131072)*u^4*(1-u)^3+(686394594678133/1310720)*u^5*(1-u)^2+(287940644502141/2621440)*u^6*(1-u)^1+(12100456970469/1048576)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive1_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3R_row1 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row1 p = (12100456970469/1048576)*u^0*(1-u)^7+(67787674732137/1310720)*u^1*(1-u)^6+(57324677391133/327680)*u^2*(1-u)^5+(8270307703689/16384)*u^3*(1-u)^4+(3661431167775/4096)*u^4*(1-u)^3+(889876785391/1024)*u^5*(1-u)^2+(550890648783/1280)*u^6*(1-u)^1+(27277680447/320)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_nonneg1 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[1] (vertexAffine3R_poly p).eval 32 := by
  rw [vertexAffine3R_exact1]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3R_positive1_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3R_positive1_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3R_positive1_2 p (by linarith) h1

def vertexAffine3R_row2 (p : ℚ) : ℚ := (15922181808/125)+(-32027731008/125)*p^1+(-5039323312/5)*p^2+(-255074948/1)*p^3+13144773144*p^4+(-23089293616/1)*p^5+14637771512*p^6+(-3292405116/1)*p^7

private theorem vertexAffine3R_exact2 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[2] (vertexAffine3R_poly p).eval 32 = vertexAffine3R_row2 p := by
  have H := clearedMoment_forward_eval 6 2 32 vertexAffine3R_f vertexAffine3R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3R_poly,H]
  norm_num [vertexAffine3R_f,vertexAffine3R_Y,vertexAffine3R_row2,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3R_positive2_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3R_row2 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row2 p = (15922181808/125)*u^0*(1-u)^7+(103448339904/125)*u^1*(1-u)^6+(278450278781/125)*u^2*(1-u)^5+(50854971567/16)*u^3*(1-u)^4+(2066072670211/800)*u^4*(1-u)^3+(9534064760907/8000)*u^5*(1-u)^2+(18491342481603/64000)*u^6*(1-u)^1+(14600324611701/512000)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive2_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3R_row2 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row2 p = (14600324611701/512000)*u^0*(1-u)^7+(158676076992897/1024000)*u^1*(1-u)^6+(141377635791741/409600)*u^2*(1-u)^5+(331414507892377/819200)*u^3*(1-u)^4+(437090951879043/1638400)*u^4*(1-u)^3+(1620474627718867/16384000)*u^5*(1-u)^2+(657679208630859/32768000)*u^6*(1-u)^1+(27565762385763/13107200)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive2_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3R_row2 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row2 p = (27565762385763/13107200)*u^0*(1-u)^7+(153561237435423/16384000)*u^1*(1-u)^6+(142201106609707/4096000)*u^2*(1-u)^5+(21893466681119/204800)*u^3*(1-u)^4+(9880300299513/51200)*u^4*(1-u)^3+(2409775508041/12800)*u^5*(1-u)^2+(1490591721737/16000)*u^6*(1-u)^1+(73668628953/4000)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_nonneg2 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[2] (vertexAffine3R_poly p).eval 32 := by
  rw [vertexAffine3R_exact2]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3R_positive2_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3R_positive2_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3R_positive2_2 p (by linarith) h1

def vertexAffine3R_row3 (p : ℚ) : ℚ := (543485304/25)+(-1131686604/25)*p^1+(-176603142/1)*p^2+20679084*p^3+2063468292*p^4+(-3714053004/1)*p^5+2360960754*p^6+(-529674012/1)*p^7

private theorem vertexAffine3R_exact3 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[3] (vertexAffine3R_poly p).eval 32 = vertexAffine3R_row3 p := by
  have H := clearedMoment_forward_eval 6 3 32 vertexAffine3R_f vertexAffine3R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3R_poly,H]
  norm_num [vertexAffine3R_f,vertexAffine3R_Y,vertexAffine3R_row3,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3R_positive3_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3R_row3 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row3 p = (543485304/25)*u^0*(1-u)^7+(3521475477/25)*u^1*(1-u)^6+(75517752549/200)*u^2*(1-u)^5+(8580177021/16)*u^3*(1-u)^4+(138725762181/320)*u^4*(1-u)^3+(1272900027489/6400)*u^5*(1-u)^2+(2451574551681/51200)*u^6*(1-u)^1+(479790720963/102400)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive3_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3R_row3 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row3 p = (479790720963/102400)*u^0*(1-u)^7+(5172456036861/204800)*u^1*(1-u)^6+(4558032568263/81920)*u^2*(1-u)^5+(10516173011121/163840)*u^3*(1-u)^4+(13537684771629/327680)*u^4*(1-u)^3+(48345943858671/3276800)*u^5*(1-u)^2+(18698510477817/6553600)*u^6*(1-u)^1+(776944376019/2621440)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive3_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3R_row3 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row3 p = (776944376019/2621440)*u^0*(1-u)^7+(265454458839/204800)*u^1*(1-u)^6+(4433510118441/819200)*u^2*(1-u)^5+(369111300891/20480)*u^3*(1-u)^4+(341020805709/10240)*u^4*(1-u)^3+(20910671997/640)*u^5*(1-u)^2+(51761557431/3200)*u^6*(1-u)^1+(1277730207/400)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_nonneg3 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[3] (vertexAffine3R_poly p).eval 32 := by
  rw [vertexAffine3R_exact3]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3R_positive3_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3R_positive3_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3R_positive3_2 p (by linarith) h1

def vertexAffine3R_row4 (p : ℚ) : ℚ := (358619904/125)+(-772983504/125)*p^1+(-118780776/5)*p^2+10253376*p^3+251000880*p^4+(-463284240/1)*p^5+295313880*p^6+(-66087840/1)*p^7

private theorem vertexAffine3R_exact4 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[4] (vertexAffine3R_poly p).eval 32 = vertexAffine3R_row4 p := by
  have H := clearedMoment_forward_eval 6 4 32 vertexAffine3R_f vertexAffine3R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3R_poly,H]
  norm_num [vertexAffine3R_f,vertexAffine3R_Y,vertexAffine3R_row4,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3R_positive4_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3R_row4 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row4 p = (358619904/125)*u^0*(1-u)^7+(2317093452/125)*u^1*(1-u)^6+(12371895531/250)*u^2*(1-u)^5+(139920957/2)*u^3*(1-u)^4+(22507177659/400)*u^4*(1-u)^3+(205290290391/8000)*u^5*(1-u)^2+(392487214239/64000)*u^6*(1-u)^1+(19025668143/32000)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive4_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3R_row4 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row4 p = (19025668143/32000)*u^0*(1-u)^7+(406590847767/128000)*u^1*(1-u)^6+(22115687811/3200)*u^2*(1-u)^5+(801285057897/102400)*u^3*(1-u)^4+(500514128199/102400)*u^4*(1-u)^3+(3399046397937/2048000)*u^5*(1-u)^2+(305237196531/1024000)*u^6*(1-u)^1+(49739406543/1638400)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive4_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3R_row4 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row4 p = (49739406543/1638400)*u^0*(1-u)^7+(519930442881/4096000)*u^1*(1-u)^6+(80999460513/128000)*u^2*(1-u)^5+(119012753043/51200)*u^3*(1-u)^4+(28271807043/6400)*u^4*(1-u)^3+(13975537827/3200)*u^5*(1-u)^2+(2165703441/1000)*u^6*(1-u)^1+(427549041/1000)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_nonneg4 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[4] (vertexAffine3R_poly p).eval 32 := by
  rw [vertexAffine3R_exact4]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3R_positive4_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3R_positive4_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3R_positive4_2 p (by linarith) h1

def vertexAffine3R_row5 (p : ℚ) : ℚ := (34346736/125)+(-76610136/125)*p^1+(-11529144/5)*p^2+1624680*p^3+22199760*p^4+(-42051600/1)*p^5+26880120*p^6+(-6000960/1)*p^7

private theorem vertexAffine3R_exact5 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[5] (vertexAffine3R_poly p).eval 32 = vertexAffine3R_row5 p := by
  have H := clearedMoment_forward_eval 6 5 32 vertexAffine3R_f vertexAffine3R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3R_poly,H]
  norm_num [vertexAffine3R_f,vertexAffine3R_Y,vertexAffine3R_row5,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3R_positive5_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3R_row5 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row5 p = (34346736/125)*u^0*(1-u)^7+(221274618/125)*u^1*(1-u)^6+(1176703929/250)*u^2*(1-u)^5+(52988769/8)*u^3*(1-u)^4+(2119919181/400)*u^4*(1-u)^3+(19217645919/8000)*u^5*(1-u)^2+(36457633251/64000)*u^6*(1-u)^1+(3499071849/64000)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive5_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3R_row5 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row5 p = (3499071849/64000)*u^0*(1-u)^7+(18511437789/64000)*u^1*(1-u)^6+(31765669659/51200)*u^2*(1-u)^5+(17588642487/25600)*u^3*(1-u)^4+(84623424507/204800)*u^4*(1-u)^3+(133853934429/1024000)*u^5*(1-u)^2+(84953168841/4096000)*u^6*(1-u)^1+(103419441/51200)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive5_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3R_row5 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row5 p = (103419441/51200)*u^0*(1-u)^7+(30876605079/4096000)*u^1*(1-u)^6+(26369544393/512000)*u^2*(1-u)^5+(11013677937/51200)*u^3*(1-u)^4+(1352928381/3200)*u^4*(1-u)^3+(1350724293/3200)*u^5*(1-u)^2+(419786613/2000)*u^6*(1-u)^1+(41453019/1000)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_nonneg5 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[5] (vertexAffine3R_poly p).eval 32 := by
  rw [vertexAffine3R_exact5]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3R_positive5_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3R_positive5_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3R_positive5_2 p (by linarith) h1

def vertexAffine3R_row6 (p : ℚ) : ℚ := (424854/25)+(-980154/25)*p^1+(-143856/1)*p^2+136080*p^3+1270080*p^4+(-2471040/1)*p^5+1584000*p^6+(-352800/1)*p^7

private theorem vertexAffine3R_exact6 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[6] (vertexAffine3R_poly p).eval 32 = vertexAffine3R_row6 p := by
  have H := clearedMoment_forward_eval 6 6 32 vertexAffine3R_f vertexAffine3R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3R_poly,H]
  norm_num [vertexAffine3R_f,vertexAffine3R_Y,vertexAffine3R_row6,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3R_positive6_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3R_row6 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row6 p = (424854/25)*u^0*(1-u)^7+(5457879/50)*u^1*(1-u)^6+(7226928/25)*u^2*(1-u)^5+(1619775/4)*u^3*(1-u)^4+(6446421/20)*u^4*(1-u)^3+(29034477/200)*u^5*(1-u)^2+(27315279/800)*u^6*(1-u)^1+(41487111/12800)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive6_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3R_row6 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row6 p = (41487111/12800)*u^0*(1-u)^7+(434184867/25600)*u^1*(1-u)^6+(366494031/10240)*u^2*(1-u)^5+(790341147/20480)*u^3*(1-u)^4+(905060673/40960)*u^4*(1-u)^3+(2576489337/409600)*u^5*(1-u)^2+(639577449/819200)*u^6*(1-u)^1+(21924153/327680)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive6_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3R_row6 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row6 p = (21924153/327680)*u^0*(1-u)^7+(63883953/409600)*u^1*(1-u)^6+(260265177/102400)*u^2*(1-u)^5+(65005209/5120)*u^3*(1-u)^4+(33257043/1280)*u^4*(1-u)^3+(8400591/320)*u^5*(1-u)^2+(5241807/400)*u^6*(1-u)^1+(259083/100)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_nonneg6 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[6] (vertexAffine3R_poly p).eval 32 := by
  rw [vertexAffine3R_exact6]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3R_positive6_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3R_positive6_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine3R_positive6_2 p (by linarith) h1

def vertexAffine3R_row7 (p : ℚ) : ℚ := (63693/125)+(-151893/125)*p^1+(-21672/5)*p^2+5040*p^3+35280*p^4+(-70560/1)*p^5+45360*p^6+(-10080/1)*p^7

private theorem vertexAffine3R_exact7 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[7] (vertexAffine3R_poly p).eval 32 = vertexAffine3R_row7 p := by
  have H := clearedMoment_forward_eval 6 7 32 vertexAffine3R_f vertexAffine3R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine3R_poly,H]
  norm_num [vertexAffine3R_f,vertexAffine3R_Y,vertexAffine3R_row7,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine3R_positive7_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine3R_row7 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row7 p = (63693/125)*u^0*(1-u)^7+(1631511/500)*u^1*(1-u)^6+(1075851/125)*u^2*(1-u)^5+(24003/2)*u^3*(1-u)^4+(3800853/400)*u^4*(1-u)^3+(17006661/4000)*u^5*(1-u)^2+(31721319/32000)*u^6*(1-u)^1+(5950287/64000)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive7_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine3R_row7 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row7 p = (5950287/64000)*u^0*(1-u)^7+(61513389/128000)*u^1*(1-u)^6+(50948667/51200)*u^2*(1-u)^5+(106345449/102400)*u^3*(1-u)^4+(114017841/204800)*u^4*(1-u)^3+(272943279/2048000)*u^5*(1-u)^2+(31782933/4096000)*u^6*(1-u)^1+(279531/1638400)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive7_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (25/64)) :
    0 ≤ vertexAffine3R_row7 p := by
  let u := (p-(3/8))/(1/64)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row7 p = (279531/1638400)*u^0*(1-u)^7+(24486399/65536000)*u^1*(1-u)^6+(36627507/524288000)*u^2*(1-u)^5+(599543343/838860800)*u^3*(1-u)^4+(24563669697/6710886400)*u^4*(1-u)^3+(57654863973/10737418240)*u^5*(1-u)^2+(7119529588017/2147483648000)*u^6*(1-u)^1+(13025143616121/17179869184000)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive7_3 (p : ℚ) (h0 : (25/64) ≤ p) (h1 : p ≤ (13/32)) :
    0 ≤ vertexAffine3R_row7 p := by
  let u := (p-(25/64))/(1/64)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row7 p = (13025143616121/17179869184000)*u^0*(1-u)^7+(62697886960779/8589934592000)*u^1*(1-u)^6+(125721251415333/4294967296000)*u^2*(1-u)^5+(5446304197047/85899345920)*u^3*(1-u)^4+(17252606736351/214748364800)*u^4*(1-u)^3+(32078190601233/536870912000)*u^5*(1-u)^2+(6503055527367/268435456000)*u^6*(1-u)^1+(555902572869/134217728000)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive7_4 (p : ℚ) (h0 : (13/32) ≤ p) (h1 : p ≤ (7/16)) :
    0 ≤ vertexAffine3R_row7 p := by
  let u := (p-(13/32))/(1/32)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row7 p = (555902572869/134217728000)*u^0*(1-u)^7+(2585449251441/67108864000)*u^1*(1-u)^6+(5022194345217/33554432000)*u^2*(1-u)^5+(211626302517/671088640)*u^3*(1-u)^4+(654652052019/1677721600)*u^4*(1-u)^3+(1192600001187/4194304000)*u^5*(1-u)^2+(237517778043/2097152000)*u^6*(1-u)^1+(19989240831/1048576000)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_positive7_5 (p : ℚ) (h0 : (7/16) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine3R_row7 p := by
  let u := (p-(7/16))/(1/16)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine3R_row7 p = (19989240831/1048576000)*u^0*(1-u)^7+(11391017463/65536000)*u^1*(1-u)^6+(10863226773/16384000)*u^2*(1-u)^5+(28138131/20480)*u^3*(1-u)^4+(85714461/51200)*u^4*(1-u)^3+(19236231/16000)*u^5*(1-u)^2+(1888677/4000)*u^6*(1-u)^1+(19593/250)*u^7*(1-u)^0 := by dsimp [vertexAffine3R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine3R_nonneg7 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[7] (vertexAffine3R_poly p).eval 32 := by
  rw [vertexAffine3R_exact7]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine3R_positive7_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine3R_positive7_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      by_cases h_2 : p ≤ (25/64)
      · exact vertexAffine3R_positive7_2 p (by linarith) h_2
      · have hL_2 : (25/64) ≤ p := by linarith
        by_cases h_3 : p ≤ (13/32)
        · exact vertexAffine3R_positive7_3 p (by linarith) h_3
        · have hL_3 : (13/32) ≤ p := by linarith
          by_cases h_4 : p ≤ (7/16)
          · exact vertexAffine3R_positive7_4 p (by linarith) h_4
          · have hL_4 : (7/16) ≤ p := by linarith
            exact vertexAffine3R_positive7_5 p (by linarith) h1

theorem vertexAffine3R_high (p : ℚ) (hp0 : 0 ≤ p) (hp : p ≤ 1/2) (n : ℕ) (hn : 32 ≤ n) :
    0 ≤ (vertexAffine3R_poly p).eval (n : ℚ) := by
  apply polynomial_eval_nonneg_of_forward (d:=7) (n₀:=32) (by exact natDegree_clearedMomentPoly _ _ _ _ _) hn
  intro s hs
  interval_cases s
  · exact vertexAffine3R_nonneg0 p hp0 hp
  · exact vertexAffine3R_nonneg1 p hp0 hp
  · exact vertexAffine3R_nonneg2 p hp0 hp
  · exact vertexAffine3R_nonneg3 p hp0 hp
  · exact vertexAffine3R_nonneg4 p hp0 hp
  · exact vertexAffine3R_nonneg5 p hp0 hp
  · exact vertexAffine3R_nonneg6 p hp0 hp
  · exact vertexAffine3R_nonneg7 p hp0 hp

#print axioms vertexAffine3R_high

end HTTrees.ForestAnalytic
