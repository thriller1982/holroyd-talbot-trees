module

public import HTTrees.ClearedMomentForward

@[expose] public section

namespace HTTrees.ForestAnalytic

open scoped Polynomial

def vertexAffine4L_f : ℕ → ℚ
  | 0 => (443/5000)
  | 1 => (-3/25)
  | 2 => (-1/1)
  | 3 => 1
  | 4 => 2
  | 5 => 3
  | 6 => (-8/1)
  | 7 => 5
  | 8 => (-1/1)
  | _ => 0

def vertexAffine4L_Y : ℕ → ℚ
  | 0 => 35/100
  | _ => 0

noncomputable def vertexAffine4L_poly (p : ℚ) : ℚ[X] := clearedMomentPoly 8 vertexAffine4L_f vertexAffine4L_Y 1 p

def vertexAffine4L_row0 (p : ℚ) : ℚ := (6942057804864/5)+(-12022034144256/5)*p^1+(-14505455333376/1)*p^2+27721019359232*p^3+(-15063878467584/1)*p^4+173890777120768*p^5+(-454553568804864/1)*p^6+453411107504128*p^7+(-204509162766336/1)*p^8+35184372088832*p^9

private theorem vertexAffine4L_exact0 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[0] (vertexAffine4L_poly p).eval 32 = vertexAffine4L_row0 p := by
  have H := clearedMoment_forward_eval 8 0 32 vertexAffine4L_f vertexAffine4L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4L_poly,H]
  norm_num [vertexAffine4L_f,vertexAffine4L_Y,vertexAffine4L_row0,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4L_positive0_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4L_row0 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row0 p = (6942057804864/5)*u^0*(1-u)^9+(59473011707712/5)*u^1*(1-u)^8+(221337057894912/5)*u^2*(1-u)^7+(469413637694464/5)*u^3*(1-u)^6+124779753243264*u^4*(1-u)^5+(537523831919744/5)*u^5*(1-u)^4+(299384318144512/5)*u^6*(1-u)^3+(103679398702592/5)*u^7*(1-u)^2+(20219731078464/5)*u^8*(1-u)^1+338544440640*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive0_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4L_row0 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row0 p = 338544440640*u^0*(1-u)^9+(12741884203968/5)*u^1*(1-u)^8+(41711961664064/5)*u^2*(1-u)^7+(77700597461824/5)*u^3*(1-u)^6+(90481367208128/5)*u^4*(1-u)^5+13631254623168*u^5*(1-u)^4+(33262080611008/5)*u^6*(1-u)^3+(10270044425664/5)*u^7*(1-u)^2+(1892493010944/5)*u^8*(1-u)^1+(171826800768/5)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive0_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4L_row0 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row0 p = (171826800768/5)*u^0*(1-u)^9+240077880576*u^1*(1-u)^8+(4733215561152/5)*u^2*(1-u)^7+(14026934238656/5)*u^3*(1-u)^6+(30260998984896/5)*u^4*(1-u)^5+(44182454915008/5)*u^5*(1-u)^4+8357194071616*u^6*(1-u)^3+(24441589110592/5)*u^7*(1-u)^2+(8035836843456/5)*u^8*(1-u)^1+(1136482191936/5)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_nonneg0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[0] (vertexAffine4L_poly p).eval 32 := by
  rw [vertexAffine4L_exact0]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4L_positive0_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4L_positive0_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4L_positive0_2 p (by linarith) h1

def vertexAffine4L_row1 (p : ℚ) : ℚ := (61736348995776/125)+(-111054184653312/125)*p^1+(-25628983499304/5)*p^2+9769432933468*p^3+(-2498114910114/1)*p^4+50688575723771*p^5+(-142918257693606/1)*p^6+144951831892952*p^7+(-65521291935936/1)*p^8+11227112313121*p^9

private theorem vertexAffine4L_exact1 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[1] (vertexAffine4L_poly p).eval 32 = vertexAffine4L_row1 p := by
  have H := clearedMoment_forward_eval 8 1 32 vertexAffine4L_f vertexAffine4L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4L_poly,H]
  norm_num [vertexAffine4L_f,vertexAffine4L_Y,vertexAffine4L_row1,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4L_positive1_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4L_row1 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row1 p = (61736348995776/125)*u^0*(1-u)^9+(527863594798656/125)*u^1*(1-u)^8+(3920709815647299/250)*u^2*(1-u)^7+(2654232281437787/80)*u^3*(1-u)^6+(703531024226383299/16000)*u^4*(1-u)^5+(4833330400576853959/128000)*u^5*(1-u)^4+(5364365526333747793/256000)*u^6*(1-u)^3+(925021222982918023/128000)*u^7*(1-u)^2+(71819646884935911/51200)*u^8*(1-u)^1+(3827560506304254237/32768000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive1_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4L_row1 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row1 p = (3827560506304254237/32768000)*u^0*(1-u)^9+(57379559663855881359/65536000)*u^1*(1-u)^8+(93446315243397448429/32768000)*u^2*(1-u)^7+(69205494304051622879/13107200)*u^3*(1-u)^6+(1599853946203330854803/262144000)*u^4*(1-u)^5+(2388584067774037429497/524288000)*u^5*(1-u)^4+(1153539304447061245817/524288000)*u^6*(1-u)^3+(705042099208719235863/1048576000)*u^7*(1-u)^2+(206957337878967201441/1677721600)*u^8*(1-u)^1+(190145726103229062327/16777216000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive1_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4L_row1 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row1 p = (190145726103229062327/16777216000)*u^0*(1-u)^9+(338262422767112776869/4194304000)*u^1*(1-u)^8+(86695063837027195599/262144000)*u^2*(1-u)^7+(66413601552241457957/65536000)*u^3*(1-u)^6+(2907585056558832777/1310720)*u^4*(1-u)^5+(26608775610923003219/8192000)*u^5*(1-u)^4+(3140217156059970299/1024000)*u^6*(1-u)^3+(457764261093486361/256000)*u^7*(1-u)^2+(150005058431809887/256000)*u^8*(1-u)^1+(1057454359934553/12800)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_nonneg1 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[1] (vertexAffine4L_poly p).eval 32 := by
  rw [vertexAffine4L_exact1]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4L_positive1_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4L_positive1_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4L_positive1_2 p (by linarith) h1

def vertexAffine4L_row2 (p : ℚ) : ℚ := (18767439307008/125)+(-7004974244832/25)*p^1+(-1549329249168/1)*p^2+2973332461192*p^3+(-84170696220/1)*p^4+12567708807466*p^5+(-38580632184756/1)*p^6+39808379357008*p^7+(-18035446531200/1)*p^8+3078396051390*p^9

private theorem vertexAffine4L_exact2 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[2] (vertexAffine4L_poly p).eval 32 = vertexAffine4L_row2 p := by
  have H := clearedMoment_forward_eval 8 2 32 vertexAffine4L_f vertexAffine4L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4L_poly,H]
  norm_num [vertexAffine4L_f,vertexAffine4L_Y,vertexAffine4L_row2,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4L_positive2_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4L_row2 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row2 p = (18767439307008/125)*u^0*(1-u)^9+(160150735957032/125)*u^1*(1-u)^8+(593473937844843/125)*u^2*(1-u)^7+(10018953198951541/1000)*u^3*(1-u)^6+(105917757850238277/8000)*u^4*(1-u)^5+(725276358869778121/64000)*u^5*(1-u)^4+(801961970409541743/128000)*u^6*(1-u)^3+(137698131237602641/64000)*u^7*(1-u)^2+(53190609809011173/128000)*u^8*(1-u)^1+(563716588591769571/16384000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive2_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4L_row2 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row2 p = (563716588591769571/16384000)*u^0*(1-u)^9+(8411949836424348273/32768000)*u^1*(1-u)^8+(13623335741819323411/16384000)*u^2*(1-u)^7+(50101733561899861413/32768000)*u^3*(1-u)^6+(229665196509029534573/131072000)*u^4*(1-u)^5+(339214122410730696711/262144000)*u^5*(1-u)^4+(161683907993336391559/262144000)*u^6*(1-u)^3+(97458052348013043177/524288000)*u^7*(1-u)^2+(141918208048208613339/4194304000)*u^8*(1-u)^1+(26381329348716122697/8388608000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive2_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4L_row2 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row2 p = (26381329348716122697/8388608000)*u^0*(1-u)^9+(47756878045118245467/2097152000)*u^1*(1-u)^8+(12763400097510230193/131072000)*u^2*(1-u)^7+(10137864803541649243/32768000)*u^3*(1-u)^6+(11284959295407272991/16384000)*u^4*(1-u)^5+(4151197105851858989/4096000)*u^5*(1-u)^4+(489822321239702277/512000)*u^6*(1-u)^3+(71264645934828007/128000)*u^7*(1-u)^2+(23295673190651553/128000)*u^8*(1-u)^1+(819091896037443/32000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_nonneg2 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[2] (vertexAffine4L_poly p).eval 32 := by
  rw [vertexAffine4L_exact2]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4L_positive2_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4L_positive2_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4L_positive2_2 p (by linarith) h1

def vertexAffine4L_row3 (p : ℚ) : ℚ := (4806427868928/125)+(-9296294469984/125)*p^1+(-1973596923288/5)*p^2+768302343288*p^3+111957401586*p^4+2606339044896*p^5+(-8811979247550/1)*p^6+9255185152242*p^7+(-4203201519756/1)*p^8+714741489510*p^9

private theorem vertexAffine4L_exact3 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[3] (vertexAffine4L_poly p).eval 32 = vertexAffine4L_row3 p := by
  have H := clearedMoment_forward_eval 8 3 32 vertexAffine4L_f vertexAffine4L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4L_poly,H]
  norm_num [vertexAffine4L_f,vertexAffine4L_Y,vertexAffine4L_row3,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4L_positive3_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4L_row3 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row3 p = (4806427868928/125)*u^0*(1-u)^9+(40933777202856/125)*u^1*(1-u)^8+(60542027659521/50)*u^2*(1-u)^7+(2548642030926687/1000)*u^3*(1-u)^6+(53729452754580981/16000)*u^4*(1-u)^5+(45836035117192749/16000)*u^5*(1-u)^4+(403912540516608573/256000)*u^6*(1-u)^3+(110472409994601213/204800)*u^7*(1-u)^2+(212254617698148981/2048000)*u^8*(1-u)^1+(139727723981078079/16384000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive3_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4L_row3 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row3 p = (139727723981078079/16384000)*u^0*(1-u)^9+(414922321180783257/6553600)*u^1*(1-u)^8+(3339172192848197571/16384000)*u^2*(1-u)^7+(12185103726870956661/32768000)*u^3*(1-u)^6+(55300493838657719769/131072000)*u^4*(1-u)^5+(80623189686177088419/262144000)*u^5*(1-u)^4+(1511838231224648967/10485760)*u^6*(1-u)^3+(22356983959703727057/524288000)*u^7*(1-u)^2+(32143043903618328903/4194304000)*u^8*(1-u)^1+(6044142045688187301/8388608000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive3_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4L_row3 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row3 p = (6044142045688187301/8388608000)*u^0*(1-u)^9+(11127117253787678403/2097152000)*u^1*(1-u)^8+(155852182045759437/6553600)*u^2*(1-u)^7+(644643986607296757/8192000)*u^3*(1-u)^6+(2927547887711345337/16384000)*u^4*(1-u)^5+(1084377206397380607/4096000)*u^5*(1-u)^4+(64060591926111339/256000)*u^6*(1-u)^3+(1862424557091597/12800)*u^7*(1-u)^2+(6077985379847553/128000)*u^8*(1-u)^1+(213305803657191/32000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_nonneg3 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[3] (vertexAffine4L_poly p).eval 32 := by
  rw [vertexAffine4L_exact3]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4L_positive3_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4L_positive3_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4L_positive3_2 p (by linarith) h1

def vertexAffine4L_row4 (p : ℚ) : ℚ := (1017262141056/125)+(-2037141398016/125)*p^1+(-415596383712/5)*p^2+164971713024*p^3+45314267496*p^4+442014699672*p^5+(-1669923963960/1)*p^6+1786285170936*p^7+(-813264789456/1)*p^8+137793060720*p^9

private theorem vertexAffine4L_exact4 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[4] (vertexAffine4L_poly p).eval 32 = vertexAffine4L_row4 p := by
  have H := clearedMoment_forward_eval 8 4 32 vertexAffine4L_f vertexAffine4L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4L_poly,H]
  norm_num [vertexAffine4L_f,vertexAffine4L_Y,vertexAffine4L_row4,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4L_positive4_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4L_row4 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row4 p = (1017262141056/125)*u^0*(1-u)^9+69168591360*u^1*(1-u)^8+(31897784932434/125)*u^2*(1-u)^7+(66966654992742/125)*u^3*(1-u)^6+(2815157831342649/4000)*u^4*(1-u)^5+(9573743505526203/16000)*u^5*(1-u)^4+(4201722583964577/12800)*u^6*(1-u)^3+(28597434536834367/256000)*u^7*(1-u)^2+(10928253250030587/512000)*u^8*(1-u)^1+(3573048333844143/2048000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive4_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4L_row4 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row4 p = (3573048333844143/2048000)*u^0*(1-u)^9+(52759292013669513/4096000)*u^1*(1-u)^8+(84333706114310229/2048000)*u^2*(1-u)^7+(305021933470381491/4096000)*u^3*(1-u)^6+(273625478561126841/3276800)*u^4*(1-u)^5+(1963217090371041003/32768000)*u^5*(1-u)^4+(900967012443181989/32768000)*u^6*(1-u)^3+(519282717758227683/65536000)*u^7*(1-u)^2+(731657304983700783/524288000)*u^8*(1-u)^1+(1113659214009021/8388608)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive4_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4L_row4 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row4 p = (1113659214009021/8388608)*u^0*(1-u)^9+(260604655388223921/262144000)*u^1*(1-u)^8+(154417361775487371/32768000)*u^2*(1-u)^7+(133941578438046609/8192000)*u^3*(1-u)^6+(19455450901184973/512000)*u^4*(1-u)^5+(2908745514754881/51200)*u^5*(1-u)^4+(6892519980953637/128000)*u^6*(1-u)^3+(1002073982569239/32000)*u^7*(1-u)^2+(163361642553327/16000)*u^8*(1-u)^1+(5725520044011/4000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_nonneg4 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[4] (vertexAffine4L_poly p).eval 32 := by
  rw [vertexAffine4L_exact4]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4L_positive4_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4L_positive4_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4L_positive4_2 p (by linarith) h1

def vertexAffine4L_row5 (p : ℚ) : ℚ := (34640532864/25)+(-71761826016/25)*p^1+(-14080263312/1)*p^2+28605116880*p^3+10493078040*p^4+59399524800*p^5+(-255521472360/1)*p^6+278522286840*p^7+(-127135144080/1)*p^8+21465428040*p^9

private theorem vertexAffine4L_exact5 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[5] (vertexAffine4L_poly p).eval 32 = vertexAffine4L_row5 p := by
  have H := clearedMoment_forward_eval 8 5 32 vertexAffine4L_f vertexAffine4L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4L_poly,H]
  norm_num [vertexAffine4L_f,vertexAffine4L_Y,vertexAffine4L_row5,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4L_positive5_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4L_row5 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row5 p = (34640532864/25)*u^0*(1-u)^9+(293824339272/25)*u^1*(1-u)^8+(1081535119647/25)*u^2*(1-u)^7+(9058571889081/100)*u^3*(1-u)^6+(18983045721951/160)*u^4*(1-u)^5+(80417364780813/800)*u^5*(1-u)^4+(703022373975099/12800)*u^6*(1-u)^3+(952361717678091/51200)*u^7*(1-u)^2+(361793785941699/102400)*u^8*(1-u)^1+(46972259250741/163840)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive5_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4L_row5 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row5 p = (46972259250741/163840)*u^0*(1-u)^9+(3446904711316443/1638400)*u^1*(1-u)^8+(5467110142060917/819200)*u^2*(1-u)^7+(19572313162592499/1638400)*u^3*(1-u)^6+(86572097894653887/6553600)*u^4*(1-u)^5+(24363042746525217/2621440)*u^5*(1-u)^4+(54368930972988489/13107200)*u^6*(1-u)^3+(30205602754958679/26214400)*u^7*(1-u)^2+(41203119762578817/209715200)*u^8*(1-u)^1+(7939480171124403/419430400)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive5_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4L_row5 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row5 p = (7939480171124403/419430400)*u^0*(1-u)^9+(3025220177754081/20971520)*u^1*(1-u)^8+(601708899060021/819200)*u^2*(1-u)^7+(552773961988797/204800)*u^3*(1-u)^6+(5282703449603703/819200)*u^4*(1-u)^5+(1997071672390881/204800)*u^5*(1-u)^4+(23761046746419/2560)*u^6*(1-u)^3+(17292112446321/3200)*u^7*(1-u)^2+(11273566099911/6400)*u^8*(1-u)^1+(394794354609/1600)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_nonneg5 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[5] (vertexAffine4L_poly p).eval 32 := by
  rw [vertexAffine4L_exact5]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4L_positive5_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4L_positive5_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4L_positive5_2 p (by linarith) h1

def vertexAffine4L_row6 (p : ℚ) : ℚ := (22802040576/125)+(-48825929952/125)*p^1+(-9219586464/5)*p^2+3844627200*p^3+1651737600*p^4+6037627680*p^5+(-30334268160/1)*p^6+33711793920*p^7+(-15429294720/1)*p^8+2596255200*p^9

private theorem vertexAffine4L_exact6 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[6] (vertexAffine4L_poly p).eval 32 = vertexAffine4L_row6 p := by
  have H := clearedMoment_forward_eval 8 6 32 vertexAffine4L_f vertexAffine4L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4L_poly,H]
  norm_num [vertexAffine4L_f,vertexAffine4L_Y,vertexAffine4L_row6,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4L_positive6_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4L_row6 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row6 p = (22802040576/125)*u^0*(1-u)^9+(193011882696/125)*u^1*(1-u)^8+(708815996982/125)*u^2*(1-u)^7+(296051941854/25)*u^3*(1-u)^6+(1932837149898/125)*u^4*(1-u)^5+(52217995000437/4000)*u^5*(1-u)^4+(14206087380771/2000)*u^6*(1-u)^3+(19147332076083/8000)*u^7*(1-u)^2+(5782519104867/12800)*u^8*(1-u)^1+(37239197369571/1024000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive6_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4L_row6 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row6 p = (37239197369571/1024000)*u^0*(1-u)^9+(542856800589057/2048000)*u^1*(1-u)^8+(853480443033747/1024000)*u^2*(1-u)^7+(603871318081233/409600)*u^3*(1-u)^6+(13133250216327789/8192000)*u^4*(1-u)^5+(18029453063837751/16384000)*u^5*(1-u)^4+(7751496424726791/16384000)*u^6*(1-u)^3+(4078671018382809/32768000)*u^7*(1-u)^2+(1053376030287711/52428800)*u^8*(1-u)^1+(1030263335523801/524288000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive6_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4L_row6 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row6 p = (1030263335523801/524288000)*u^0*(1-u)^9+(2002744934137827/131072000)*u^1*(1-u)^8+(704320183804977/8192000)*u^2*(1-u)^7+(695821211235351/2048000)*u^3*(1-u)^6+(171870307961427/204800)*u^4*(1-u)^5+(329433702671997/256000)*u^5*(1-u)^4+(39420102369717/32000)*u^6*(1-u)^3+(5749671665403/8000)*u^7*(1-u)^2+(1875095228241/8000)*u^8*(1-u)^1+(2625738003/80)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_nonneg6 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[6] (vertexAffine4L_poly p).eval 32 := by
  rw [vertexAffine4L_exact6]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4L_positive6_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4L_positive6_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4L_positive6_2 p (by linarith) h1

def vertexAffine4L_row7 (p : ℚ) : ℚ := (2178425088/125)+(-963579456/25)*p^1+(-175189392/1)*p^2+375555600*p^3+176299200*p^4+430849440*p^5+(-2621556000/1)*p^6+2972098080*p^7+(-1364005440/1)*p^8+228765600*p^9

private theorem vertexAffine4L_exact7 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[7] (vertexAffine4L_poly p).eval 32 = vertexAffine4L_row7 p := by
  have H := clearedMoment_forward_eval 8 7 32 vertexAffine4L_f vertexAffine4L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4L_poly,H]
  norm_num [vertexAffine4L_f,vertexAffine4L_Y,vertexAffine4L_row7,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4L_positive7_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4L_row7 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row7 p = (2178425088/125)*u^0*(1-u)^9+(18401351472/125)*u^1*(1-u)^8+(67418841483/125)*u^2*(1-u)^7+(561661054353/500)*u^3*(1-u)^6+(731104461297/500)*u^4*(1-u)^5+(4920020053641/4000)*u^5*(1-u)^4+(10661778537291/16000)*u^6*(1-u)^3+(14293853303121/64000)*u^7*(1-u)^2+(5359550033943/128000)*u^8*(1-u)^1+(3421367604081/1024000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive7_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4L_row7 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row7 p = (3421367604081/1024000)*u^0*(1-u)^9+(49500525038643/2048000)*u^1*(1-u)^8+(77047787513781/1024000)*u^2*(1-u)^7+(268797435272163/2048000)*u^3*(1-u)^6+(1145564602043463/8192000)*u^4*(1-u)^5+(1523557106169021/16384000)*u^5*(1-u)^4+(621712980873369/16384000)*u^6*(1-u)^3+(300097555884567/32768000)*u^7*(1-u)^2+(349144754143689/262144000)*u^8*(1-u)^1+(69781609849707/524288000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive7_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4L_row7 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row7 p = (69781609849707/524288000)*u^0*(1-u)^9+(139444867251837/131072000)*u^1*(1-u)^8+(28730317030569/4096000)*u^2*(1-u)^7+(31273152384789/1024000)*u^3*(1-u)^6+(80455436709291/1024000)*u^4*(1-u)^5+(31369857500709/256000)*u^5*(1-u)^4+(945296286543/8000)*u^6*(1-u)^3+(69151770639/1000)*u^7*(1-u)^2+(180617862663/8000)*u^8*(1-u)^1+(6324047793/2000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_nonneg7 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[7] (vertexAffine4L_poly p).eval 32 := by
  rw [vertexAffine4L_exact7]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4L_positive7_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4L_positive7_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4L_positive7_2 p (by linarith) h1

def vertexAffine4L_row8 (p : ℚ) : ℚ := (134387568/125)+(-306762624/125)*p^1+(-53722368/5)*p^2+23708160*p^3+11652480*p^4+18829440*p^5+(-146724480/1)*p^6+169787520*p^7+(-78140160/1)*p^8+13063680*p^9

private theorem vertexAffine4L_exact8 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[8] (vertexAffine4L_poly p).eval 32 = vertexAffine4L_row8 p := by
  have H := clearedMoment_forward_eval 8 8 32 vertexAffine4L_f vertexAffine4L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4L_poly,H]
  norm_num [vertexAffine4L_f,vertexAffine4L_Y,vertexAffine4L_row8,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4L_positive8_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4L_row8 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row8 p = (134387568/125)*u^0*(1-u)^9+(1132797456/125)*u^1*(1-u)^8+33123888*u^2*(1-u)^7+(8599933944/125)*u^3*(1-u)^6+(22317822639/250)*u^4*(1-u)^5+(74814940809/1000)*u^5*(1-u)^4+(161396807607/4000)*u^6*(1-u)^3+(43032939453/3200)*u^7*(1-u)^2+(80091045909/32000)*u^8*(1-u)^1+(12658587669/64000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive8_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4L_row8 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row8 p = (12658587669/64000)*u^0*(1-u)^9+(36319955049/25600)*u^1*(1-u)^8+(139708873773/32000)*u^2*(1-u)^7+(479409417963/64000)*u^3*(1-u)^6+(3984304837149/512000)*u^4*(1-u)^5+(5081304226509/1024000)*u^5*(1-u)^4+(11999206863/6400)*u^6*(1-u)^3+(198505666233/512000)*u^7*(1-u)^2+(714149129673/16384000)*u^8*(1-u)^1+(149571447921/32768000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive8_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4L_row8 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row8 p = (149571447921/32768000)*u^0*(1-u)^9+(39499618851/1024000)*u^1*(1-u)^8+(5694939495/16384)*u^2*(1-u)^7+(890121027537/512000)*u^3*(1-u)^6+(602325570609/128000)*u^4*(1-u)^5+(239711973669/32000)*u^5*(1-u)^4+(58310887257/8000)*u^6*(1-u)^3+(1713274983/400)*u^7*(1-u)^2+(350229789/250)*u^8*(1-u)^1+(24540831/125)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_nonneg8 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[8] (vertexAffine4L_poly p).eval 32 := by
  rw [vertexAffine4L_exact8]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4L_positive8_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4L_positive8_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4L_positive8_2 p (by linarith) h1

def vertexAffine4L_row9 (p : ℚ) : ℚ := (4018896/125)+(-9462096/125)*p^1+(-1596672/5)*p^2+725760*p^3+362880*p^4+362880*p^5+(-3991680/1)*p^6+4717440*p^7+(-2177280/1)*p^8+362880*p^9

private theorem vertexAffine4L_exact9 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[9] (vertexAffine4L_poly p).eval 32 = vertexAffine4L_row9 p := by
  have H := clearedMoment_forward_eval 8 9 32 vertexAffine4L_f vertexAffine4L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine4L_poly,H]
  norm_num [vertexAffine4L_f,vertexAffine4L_Y,vertexAffine4L_row9,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine4L_positive9_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine4L_row9 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row9 p = (4018896/125)*u^0*(1-u)^9+(6760908/25)*u^1*(1-u)^8+(123261264/125)*u^2*(1-u)^7+(255306492/125)*u^3*(1-u)^6+(660405879/250)*u^4*(1-u)^5+(2205351603/1000)*u^5*(1-u)^4+(947053863/800)*u^6*(1-u)^3+(6275261727/16000)*u^7*(1-u)^2+(2317511007/32000)*u^8*(1-u)^1+(1449474831/256000)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive9_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine4L_row9 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row9 p = (1449474831/256000)*u^0*(1-u)^9+(20595732381/512000)*u^1*(1-u)^8+(31267979883/256000)*u^2*(1-u)^7+(105184357677/512000)*u^3*(1-u)^6+(16933164129/81920)*u^4*(1-u)^5+(509623032051/4096000)*u^5*(1-u)^4+(170147020743/4096000)*u^6*(1-u)^3+(49318013241/8192000)*u^7*(1-u)^2+(5050128951/65536000)*u^8*(1-u)^1+(495280737/26214400)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_positive9_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine4L_row9 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine4L_row9 p = (495280737/26214400)*u^0*(1-u)^9+(8618752107/32768000)*u^1*(1-u)^8+(7688173563/1024000)*u^2*(1-u)^7+(11983290417/256000)*u^3*(1-u)^6+(34614072549/256000)*u^4*(1-u)^5+(2824345503/12800)*u^5*(1-u)^4+(434117313/2000)*u^6*(1-u)^3+(64106721/500)*u^7*(1-u)^2+(84078729/2000)*u^8*(1-u)^1+(2948967/500)*u^9*(1-u)^0 := by dsimp [vertexAffine4L_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine4L_nonneg9 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[9] (vertexAffine4L_poly p).eval 32 := by
  rw [vertexAffine4L_exact9]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine4L_positive9_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine4L_positive9_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine4L_positive9_2 p (by linarith) h1

theorem vertexAffine4L_high (p : ℚ) (hp0 : 0 ≤ p) (hp : p ≤ 1/2) (n : ℕ) (hn : 32 ≤ n) :
    0 ≤ (vertexAffine4L_poly p).eval (n : ℚ) := by
  apply polynomial_eval_nonneg_of_forward (d:=9) (n₀:=32) (by exact natDegree_clearedMomentPoly _ _ _ _ _) hn
  intro s hs
  interval_cases s
  · exact vertexAffine4L_nonneg0 p hp0 hp
  · exact vertexAffine4L_nonneg1 p hp0 hp
  · exact vertexAffine4L_nonneg2 p hp0 hp
  · exact vertexAffine4L_nonneg3 p hp0 hp
  · exact vertexAffine4L_nonneg4 p hp0 hp
  · exact vertexAffine4L_nonneg5 p hp0 hp
  · exact vertexAffine4L_nonneg6 p hp0 hp
  · exact vertexAffine4L_nonneg7 p hp0 hp
  · exact vertexAffine4L_nonneg8 p hp0 hp
  · exact vertexAffine4L_nonneg9 p hp0 hp

#print axioms vertexAffine4L_high

end HTTrees.ForestAnalytic
