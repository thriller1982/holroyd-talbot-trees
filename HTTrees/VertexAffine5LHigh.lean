module

public import HTTrees.ClearedMomentForward

@[expose] public section

namespace HTTrees.ForestAnalytic

open scoped Polynomial

def vertexAffine5L_f : ℕ → ℚ
  | 0 => (911/10000)
  | 1 => (-3/25)
  | 2 => (-1/1)
  | 3 => 1
  | 4 => 2
  | 5 => 0
  | 6 => 6
  | 7 => (-21/1)
  | 8 => 23
  | 9 => (-11/1)
  | 10 => 2
  | _ => 0

def vertexAffine5L_Y : ℕ → ℚ
  | 0 => 35/100
  | _ => 0

noncomputable def vertexAffine5L_poly (p : ℚ) : ℚ[X] := clearedMomentPoly 10 vertexAffine5L_f vertexAffine5L_Y 1 p

def vertexAffine5L_row0 (p : ℚ) : ℚ := (3928582990096128/5)+(-6738443444109312/5)*p^1+(-7881477161435136/1)*p^2+12006733260914688*p^3+32462414997880832*p^4+(-161347038812831744/1)*p^5+604450058812784640*p^6+(-1377056675051077632/1)*p^7+1736434524490825728*p^8+(-1226632764132950016/1)*p^9+460493061898633216*p^10+(-72057594037927936/1)*p^11

private theorem vertexAffine5L_exact0 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[0] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row0 p := by
  have H := clearedMoment_forward_eval 10 0 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row0,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive0_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row0 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row0 p = (3928582990096128/5)*u^0*(1-u)^11+8305960406006016*u^1*(1-u)^10+39352598846413056*u^2*(1-u)^9+110236015227820800*u^3*(1-u)^8+202750141034659328*u^4*(1-u)^7+(1284263407591789056/5)*u^5*(1-u)^6+228401050335994368*u^6*(1-u)^5+142327097034024448*u^7*(1-u)^4+60793634525181696*u^8*(1-u)^3+16918211163843840*u^9*(1-u)^2+(13778249614518528/5)*u^10*(1-u)^1+198808733249280*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive0_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row0 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row0 p = 198808733249280*u^0*(1-u)^11+(9512595685806336/5)*u^1*(1-u)^10+8164759108781568*u^2*(1-u)^9+20706594343517952*u^3*(1-u)^8+34414498441269760*u^4*(1-u)^7+39275970781318656*u^5*(1-u)^6+(156730305701271552/5)*u^6*(1-u)^5+17474147002614272*u^7*(1-u)^4+6676325480912640*u^8*(1-u)^3+1677414423299328*u^9*(1-u)^2+254688631368192*u^10*(1-u)^1+(92479197678336/5)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive0_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row0 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row0 p = (92479197678336/5)*u^0*(1-u)^11+(761099192082432/5)*u^1*(1-u)^10+652726493782272*u^2*(1-u)^9+2087688679281408*u^3*(1-u)^8+5357562897973760*u^4*(1-u)^7+(52273628947284992/5)*u^5*(1-u)^6+(73505536389778944/5)*u^6*(1-u)^5+14442174207470080*u^7*(1-u)^4+9633539122298624*u^8*(1-u)^3+4156827693769728*u^9*(1-u)^2+(5236641015987456/5)*u^10*(1-u)^1+(585618089801472/5)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[0] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact0]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive0_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive0_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5L_positive0_2 p (by linarith) h1

def vertexAffine5L_row1 (p : ℚ) : ℚ := (1861075407050496/5)+(-3289472878277376/5)*p^1+(-3735239054547456/1)*p^2+6121259545499088*p^3+12289040147702728*p^4+(-58976992038604636/1)*p^5+228136722031506294*p^6+(-540515246860139610/1)*p^7+694599028483472412*p^8+(-494305077491467224/1)*p^9+185833269882964262*p^10+(-29026618989525698/1)*p^11

private theorem vertexAffine5L_exact1 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[1] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row1 p := by
  have H := clearedMoment_forward_eval 10 1 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row1,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive1_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row1 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row1 p = (1861075407050496/5)*u^0*(1-u)^11+(19649461257986112/5)*u^1*(1-u)^10+18593640597507552*u^2*(1-u)^9+(208034988675031005/4)*u^3*(1-u)^8+(3056096423334433721/32)*u^4*(1-u)^7+(154586089122670254117/1280)*u^5*(1-u)^6+(1097475259870347698007/10240)*u^6*(1-u)^5+(545860402541284838479/8192)*u^7*(1-u)^4+(465118945112388741903/16384)*u^8*(1-u)^3+(258126172728235205079/32768)*u^9*(1-u)^2+(3352566787336106961183/2621440)*u^10*(1-u)^1+(963992096780634446679/10485760)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive1_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row1 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row1 p = (963992096780634446679/10485760)*u^0*(1-u)^11+(3680294408883301779135/4194304)*u^1*(1-u)^10+(31493689739823296277885/8388608)*u^2*(1-u)^9+(159192120634651311980625/16777216)*u^3*(1-u)^8+(263523908986039212301175/16777216)*u^4*(1-u)^7+(2993536566273207855774423/167772160)*u^5*(1-u)^6+(950487411946061415639885/67108864)*u^6*(1-u)^5+(1053148030522749249580625/134217728)*u^7*(1-u)^4+(1598659700151840452076471/536870912)*u^8*(1-u)^3+(798314968733902816270779/1073741824)*u^9*(1-u)^2+(1208569563480882038548221/10737418240)*u^10*(1-u)^1+(35303481273666202595901/4294967296)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive1_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row1 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row1 p = (35303481273666202595901/4294967296)*u^0*(1-u)^11+(366560953285379552113167/5368709120)*u^1*(1-u)^10+(80716827955944970487223/268435456)*u^2*(1-u)^9+(66765419660033746968777/67108864)*u^3*(1-u)^8+(21901144719373568743361/8388608)*u^4*(1-u)^7+(10771407110303289870847/2097152)*u^5*(1-u)^6+(18938600237423243255043/2621440)*u^6*(1-u)^5+(927731627893229417113/131072)*u^7*(1-u)^4+(308327438858147013073/65536)*u^8*(1-u)^3+(33143792755447366767/16384)*u^9*(1-u)^2+(2080962789073287147/4096)*u^10*(1-u)^1+(290062828339197417/5120)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg1 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[1] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact1]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive1_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive1_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5L_positive1_2 p (by linarith) h1

def vertexAffine5L_row2 (p : ℚ) : ℚ := 153605274758208+(-279627638969664/1)*p^1+(-1539693875094912/1)*p^2+2666448407788928*p^3+4149087621500912*p^4+(-18912309997093224/1)*p^5+75309034831064532*p^6+(-186085132764605772/1)*p^7+243892647995247048*p^8+(-174881501135970896/1)*p^9+65844721351440820*p^10+(-10266855259085436/1)*p^11

private theorem vertexAffine5L_exact2 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[2] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row2 p := by
  have H := clearedMoment_forward_eval 10 2 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row2,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive2_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row2 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row2 p = 153605274758208*u^0*(1-u)^11+1619751112597872*u^1*(1-u)^10+7652990147083848*u^2*(1-u)^9+21374644848326414*u^3*(1-u)^8+(626977819306404351/16)*u^4*(1-u)^7+(6331308388923261851/128)*u^5*(1-u)^6+(44856397103144934853/1024)*u^6*(1-u)^5+(111294147892150047345/4096)*u^7*(1-u)^4+(94583342787576615985/8192)*u^8*(1-u)^3+(52334905303585360137/16384)*u^9*(1-u)^2+(135488229032043816237/262144)*u^10*(1-u)^1+(38809965961171519317/1048576)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive2_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row2 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row2 p = (38809965961171519317/1048576)*u^0*(1-u)^11+(738775960590484872513/2097152)*u^1*(1-u)^10+(6301779606364107162243/4194304)*u^2*(1-u)^9+(31735515812893831723951/8388608)*u^3*(1-u)^8+(52305405539463964263561/8388608)*u^4*(1-u)^7+(118220396680574820753877/16777216)*u^5*(1-u)^6+(186530059188528287818931/33554432)*u^6*(1-u)^5+(205181789354725132807599/67108864)*u^7*(1-u)^4+(308919739592919182974025/268435456)*u^8*(1-u)^3+(153022139695101547485765/536870912)*u^9*(1-u)^2+(46111172772174358403943/1073741824)*u^10*(1-u)^1+(6766609645810849274307/2147483648)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive2_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row2 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row2 p = (6766609645810849274307/2147483648)*u^0*(1-u)^11+(14160766665872491806717/536870912)*u^1*(1-u)^10+(16018485623238668383305/134217728)*u^2*(1-u)^9+(13720916809242343310135/33554432)*u^3*(1-u)^8+(4607598170200305104959/4194304)*u^4*(1-u)^7+(2287802071623207017217/1048576)*u^5*(1-u)^6+(805918266822348040601/262144)*u^6*(1-u)^5+(197106898207609811303/65536)*u^7*(1-u)^4+(65340892504801486383/32768)*u^8*(1-u)^3+(7004469543988951953/8192)*u^9*(1-u)^2+(438619409305552917/2048)*u^10*(1-u)^1+(12198140426414187/512)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg2 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[2] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact2]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive2_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive2_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5L_positive2_2 p (by linarith) h1

def vertexAffine5L_row3 (p : ℚ) : ℚ := (1369088390359872/25)+(-513101919890304/5)*p^1+(-547721478403200/1)*p^2+991418732232264*p^3+1239991448938248*p^4+(-5279722963368426/1)*p^5+21542740215627882*p^6+(-55691663481092472/1)*p^7+74505383601140892*p^8+(-53838314098016874/1)*p^9+20302178773151538*p^10+(-3160297962332412/1)*p^11

private theorem vertexAffine5L_exact3 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[3] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row3 p := by
  have H := clearedMoment_forward_eval 10 3 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row3,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive3_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row3 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row3 p = (1369088390359872/25)*u^0*(1-u)^11+(14418594894095712/25)*u^1*(1-u)^10+(13606054532231832/5)*u^2*(1-u)^9+(303556065708452013/40)*u^3*(1-u)^8+(2222360474420437509/160)*u^4*(1-u)^7+(224001808197920624643/12800)*u^5*(1-u)^6+(791853856838569982517/51200)*u^6*(1-u)^5+(49001178725576475123/5120)*u^7*(1-u)^4+(332256937812654968499/81920)*u^8*(1-u)^3+(733132067910620971839/655360)*u^9*(1-u)^2+(2364171454788964775721/13107200)*u^10*(1-u)^1+(337245739034940597267/26214400)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive3_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row3 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row3 p = (337245739034940597267/26214400)*u^0*(1-u)^11+(6400766478575110158369/52428800)*u^1*(1-u)^10+(10882327250276509595493/20971520)*u^2*(1-u)^9+(54582260453003990431383/41943040)*u^3*(1-u)^8+(89529193016687960786571/41943040)*u^4*(1-u)^7+(1005918272043866051199789/419430400)*u^5*(1-u)^6+(1576006902431839389321393/838860800)*u^6*(1-u)^5+(343771310469462236049183/335544320)*u^7*(1-u)^4+(512425999543991928207651/1342177280)*u^8*(1-u)^3+(251190264937011867946449/2684354560)*u^9*(1-u)^2+(375744289610852257937013/26843545600)*u^10*(1-u)^1+(55342343104182775936071/53687091200)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive3_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row3 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row3 p = (55342343104182775936071/53687091200)*u^0*(1-u)^11+(29127685566894784669971/3355443200)*u^1*(1-u)^10+(27116864965329471842301/671088640)*u^2*(1-u)^9+(3013829700460565121369/20971520)*u^3*(1-u)^8+(8303620516719541056303/20971520)*u^4*(1-u)^7+(5211370942336955659881/6553600)*u^5*(1-u)^6+(7366542841329213994761/6553600)*u^6*(1-u)^5+(11256881290283829771/10240)*u^7*(1-u)^4+(119214726272001019863/163840)*u^8*(1-u)^3+(3188266288728117831/10240)*u^9*(1-u)^2+(3984494790664734381/51200)*u^10*(1-u)^1+(13823300989005543/1600)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg3 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[3] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact3]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive3_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive3_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5L_positive3_2 p (by linarith) h1

def vertexAffine5L_row4 (p : ℚ) : ℚ := (417147479352576/25)+(-804179502698112/25)*p^1+(-166391003284992/1)*p^2+312595361858976*p^3+324438640764192*p^4+(-1270667911319160/1)*p^5+5277699115642248*p^6+(-14325386875017456/1)*p^7+19578286371570288*p^8+(-14259590080502040/1)*p^9+5385856237290600*p^10+(-837014284661280/1)*p^11

private theorem vertexAffine5L_exact4 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[4] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row4 p := by
  have H := clearedMoment_forward_eval 10 4 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row4,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive4_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row4 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row4 p = (417147479352576/25)*u^0*(1-u)^11+(4387577397203808/25)*u^1*(1-u)^10+826907066600544*u^2*(1-u)^9+(23025819506940897/10)*u^3*(1-u)^8+(168291733019915757/40)*u^4*(1-u)^7+(16931029276121316921/3200)*u^5*(1-u)^6+(59724827527828620897/12800)*u^6*(1-u)^5+(2949584379354820563/1024)*u^7*(1-u)^4+(24931360507640916771/20480)*u^8*(1-u)^3+(54838218032269933017/163840)*u^9*(1-u)^2+(176193971351294514957/3276800)*u^10*(1-u)^1+(782100690792303141/204800)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive4_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row4 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row4 p = (782100690792303141/204800)*u^0*(1-u)^11+(236755193387041543491/6553600)*u^1*(1-u)^10+(40103653823632081767/262144)*u^2*(1-u)^9+(2002639779720861295743/5242880)*u^3*(1-u)^8+(816856369339036255833/1310720)*u^4*(1-u)^7+(36472617237750891874947/52428800)*u^5*(1-u)^6+(28340369438586114184821/52428800)*u^6*(1-u)^5+(2447827501723219290687/8388608)*u^7*(1-u)^4+(2252546891699488975767/20971520)*u^8*(1-u)^3+(8714446837737403557483/335544320)*u^9*(1-u)^2+(6449564229902186475807/1677721600)*u^10*(1-u)^1+(1904393448808873560279/6710886400)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive4_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row4 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row4 p = (1904393448808873560279/6710886400)*u^0*(1-u)^11+(1609839895418647242291/671088640)*u^1*(1-u)^10+(966129463756566704331/83886080)*u^2*(1-u)^9+(1790618519623547783973/41943040)*u^3*(1-u)^8+(317070146659129083339/2621440)*u^4*(1-u)^7+(1612690555807668790467/6553600)*u^5*(1-u)^6+(57251744696127867303/163840)*u^6*(1-u)^5+(28017112294405375389/81920)*u^7*(1-u)^4+(4632215474933233311/20480)*u^8*(1-u)^3+(989618511789145359/10240)*u^9*(1-u)^2+(154340390977001379/6400)*u^10*(1-u)^1+(1710611958177297/640)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg4 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[4] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact4]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive4_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive4_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5L_positive4_2 p (by linarith) h1

def vertexAffine5L_row5 (p : ℚ) : ℚ := (107083664706816/25)+(-212258118599424/25)*p^1+(-42563067445728/1)*p^2+82615816295040*p^3+73174538569080*p^4+(-260285255041080/1)*p^5+1090558270083120*p^6+(-3120667242823080/1)*p^7+4360740304435440*p^8+(-3201748832176320/1)*p^9+1211298780229320*p^10+(-187950935879520/1)*p^11

private theorem vertexAffine5L_exact5 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[5] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row5 p := by
  have H := clearedMoment_forward_eval 10 5 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row5,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive5_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row5 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row5 p = (107083664706816/25)*u^0*(1-u)^11+(224971156425024/5)*u^1*(1-u)^10+(1058490293898474/5)*u^2*(1-u)^9+(2942925901933164/5)*u^3*(1-u)^8+(171782487221750379/160)*u^4*(1-u)^7+(4312317029541758421/3200)*u^5*(1-u)^6+(1517906032080459171/1280)*u^6*(1-u)^5+(7477980719499658047/10240)*u^7*(1-u)^4+(6302985599246071779/20480)*u^8*(1-u)^3+(863665478498515011/10240)*u^9*(1-u)^2+(44229336919416904977/3276800)*u^10*(1-u)^1+(312709772350059147/327680)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive5_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row5 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row5 p = (312709772350059147/327680)*u^0*(1-u)^11+(58964887956102613533/6553600)*u^1*(1-u)^10+(24870310933490521593/655360)*u^2*(1-u)^9+(494386188835817338713/5242880)*u^3*(1-u)^8+(400929823506052457589/2621440)*u^4*(1-u)^7+(1776940133362821516441/10485760)*u^5*(1-u)^6+(1709727715357599587307/13107200)*u^6*(1-u)^5+(2917918113680186865117/41943040)*u^7*(1-u)^4+(2115439689448399146963/83886080)*u^8*(1-u)^3+(2009834729641466081397/335544320)*u^9*(1-u)^2+(146502439666131591207/167772160)*u^10*(1-u)^1+(432846020177698942017/6710886400)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive5_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row5 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row5 p = (432846020177698942017/6710886400)*u^0*(1-u)^11+(1831257428632056538047/3355443200)*u^1*(1-u)^10+(113880420618861349413/41943040)*u^2*(1-u)^9+(442778178459193776987/41943040)*u^3*(1-u)^8+(16184485970398329393/524288)*u^4*(1-u)^7+(417834770003115885651/6553600)*u^5*(1-u)^6+(37306888749811316277/409600)*u^6*(1-u)^5+(7315836595927694859/81920)*u^7*(1-u)^4+(1209474814474464849/20480)*u^8*(1-u)^3+(51632346344654739/2048)*u^9*(1-u)^2+(20107090242457641/3200)*u^10*(1-u)^1+(2225635652075787/3200)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg5 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[5] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact5]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive5_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive5_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5L_positive5_2 p (by linarith) h1

def vertexAffine5L_row6 (p : ℚ) : ℚ := (22718139196032/25)+(-46275929474112/25)*p^1+(-8994221414784/1)*p^2+17983194658560*p^3+13925487625200*p^4+(-44599813286400/1)*p^5+186245832452400*p^6+(-564490530954000/1)*p^7+807240741410880*p^8+(-597568330936080/1)*p^9+226456798468320*p^10+(-35084453896800/1)*p^11

private theorem vertexAffine5L_exact6 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[6] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row6 p := by
  have H := clearedMoment_forward_eval 10 6 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row6,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive6_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row6 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row6 p = (22718139196032/25)*u^0*(1-u)^11+(238330548787824/25)*u^1*(1-u)^10+(223950872227176/5)*u^2*(1-u)^9+(621686441505924/5)*u^3*(1-u)^8+(3622617913660479/16)*u^4*(1-u)^7+(113454786491851689/400)*u^5*(1-u)^6+(1593908096335637643/6400)*u^6*(1-u)^5+(783273296865883959/5120)*u^7*(1-u)^4+(329145474898209321/5120)*u^8*(1-u)^3+(287671044771641439/16384)*u^9*(1-u)^2+(2292638789915884971/819200)*u^10*(1-u)^1+(645263404021762713/3276800)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive6_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row6 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row6 p = (645263404021762713/3276800)*u^0*(1-u)^11+(2424627434610925929/1310720)*u^1*(1-u)^10+(20364587831038926843/2621440)*u^2*(1-u)^9+(100668832617045807711/5242880)*u^3*(1-u)^8+(162199618895188390473/5242880)*u^4*(1-u)^7+(1782056965708695343041/52428800)*u^5*(1-u)^6+(542665421294975561691/20971520)*u^6*(1-u)^5+(570424671782499253743/41943040)*u^7*(1-u)^4+(811249807892583271257/167772160)*u^8*(1-u)^3+(376288836431194965357/335544320)*u^9*(1-u)^2+(536515306198373655387/3355443200)*u^10*(1-u)^1+(15820032051306482643/1342177280)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive6_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row6 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row6 p = (15820032051306482643/1342177280)*u^0*(1-u)^11+(166793228311741444989/1677721600)*u^1*(1-u)^10+(43339996714076049987/83886080)*u^2*(1-u)^9+(44627156583547269321/20971520)*u^3*(1-u)^8+(16921631878672582287/2621440)*u^4*(1-u)^7+(8892096077577896541/655360)*u^5*(1-u)^6+(15998494892976767511/819200)*u^6*(1-u)^5+(786537632819832849/40960)*u^7*(1-u)^4+(260237793775629519/20480)*u^8*(1-u)^3+(27764491592776941/5120)*u^9*(1-u)^2+(345719570810427/256)*u^10*(1-u)^1+(238936421400489/1600)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg6 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[6] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact6]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive6_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive6_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5L_positive6_2 p (by linarith) h1

def vertexAffine5L_row7 (p : ℚ) : ℚ := (775509614208/5)+(-1622495012544/5)*p^1+(-1528533760320/1)*p^2+3141807701760*p^3+2170702759680*p^4+(-6237258869520/1)*p^5+25559555379120*p^6+(-82503232554960/1)*p^7+120853268403840*p^8+(-90211166277120/1)*p^9+34245796591440*p^10+(-5297764016160/1)*p^11

private theorem vertexAffine5L_exact7 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[7] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row7 p := by
  have H := clearedMoment_forward_eval 10 7 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row7,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive7_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row7 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row7 p = (775509614208/5)*u^0*(1-u)^11+(8124982003152/5)*u^1*(1-u)^10+7623824889996*u^2*(1-u)^9+21130493995800*u^3*(1-u)^8+38410668772119*u^4*(1-u)^7+(15367645897413579/320)*u^5*(1-u)^6+(53853809560545519/1280)*u^6*(1-u)^5+(26396836270012719/1024)*u^7*(1-u)^4+(5529694176567855/512)*u^8*(1-u)^3+(1504976393373453/512)*u^9*(1-u)^2+(152876792917093833/327680)*u^10*(1-u)^1+(21403181188080909/655360)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive7_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row7 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row7 p = (21403181188080909/655360)*u^0*(1-u)^11+(400551393372482331/1310720)*u^1*(1-u)^10+(669667379318487963/524288)*u^2*(1-u)^9+(3290989107806825229/1048576)*u^3*(1-u)^8+(5263099502311672245/1048576)*u^4*(1-u)^7+(57264944310336228543/10485760)*u^5*(1-u)^6+(86060334886079352687/20971520)*u^6*(1-u)^5+(17770754115078547653/8388608)*u^7*(1-u)^4+(24652157745729233853/33554432)*u^8*(1-u)^3+(11065640046718768875/67108864)*u^9*(1-u)^2+(15257651740501249611/671088640)*u^10*(1-u)^1+(2235598402795702749/1342177280)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive7_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row7 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row7 p = (2235598402795702749/1342177280)*u^0*(1-u)^11+(2333482672562870157/167772160)*u^1*(1-u)^10+(1285479749117249973/16777216)*u^2*(1-u)^9+(356077634452707195/1048576)*u^3*(1-u)^8+(564160648708915461/524288)*u^4*(1-u)^7+(756550391324078673/327680)*u^5*(1-u)^6+(549464986469952441/163840)*u^6*(1-u)^5+(6779485863333729/2048)*u^7*(1-u)^4+(8984824145662365/4096)*u^8*(1-u)^3+(479383049051109/512)*u^9*(1-u)^2+(298343700827109/1280)*u^10*(1-u)^1+(2060546637051/80)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg7 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[7] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact7]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive7_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive7_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5L_positive7_2 p (by linarith) h1

def vertexAffine5L_row8 (p : ℚ) : ℚ := (511756745472/25)+(-219829333248/5)*p^1+(-200805776640/1)*p^2+423732395520*p^3+265575864960*p^4+(-685978272000/1)*p^5+2705386884480*p^6+(-9360701199360/1)*p^7+14059345547520*p^8+(-10583805738240/1)*p^9+4024867795200*p^10+(-621744076800/1)*p^11

private theorem vertexAffine5L_exact8 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[8] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row8 p := by
  have H := clearedMoment_forward_eval 10 8 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row8,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive8_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row8 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row8 p = (511756745472/25)*u^0*(1-u)^11+(5354537533632/25)*u^1*(1-u)^10+(5016999061872/5)*u^2*(1-u)^9+(13883230448136/5)*u^3*(1-u)^8+(50384039984649/10)*u^4*(1-u)^7+(628680119229981/100)*u^5*(1-u)^6+(4396209618814083/800)*u^6*(1-u)^5+(537293550479049/160)*u^7*(1-u)^4+(1795327201414341/1280)*u^8*(1-u)^3+(1947320039398923/5120)*u^9*(1-u)^2+(6154020916661457/102400)*u^10*(1-u)^1+(428418416457927/102400)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive8_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row8 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row8 p = (428418416457927/102400)*u^0*(1-u)^11+(3991893413225067/102400)*u^1*(1-u)^10+(13278577886961723/81920)*u^2*(1-u)^9+(4051902740430573/10240)*u^3*(1-u)^8+(102807000283334571/163840)*u^4*(1-u)^7+(553019310876624417/819200)*u^5*(1-u)^6+(1636479239417506323/3276800)*u^6*(1-u)^5+(82612628836965927/327680)*u^7*(1-u)^4+(443606880068010351/5242880)*u^8*(1-u)^3+(94995946339815087/5242880)*u^9*(1-u)^2+(248320110733328403/104857600)*u^10*(1-u)^1+(4484709244319157/26214400)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive8_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row8 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row8 p = (4484709244319157/26214400)*u^0*(1-u)^11+(146334302766757413/104857600)*u^1*(1-u)^10+(5500380294566199/655360)*u^2*(1-u)^9+(53850599487240759/1310720)*u^3*(1-u)^8+(2812483984523157/20480)*u^4*(1-u)^7+(61827232013853453/204800)*u^5*(1-u)^6+(2837339892337419/6400)*u^6*(1-u)^5+(1125801436395699/2560)*u^7*(1-u)^4+(2920249742697/10)*u^8*(1-u)^3+(39915456384573/320)*u^9*(1-u)^2+(1552575007179/50)*u^10*(1-u)^1+(343007622783/100)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg8 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[8] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact8]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive8_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive8_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5L_positive8_2 p (by linarith) h1

def vertexAffine5L_row9 (p : ℚ) : ℚ := (49016814336/25)+(-108025166592/25)*p^1+(-19139670144/1)*p^2+41424203520*p^3+23861900160*p^4+(-55823644800/1)*p^5+206937037440*p^6+(-773506298880/1)*p^7+1192454887680*p^8+(-905417533440/1)*p^9+344931955200*p^10+(-53209094400/1)*p^11

private theorem vertexAffine5L_exact9 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[9] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row9 p := by
  have H := clearedMoment_forward_eval 10 9 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row9,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive9_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row9 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row9 p = (49016814336/25)*u^0*(1-u)^11+(512178666048/25)*u^1*(1-u)^10+95838245496*u^2*(1-u)^9+(1323904191876/5)*u^3*(1-u)^8+(4795987274883/10)*u^4*(1-u)^7+(119443131684891/200)*u^5*(1-u)^6+(416647549103877/800)*u^6*(1-u)^5+(10156862630691/32)*u^7*(1-u)^4+(169152405266061/1280)*u^8*(1-u)^3+(45692509930389/1280)*u^9*(1-u)^2+(287436625478793/51200)*u^10*(1-u)^1+(159133050166167/409600)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive9_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row9 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row9 p = (159133050166167/409600)*u^0*(1-u)^11+(2951897651653167/819200)*u^1*(1-u)^10+(976306915802673/65536)*u^2*(1-u)^9+(23659517610481221/655360)*u^3*(1-u)^8+(37158589734355719/655360)*u^4*(1-u)^7+(394521095606635179/6553600)*u^5*(1-u)^6+(572799756275925129/13107200)*u^6*(1-u)^5+(22484656264461489/1048576)*u^7*(1-u)^4+(144305241628192407/20971520)*u^8*(1-u)^3+(57546432480207951/41943040)*u^9*(1-u)^2+(68415066340498773/419430400)*u^10*(1-u)^1+(9572427730087173/838860800)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive9_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row9 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row9 p = (9572427730087173/838860800)*u^0*(1-u)^11+(3688163869046013/41943040)*u^1*(1-u)^10+(6503251207542327/10485760)*u^2*(1-u)^9+(9220896090258363/2621440)*u^3*(1-u)^8+(4121713653760773/327680)*u^4*(1-u)^7+(11657744899150077/409600)*u^5*(1-u)^6+(867162333935079/20480)*u^6*(1-u)^5+(216356207297139/5120)*u^7*(1-u)^4+(72039627327717/2560)*u^8*(1-u)^3+(7702174634049/640)*u^9*(1-u)^2+(2397595770423/800)*u^10*(1-u)^1+(13241205999/40)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg9 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[9] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact9]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive9_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive9_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5L_positive9_2 p (by linarith) h1

def vertexAffine5L_row10 (p : ℚ) : ℚ := (3031798896/25)+(-6852825504/25)*p^1+(-1177763328/1)*p^2+2612736000*p^3+1397088000*p^4+(-2997388800/1)*p^5+10157011200*p^6+(-41408236800/1)*p^7+65594188800*p^8+(-50240736000/1)*p^9+19174579200*p^10+(-2953843200/1)*p^11

private theorem vertexAffine5L_exact10 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[10] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row10 p := by
  have H := clearedMoment_forward_eval 10 10 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row10,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive10_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row10 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row10 p = (3031798896/25)*u^0*(1-u)^11+(6327316296/5)*u^1*(1-u)^10+(29555324064/5)*u^2*(1-u)^9+(81522166824/5)*u^3*(1-u)^8+(147392183547/5)*u^4*(1-u)^7+(1831589952759/50)*u^5*(1-u)^6+(509908846545/16)*u^6*(1-u)^5+(6197944979331/320)*u^7*(1-u)^4+(2572007314401/320)*u^8*(1-u)^3+(11071655274393/5120)*u^9*(1-u)^2+(8662394826729/25600)*u^10*(1-u)^1+(953013366963/40960)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row10,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive10_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row10 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row10 p = (953013366963/40960)*u^0*(1-u)^11+(87948046935063/409600)*u^1*(1-u)^10+(144519907158837/163840)*u^2*(1-u)^9+(694703305125333/327680)*u^3*(1-u)^8+(1079026737949503/327680)*u^4*(1-u)^7+(2255707936883079/655360)*u^5*(1-u)^6+(15998416538227641/6553600)*u^6*(1-u)^5+(3025603784809557/2621440)*u^7*(1-u)^4+(3642005998175391/10485760)*u^8*(1-u)^3+(1288473373767447/20971520)*u^9*(1-u)^2+(249401363953329/41943040)*u^10*(1-u)^1+(158772376595637/419430400)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row10,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive10_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row10 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row10 p = (158772376595637/419430400)*u^0*(1-u)^11+(249744661392681/104857600)*u^1*(1-u)^10+(135238969196541/5242880)*u^2*(1-u)^9+(246335176935981/1310720)*u^3*(1-u)^8+(24068838879729/32768)*u^4*(1-u)^7+(352418983346493/204800)*u^5*(1-u)^6+(133097977425609/51200)*u^6*(1-u)^5+(6690262686597/2560)*u^7*(1-u)^4+(2235675866949/1280)*u^8*(1-u)^3+(47889021285/64)*u^9*(1-u)^2+(74591986077/400)*u^10*(1-u)^1+(2060139501/100)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row10,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg10 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[10] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact10]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive10_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive10_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5L_positive10_2 p (by linarith) h1

def vertexAffine5L_row11 (p : ℚ) : ℚ := (90910512/25)+(-210660912/25)*p^1+(-35126784/1)*p^2+79833600*p^3+39916800*p^4+(-79833600/1)*p^5+239500800*p^6+(-1077753600/1)*p^7+1756339200*p^8+(-1357171200/1)*p^9+518918400*p^10+(-79833600/1)*p^11

private theorem vertexAffine5L_exact11 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[11] (vertexAffine5L_poly p).eval 32 = vertexAffine5L_row11 p := by
  have H := clearedMoment_forward_eval 10 11 32 vertexAffine5L_f vertexAffine5L_Y (1) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5L_poly,H]
  norm_num [vertexAffine5L_f,vertexAffine5L_Y,vertexAffine5L_row11,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5L_positive11_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5L_row11 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row11 p = (90910512/25)*u^0*(1-u)^11+(947350404/25)*u^1*(1-u)^10+(883708056/5)*u^2*(1-u)^9+(2433502764/5)*u^3*(1-u)^8+878325525*u^4*(1-u)^7+(54458172153/50)*u^5*(1-u)^6+(189051372279/200)*u^6*(1-u)^5+(183308779269/320)*u^7*(1-u)^4+(75808508391/320)*u^8*(1-u)^3+(32495562099/512)*u^9*(1-u)^2+(1011547477017/102400)*u^10*(1-u)^1+(138145614453/204800)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row11,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive11_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5L_row11 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row11 p = (138145614453/204800)*u^0*(1-u)^11+(507142064583/81920)*u^1*(1-u)^10+(4137491074563/163840)*u^2*(1-u)^9+(19703976260661/327680)*u^3*(1-u)^8+(30212840113533/327680)*u^4*(1-u)^7+(309934737568071/3276800)*u^5*(1-u)^6+(85392508414059/1310720)*u^6*(1-u)^5+(76791481102413/2621440)*u^7*(1-u)^4+(83726677776357/10485760)*u^8*(1-u)^3+(23285502895347/20971520)*u^9*(1-u)^2+(10018116578547/209715200)*u^10*(1-u)^1+(78064019649/83886080)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row11,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive11_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (13/32)) :
    0 ≤ vertexAffine5L_row11 p := by
  let u := (p-(3/8))/(1/32)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row11 p = (78064019649/83886080)*u^0*(1-u)^11+(1431372246381/1677721600)*u^1*(1-u)^10+(117707027823/1342177280)*u^2*(1-u)^9+(623495043866079/5368709120)*u^3*(1-u)^8+(7742302755708213/10737418240)*u^4*(1-u)^7+(88208436173851917/42949672960)*u^5*(1-u)^6+(2970337429511286219/858993459200)*u^6*(1-u)^5+(2563075366527161871/687194767360)*u^7*(1-u)^4+(14420246382976907781/5497558138880)*u^8*(1-u)^3+(25722325205089344909/21990232555520)*u^9*(1-u)^2+(26522604110731389507/87960930222080)*u^10*(1-u)^1+(60388007050125262431/1759218604441600)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row11,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive11_3 (p : ℚ) (h0 : (13/32) ≤ p) (h1 : p ≤ (7/16)) :
    0 ≤ vertexAffine5L_row11 p := by
  let u := (p-(13/32))/(1/32)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row11 p = (60388007050125262431/1759218604441600)*u^0*(1-u)^11+(399042036444063991671/879609302220800)*u^1*(1-u)^10+(236705296157107476237/87960930222080)*u^2*(1-u)^9+(416411599007709759069/43980465111040)*u^3*(1-u)^8+(48332095148394658755/2199023255552)*u^4*(1-u)^7+(972581917629807494163/27487790694400)*u^5*(1-u)^6+(554490787410920316033/13743895347200)*u^6*(1-u)^5+(44819830694551735053/1374389534720)*u^7*(1-u)^4+(25186458982412365407/1374389534720)*u^8*(1-u)^3+(937722473826104043/137438953472)*u^9*(1-u)^2+(2603688100541584749/1717986918400)*u^10*(1-u)^1+(130768180880692509/858993459200)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row11,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_positive11_4 (p : ℚ) (h0 : (7/16) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5L_row11 p := by
  let u := (p-(7/16))/(1/16)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5L_row11 p = (130768180880692509/858993459200)*u^0*(1-u)^11+(106978866782579253/53687091200)*u^1*(1-u)^10+(31445838641712033/2684354560)*u^2*(1-u)^9+(857151856071819/20971520)*u^3*(1-u)^8+(394820782390881/4194304)*u^4*(1-u)^7+(985678281204309/6553600)*u^5*(1-u)^6+(278953648287237/1638400)*u^6*(1-u)^5+(349844051403/2560)*u^7*(1-u)^4+(780970002813/10240)*u^8*(1-u)^3+(3609807201/128)*u^9*(1-u)^2+(4977456561/800)*u^10*(1-u)^1+(15517656/25)*u^11*(1-u)^0 := by dsimp [vertexAffine5L_row11,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5L_nonneg11 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[11] (vertexAffine5L_poly p).eval 32 := by
  rw [vertexAffine5L_exact11]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5L_positive11_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5L_positive11_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      by_cases h_2 : p ≤ (13/32)
      · exact vertexAffine5L_positive11_2 p (by linarith) h_2
      · have hL_2 : (13/32) ≤ p := by linarith
        by_cases h_3 : p ≤ (7/16)
        · exact vertexAffine5L_positive11_3 p (by linarith) h_3
        · have hL_3 : (7/16) ≤ p := by linarith
          exact vertexAffine5L_positive11_4 p (by linarith) h1

theorem vertexAffine5L_high (p : ℚ) (hp0 : 0 ≤ p) (hp : p ≤ 1/2) (n : ℕ) (hn : 32 ≤ n) :
    0 ≤ (vertexAffine5L_poly p).eval (n : ℚ) := by
  apply polynomial_eval_nonneg_of_forward (d:=11) (n₀:=32) (by exact natDegree_clearedMomentPoly _ _ _ _ _) hn
  intro s hs
  interval_cases s
  · exact vertexAffine5L_nonneg0 p hp0 hp
  · exact vertexAffine5L_nonneg1 p hp0 hp
  · exact vertexAffine5L_nonneg2 p hp0 hp
  · exact vertexAffine5L_nonneg3 p hp0 hp
  · exact vertexAffine5L_nonneg4 p hp0 hp
  · exact vertexAffine5L_nonneg5 p hp0 hp
  · exact vertexAffine5L_nonneg6 p hp0 hp
  · exact vertexAffine5L_nonneg7 p hp0 hp
  · exact vertexAffine5L_nonneg8 p hp0 hp
  · exact vertexAffine5L_nonneg9 p hp0 hp
  · exact vertexAffine5L_nonneg10 p hp0 hp
  · exact vertexAffine5L_nonneg11 p hp0 hp

#print axioms vertexAffine5L_high

end HTTrees.ForestAnalytic
