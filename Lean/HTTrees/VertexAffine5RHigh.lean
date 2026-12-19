module

public import HTTrees.ClearedMomentForward

@[expose] public section

namespace HTTrees.ForestAnalytic

open scoped Polynomial

def vertexAffine5R_f : ℕ → ℚ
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

def vertexAffine5R_Y : ℕ → ℚ
  | 0 => 35/100
  | _ => 0

noncomputable def vertexAffine5R_poly (p : ℚ) : ℚ[X] := clearedMomentPoly 10 vertexAffine5R_f vertexAffine5R_Y 0 p

def vertexAffine5R_row0 (p : ℚ) : ℚ := (3821949521574912/5)+(-6637650339520512/5)*p^1+(-7623096766562304/1)*p^2+11893443545006080*p^3+31368848758276096*p^4+(-157518162475089920/1)*p^5+589846240145965056*p^6+(-1349488963605233664/1)*p^7+1710547622726467584*p^8+(-1214564524506480640/1)*p^9+458241262084947968*p^10+(-72057594037927936/1)*p^11

private theorem vertexAffine5R_exact0 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[0] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row0 p := by
  have H := clearedMoment_forward_eval 10 0 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row0,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive0_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row0 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row0 p = (3821949521574912/5)*u^0*(1-u)^11+(40382032152443904/5)*u^1*(1-u)^10+38246176019653632*u^2*(1-u)^9+107087464072250368*u^3*(1-u)^8+196880013670643712*u^4*(1-u)^7+(1246694231913682944/5)*u^5*(1-u)^6+(1108414454509692928/5)*u^6*(1-u)^5+138148882411554816*u^7*(1-u)^4+59032810536188928*u^8*(1-u)^3+16443502354971648*u^9*(1-u)^2+(13414858056410112/5)*u^10*(1-u)^1+(970669060752384/5)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive0_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row0 p := by
  let u := (p-(1/4))/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row0 p = (970669060752384/5)*u^0*(1-u)^11+(7939861280142336/5)*u^1*(1-u)^10+5493508802436096*u^2*(1-u)^9+10271973861166080*u^3*(1-u)^8+10862034272225280*u^4*(1-u)^7+(30249651363350528/5)*u^5*(1-u)^6+(8586949136750592/5)*u^6*(1-u)^5+1749535595599872*u^7*(1-u)^4+2953271598384128*u^8*(1-u)^3+2258714084226048*u^9*(1-u)^2+(4064293388934144/5)*u^10*(1-u)^1+(575268703865856/5)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row0,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[0] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact0]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive0_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    exact vertexAffine5R_positive0_1 p (by linarith) h1

def vertexAffine5R_row1 (p : ℚ) : ℚ := (1814713029432576/5)+(-3243823235813376/5)*p^1+(-3623524203934080/1)*p^2+6060583093602728*p^3+11897537602509008*p^4+(-57767140113020362/1)*p^5+223143224576133828*p^6+(-530704708603663590/1)*p^7+685263832812602952*p^8+(-489943651639645238/1)*p^9+185021911726120612*p^10+(-29026618989525698/1)*p^11

private theorem vertexAffine5R_exact1 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[1] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row1 p := by
  have H := clearedMoment_forward_eval 10 1 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row1,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive1_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row1 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row1 p = (1814713029432576/5)*u^0*(1-u)^11+(19150887514804992/5)*u^1*(1-u)^10+18113461443105768*u^2*(1-u)^9+(405147135494556277/8)*u^3*(1-u)^8+(1487347819388451549/16)*u^4*(1-u)^7+(300841607801289810279/2560)*u^5*(1-u)^6+(533847230056507457801/5120)*u^6*(1-u)^5+(531045119864838606981/8192)*u^7*(1-u)^4+(226313205240277005837/8192)*u^8*(1-u)^3+(1005521669208026233461/131072)*u^9*(1-u)^2+(1634826904436589208209/1310720)*u^10*(1-u)^1+(942489960812311051539/10485760)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive1_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row1 p := by
  let u := (p-(1/4))/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row1 p = (942489960812311051539/10485760)*u^0*(1-u)^11+(3828081951189064734093/5242880)*u^1*(1-u)^10+(1310861010274812835101/524288)*u^2*(1-u)^9+(1205157670889133423075/262144)*u^3*(1-u)^8+(308308164991123624659/65536)*u^4*(1-u)^7+(394025681144499795137/163840)*u^5*(1-u)^6+(42728802531231874449/81920)*u^6*(1-u)^5+(6088348289616247587/8192)*u^7*(1-u)^4+(11598971154255206675/8192)*u^8*(1-u)^3+(4481642032895563533/4096)*u^9*(1-u)^2+(4026717427108250781/10240)*u^10*(1-u)^1+(284213231948815587/5120)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row1,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg1 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[1] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact1]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive1_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    exact vertexAffine5R_positive1_1 p (by linarith) h1

def vertexAffine5R_row2 (p : ℚ) : ℚ := 150128096436864+(-276067674169344/1)*p^1+(-1498106365550208/1)*p^2+2640514394124656*p^3+4024253567229728*p^4+(-18584731619655596/1)*p^5+73830044224313912*p^6+(-183051093315708980/1)*p^7+240965681170159472*p^8+(-173510890106324884/1)*p^9+65590481970693816*p^10+(-10266855259085436/1)*p^11

private theorem vertexAffine5R_exact2 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[2] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row2 p := by
  have H := clearedMoment_forward_eval 10 2 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row2,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive2_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row2 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row2 p = 150128096436864*u^0*(1-u)^11+1582392142263168*u^1*(1-u)^10+7473244470757272*u^2*(1-u)^9+(83455791137854583/4)*u^3*(1-u)^8+(305882290530875241/8)*u^4*(1-u)^7+(12351406929852971765/256)*u^5*(1-u)^6+(21872140338717326211/512)*u^6*(1-u)^5+(108528023845157501627/4096)*u^7*(1-u)^4+(46124814369789034419/4096)*u^8*(1-u)^3+(204290747682799025547/65536)*u^9*(1-u)^2+(66186939658145361507/131072)*u^10*(1-u)^1+(37995753421090321353/1048576)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive2_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row2 p := by
  let u := (p-(1/4))/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row2 p = (37995753421090321353/1048576)*u^0*(1-u)^11+(153205528999412088855/524288)*u^1*(1-u)^10+(259451842565349316323/262144)*u^2*(1-u)^9+(234123032761253770269/131072)*u^3*(1-u)^8+(57615581114809708333/32768)*u^4*(1-u)^7+(13094001385426924147/16384)*u^5*(1-u)^6+(738276009010368739/8192)*u^6*(1-u)^5+(1093670044938312157/4096)*u^7*(1-u)^4+(2411172275275801325/4096)*u^8*(1-u)^3+(943205273757661427/2048)*u^9*(1-u)^2+(169425926569054791/1024)*u^10*(1-u)^1+(11932955394980409/512)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row2,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg2 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[2] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact2]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive2_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    exact vertexAffine5R_positive2_1 p (by linarith) h1

def vertexAffine5R_row3 (p : ℚ) : ℚ := (268254192757824/5)+(-507190175805024/5)*p^1+(-534526449159672/1)*p^2+982334617257768*p^3+1204957133626446*p^4+(-5204826168025956/1)*p^5+21167694509347974*p^6+(-54885386436804876/1)*p^7+73716420594776394*p^8+(-53467984228265244/1)*p^9+20233676492577498*p^10+(-3160297962332412/1)*p^11

private theorem vertexAffine5R_exact3 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[3] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row3 p := by
  have H := clearedMoment_forward_eval 10 3 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row3,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive3_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row3 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row3 p = (268254192757824/5)*u^0*(1-u)^11+(2823998576384808/5)*u^1*(1-u)^10+(5327586258722145/2)*u^2*(1-u)^9+(59407106529513801/8)*u^3*(1-u)^8+(1739065580484790695/128)*u^4*(1-u)^7+(21904081037312084973/1280)*u^5*(1-u)^6+(154826272812591142863/10240)*u^6*(1-u)^5+(38319307864263848331/4096)*u^7*(1-u)^4+(129925569663680960805/32768)*u^8*(1-u)^3+(71700086579375278647/65536)*u^9*(1-u)^2+(462845143103595406497/2621440)*u^10*(1-u)^1+(66132581365702225143/5242880)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive3_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5R_row3 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row3 p = (66132581365702225143/5242880)*u^0*(1-u)^11+(251336979772196523345/2097152)*u^1*(1-u)^10+(2140185223231379869545/4194304)*u^2*(1-u)^9+(10760035987110556379643/8388608)*u^3*(1-u)^8+(17708814328905230287455/8388608)*u^4*(1-u)^7+(199932647525605037460801/83886080)*u^5*(1-u)^6+(63089079412357138662801/33554432)*u^6*(1-u)^5+(69520008263877485387571/67108864)*u^7*(1-u)^4+(105207898000486721585127/268435456)*u^8*(1-u)^3+(52697648939232547315557/536870912)*u^9*(1-u)^2+(81026495407233923186457/5368709120)*u^10*(1-u)^1+(2449154745636450250959/2147483648)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive3_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row3 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row3 p = (2449154745636450250959/2147483648)*u^0*(1-u)^11+(1677406737586588769259/167772160)*u^1*(1-u)^10+(6337042283692366186347/134217728)*u^2*(1-u)^9+(2746438551094699186563/16777216)*u^3*(1-u)^8+(1814917831957728993615/4194304)*u^4*(1-u)^7+(219843785670670040373/262144)*u^5*(1-u)^6+(1514845914855686626851/1310720)*u^6*(1-u)^5+(36396538592858772225/32768)*u^7*(1-u)^4+(23798357656660137555/32768)*u^8*(1-u)^3+(315423766953334023/1024)*u^9*(1-u)^2+(156626462246806215/2048)*u^10*(1-u)^1+(10810407453578847/1280)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row3,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg3 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[3] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact3]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive3_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5R_positive3_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5R_positive3_2 p (by linarith) h1

def vertexAffine5R_row4 (p : ℚ) : ℚ := (409658172198912/25)+(-795934641693312/25)*p^1+(-162871736219424/1)*p^2+309979546436640*p^3+315930338206920*p^4+(-1256488328166720/1)*p^5+5197497382786440*p^6+(-14143958942856960/1)*p^7+19398126355051800*p^8+(-14174815540464960/1)*p^9+5370217205002680*p^10+(-837014284661280/1)*p^11

private theorem vertexAffine5R_exact4 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[4] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row4 p := by
  have H := clearedMoment_forward_eval 10 4 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row4,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive4_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row4 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row4 p = (409658172198912/25)*u^0*(1-u)^11+(4307256233764704/25)*u^1*(1-u)^10+(4057375155772806/5)*u^2*(1-u)^9+(22588014265404753/10)*u^3*(1-u)^8+(132028366166021145/32)*u^4*(1-u)^7+(4149577113517090173/800)*u^5*(1-u)^6+(58536547201158366681/12800)*u^6*(1-u)^5+(7226162340843949377/2560)*u^7*(1-u)^4+(48863754127967001423/40960)*u^8*(1-u)^3+(2687680825051647519/8192)*u^9*(1-u)^2+(172822185314665660719/3276800)*u^10*(1-u)^1+(6144775869346315299/1638400)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive4_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5R_row4 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row4 p = (6144775869346315299/1638400)*u^0*(1-u)^11+(46546604412438229803/1310720)*u^1*(1-u)^10+(49343372030838533301/327680)*u^2*(1-u)^9+(1974964104751301962851/5242880)*u^3*(1-u)^8+(1615517617650720304389/2621440)*u^4*(1-u)^7+(36209046099516337908711/52428800)*u^5*(1-u)^6+(2829976482057200519061/5242880)*u^6*(1-u)^5+(12328297300829554753983/41943040)*u^7*(1-u)^4+(9194707995502226162631/83886080)*u^8*(1-u)^3+(9062359039638390593727/335544320)*u^9*(1-u)^2+(838811328487874253/204800)*u^10*(1-u)^1+(414749926537917175359/1342177280)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive4_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row4 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row4 p = (414749926537917175359/1342177280)*u^0*(1-u)^11+(9068161153640112883593/3355443200)*u^1*(1-u)^10+(548429423416646464521/41943040)*u^2*(1-u)^9+(1979447497747352775537/41943040)*u^3*(1-u)^8+(338113516107195558777/2621440)*u^4*(1-u)^7+(66848538421688176353/262144)*u^5*(1-u)^6+(72716496825811609029/204800)*u^6*(1-u)^5+(28091316184131648693/81920)*u^7*(1-u)^4+(4601589526428631959/20480)*u^8*(1-u)^3+(976469083466228097/10240)*u^9*(1-u)^2+(15151056835225743/640)*u^10*(1-u)^1+(8362065220907193/3200)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row4,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg4 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[4] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact4]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive4_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5R_positive4_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5R_positive4_2 p (by linarith) h1

def vertexAffine5R_row5 (p : ℚ) : ℚ := (105419374228224/25)+(-210363157281024/25)*p^1+(-41788850417568/1)*p^2+82002806457840*p^3+71427342072480*p^4+(-258122108827440/1)*p^5+1076384183763720*p^6+(-3086770460614560/1)*p^7+4326566103926880*p^8+(-3185626973476800/1)*p^9+1208332407947160*p^10+(-187950935879520/1)*p^11

private theorem vertexAffine5R_exact5 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[5] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row5 p := by
  have H := clearedMoment_forward_eval 10 5 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row5,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive5_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row5 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row5 p = (105419374228224/25)*u^0*(1-u)^11+(1107022327190208/25)*u^1*(1-u)^10+(1041372522114462/5)*u^2*(1-u)^9+(11577590292416787/20)*u^3*(1-u)^8+(8444835211984005/8)*u^4*(1-u)^7+(2119317100149431517/1600)*u^5*(1-u)^6+(14915965018009568937/12800)*u^6*(1-u)^5+(28699455896488611/40)*u^7*(1-u)^4+(3096139620117137799/10240)*u^8*(1-u)^3+(339444079545579219/4096)*u^9*(1-u)^2+(43477337471681058363/3276800)*u^10*(1-u)^1+(384588132685340787/409600)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive5_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5R_row5 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row5 p = (384588132685340787/409600)*u^0*(1-u)^11+(11610785911449781881/1310720)*u^1*(1-u)^10+(49020414491998114083/1310720)*u^2*(1-u)^9+(487925362524348809277/5242880)*u^3*(1-u)^8+(198259136198537676939/1310720)*u^4*(1-u)^7+(8814129961807364030997/52428800)*u^5*(1-u)^6+(1363226354320537165569/10485760)*u^6*(1-u)^5+(2928837600822508235241/41943040)*u^7*(1-u)^4+(67078020344088375441/2621440)*u^8*(1-u)^3+(2072465718850579265829/335544320)*u^9*(1-u)^2+(1542694086362886473727/1677721600)*u^10*(1-u)^1+(92822605667983958193/1342177280)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive5_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row5 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row5 p = (92822605667983958193/1342177280)*u^0*(1-u)^11+(2019855139013344753161/3355443200)*u^1*(1-u)^10+(62933292821134441971/20971520)*u^2*(1-u)^9+(476608637079738484749/41943040)*u^3*(1-u)^8+(84519949659649289979/2621440)*u^4*(1-u)^7+(17074184282508631641/262144)*u^5*(1-u)^6+(37557310366509405591/409600)*u^6*(1-u)^5+(7293310015461571161/81920)*u^7*(1-u)^4+(1197600872530959393/20480)*u^8*(1-u)^3+(254366104779139569/10240)*u^9*(1-u)^2+(123352950721623/20)*u^10*(1-u)^1+(2177958441261861/3200)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row5,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg5 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[5] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact5]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive5_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5R_positive5_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5R_positive5_2 p (by linarith) h1

def vertexAffine5R_row6 (p : ℚ) : ℚ := (22420944467712/25)+(-45926518730112/25)*p^1+(-8857431304704/1)*p^2+17868789292320*p^3+13631442199920*p^4+(-44344325315520/1)*p^5+184232655673920*p^6+(-559373489871840/1)*p^7+802000554642000*p^8+(-595089744308640/1)*p^9+226001897936640*p^10+(-35084453896800/1)*p^11

private theorem vertexAffine5R_exact6 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[6] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row6 p := by
  have H := clearedMoment_forward_eval 10 6 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row6,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive6_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row6 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row6 p = (22420944467712/25)*u^0*(1-u)^11+(235148759462304/25)*u^1*(1-u)^10+(220899182497056/5)*u^2*(1-u)^9+(1226081947821453/10)*u^3*(1-u)^8+(3571236328715415/16)*u^4*(1-u)^7+(55907775027647937/200)*u^5*(1-u)^6+(392624797691503557/1600)*u^6*(1-u)^5+(385810803187333677/2560)*u^7*(1-u)^4+(1296857486278293849/20480)*u^8*(1-u)^3+(141684974361406449/8192)*u^9*(1-u)^2+(282365703849527217/102400)*u^10*(1-u)^1+(636150245930809173/3276800)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive6_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5R_row6 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row6 p = (636150245930809173/3276800)*u^0*(1-u)^11+(2391451118506366353/1310720)*u^1*(1-u)^10+(20099457156953398383/2621440)*u^2*(1-u)^9+(99458069806108953351/5242880)*u^3*(1-u)^8+(160489765662096185253/5242880)*u^4*(1-u)^7+(1767278644112010176361/52428800)*u^5*(1-u)^6+(540044902284990998319/20971520)*u^6*(1-u)^5+(570775022402703007383/41943040)*u^7*(1-u)^4+(818775258933579959637/167772160)*u^8*(1-u)^3+(384848468838059060277/335544320)*u^9*(1-u)^2+(558511981961486397327/3355443200)*u^10*(1-u)^1+(16710122380130845659/1342177280)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive6_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row6 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row6 p = (16710122380130845659/1342177280)*u^0*(1-u)^11+(180272374472855056959/1677721600)*u^1*(1-u)^10+(46720308955570694217/83886080)*u^2*(1-u)^9+(46927914459645442581/20971520)*u^3*(1-u)^8+(17373302183574938727/2621440)*u^4*(1-u)^7+(1796556058008138459/131072)*u^5*(1-u)^6+(15995655984958536141/819200)*u^6*(1-u)^5+(781087296269153709/40960)*u^7*(1-u)^4+(257224630895898759/20480)*u^8*(1-u)^3+(27348700022973711/5120)*u^9*(1-u)^2+(1698169629380661/1280)*u^10*(1-u)^1+(234219157285509/1600)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row6,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg6 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[6] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact6]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive6_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5R_positive6_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5R_positive6_2 p (by linarith) h1

def vertexAffine5R_row7 (p : ℚ) : ℚ := (767311138944/5)+(-1612557342144/5)*p^1+(-1509874964640/1)*p^2+3125414043360*p^3+2131888384080*p^4+(-6215339758320/1)*p^5+25338953959200*p^6+(-81903526251120/1)*p^7+120229165213920*p^8+(-89915173074720/1)*p^9+34191605301840*p^10+(-5297764016160/1)*p^11

private theorem vertexAffine5R_exact7 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[7] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row7 p := by
  have H := clearedMoment_forward_eval 10 7 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row7,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive7_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row7 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row7 p = (767311138944/5)*u^0*(1-u)^11+(8037283192848/5)*u^1*(1-u)^10+7539776672022*u^2*(1-u)^9+(41785086984291/2)*u^3*(1-u)^8+(607503630262725/16)*u^4*(1-u)^7+(15187342841853777/320)*u^5*(1-u)^6+(26605086975665793/640)*u^6*(1-u)^5+(26076360484819953/1024)*u^7*(1-u)^4+(21847233065310639/2048)*u^8*(1-u)^3+(23782885816611915/8192)*u^9*(1-u)^2+(151007843108033289/327680)*u^10*(1-u)^1+(21148441967131101/655360)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive7_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5R_row7 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row7 p = (21148441967131101/655360)*u^0*(1-u)^11+(79176579739851951/262144)*u^1*(1-u)^10+(662127810515370171/524288)*u^2*(1-u)^9+(3255974965808884557/1048576)*u^3*(1-u)^8+(5212155157663851621/1048576)*u^4*(1-u)^7+(56796383689481009007/10485760)*u^5*(1-u)^6+(17112104099463052323/4194304)*u^6*(1-u)^5+(17736023133207531621/8388608)*u^7*(1-u)^4+(24761079033476300109/33554432)*u^8*(1-u)^3+(11229344788505062779/67108864)*u^9*(1-u)^2+(15706358335234902699/671088640)*u^10*(1-u)^1+(465448209479088633/268435456)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive7_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row7 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row7 p = (465448209479088633/268435456)*u^0*(1-u)^11+(2473323296528743029/167772160)*u^1*(1-u)^10+(1354069909846283049/16777216)*u^2*(1-u)^9+(91755887578162227/262144)*u^3*(1-u)^8+(571410483351515829/524288)*u^4*(1-u)^7+(151600684863603465/65536)*u^5*(1-u)^6+(546871329586603917/163840)*u^6*(1-u)^5+(1679619985546923/512)*u^7*(1-u)^4+(8877401119498653/4096)*u^8*(1-u)^3+(472602067163541/512)*u^9*(1-u)^2+(58721784835077/256)*u^10*(1-u)^1+(126555330447/5)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row7,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg7 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[7] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact7]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive7_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5R_positive7_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5R_positive7_2 p (by linarith) h1

def vertexAffine5R_row8 (p : ℚ) : ℚ := (101531501568/5)+(-218806253568/5)*p^1+(-198961378560/1)*p^2+422036375040*p^3+261818524800*p^4+(-684763228800/1)*p^5+2687908325760*p^6+(-9309503710080/1)*p^7+14005175546880*p^8+(-10558043919360/1)*p^9+4020162451200*p^10+(-621744076800/1)*p^11

private theorem vertexAffine5R_exact8 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[8] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row8 p := by
  have H := clearedMoment_forward_eval 10 8 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row8,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive8_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row8 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row8 p = (101531501568/5)*u^0*(1-u)^11+(1062144953856/5)*u^1*(1-u)^10+995008304304*u^2*(1-u)^9+2752904024136*u^3*(1-u)^8+(9988711511625/2)*u^4*(1-u)^7+(249225165810243/40)*u^5*(1-u)^6+(871221466538199/160)*u^6*(1-u)^5+(425839691676357/128)*u^7*(1-u)^4+(88919103413259/64)*u^8*(1-u)^3+(96437942518995/256)*u^9*(1-u)^2+(1219060989738963/20480)*u^10*(1-u)^1+(84876634739421/20480)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive8_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5R_row8 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row8 p = (84876634739421/20480)*u^0*(1-u)^11+(158186795666193/4096)*u^1*(1-u)^10+(2631427981072821/16384)*u^2*(1-u)^9+(3212877483431343/8192)*u^3*(1-u)^8+(20390194637722161/32768)*u^4*(1-u)^7+(109775411978248611/163840)*u^5*(1-u)^6+(65059567403404833/131072)*u^6*(1-u)^5+(8230264207354917/32768)*u^7*(1-u)^4+(88752689895600549/1048576)*u^8*(1-u)^3+(19141845246833337/1048576)*u^9*(1-u)^2+(50573374785264429/20971520)*u^10*(1-u)^1+(368253135789777/2097152)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive8_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row8 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row8 p = (368253135789777/2097152)*u^0*(1-u)^11+(30442315088486511/20971520)*u^1*(1-u)^10+(4538157699222189/524288)*u^2*(1-u)^9+(10921805275318119/262144)*u^3*(1-u)^8+(2256522197532309/16384)*u^4*(1-u)^7+(2464849836454005/8192)*u^5*(1-u)^6+(1126999379366091/2560)*u^6*(1-u)^5+(223057034574381/512)*u^7*(1-u)^4+(18484278769089/64)*u^8*(1-u)^3+(7885433844099/64)*u^9*(1-u)^2+(245121393447/8)*u^10*(1-u)^1+(67632906411/20)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row8,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg8 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[8] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact8]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive8_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5R_positive8_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5R_positive8_2 p (by linarith) h1

def vertexAffine5R_row9 (p : ℚ) : ℚ := (48752347392/25)+(-107685873792/25)*p^1+(-19022097024/1)*p^2+41311347840*p^3+23625302400*p^4+(-55790985600/1)*p^5+206047618560*p^6+(-770674020480/1)*p^7+1189406695680*p^8+(-903963836160/1)*p^9+344667052800*p^10+(-53209094400/1)*p^11

private theorem vertexAffine5R_exact9 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[9] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row9 p := by
  have H := clearedMoment_forward_eval 10 9 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row9,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive9_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row9 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row9 p = (48752347392/25)*u^0*(1-u)^11+(509354352864/25)*u^1*(1-u)^10+(476488479096/5)*u^2*(1-u)^9+(1316262049074/5)*u^3*(1-u)^8+(953528847075/2)*u^4*(1-u)^7+(118720454224617/200)*u^5*(1-u)^6+(103516962103989/200)*u^6*(1-u)^5+(201851634596283/640)*u^7*(1-u)^4+(168060493258749/1280)*u^8*(1-u)^3+(36314209086813/1024)*u^9*(1-u)^2+(571063018432347/102400)*u^10*(1-u)^1+(158076851644971/409600)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive9_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5R_row9 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row9 p = (158076851644971/409600)*u^0*(1-u)^11+(586456806110931/163840)*u^1*(1-u)^10+(4849232597420841/327680)*u^2*(1-u)^9+(23504876902544877/655360)*u^3*(1-u)^8+(36921948115225131/655360)*u^4*(1-u)^7+(392131795196866347/6553600)*u^5*(1-u)^6+(113930953113937113/2621440)*u^6*(1-u)^5+(111922576002235341/5242880)*u^7*(1-u)^4+(143946219866826699/20971520)*u^8*(1-u)^3+(57622848532605279/41943040)*u^9*(1-u)^2+(68954283326135529/419430400)*u^10*(1-u)^1+(1938516577874793/167772160)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive9_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row9 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row9 p = (1938516577874793/167772160)*u^0*(1-u)^11+(18832064228489043/209715200)*u^1*(1-u)^10+(6583173415861959/10485760)*u^2*(1-u)^9+(9240762792592737/2621440)*u^3*(1-u)^8+(4109550347346129/327680)*u^4*(1-u)^7+(463731367348683/16384)*u^5*(1-u)^6+(4305424012198407/102400)*u^6*(1-u)^5+(214630923175893/5120)*u^7*(1-u)^4+(71414328460293/2560)*u^8*(1-u)^3+(7630962775947/640)*u^9*(1-u)^2+(474851580147/160)*u^10*(1-u)^1+(65532090393/200)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row9,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg9 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[9] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact9]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive9_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5R_positive9_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5R_positive9_2 p (by linarith) h1

def vertexAffine5R_row10 (p : ℚ) : ℚ := (3023534304/25)+(-6841939104/25)*p^1+(-1174134528/1)*p^2+2609107200*p^3+1389830400*p^4+(-2997388800/1)*p^5+10135238400*p^6+(-41332032000/1)*p^7+65510726400*p^8+(-50200819200/1)*p^9+19167321600*p^10+(-2953843200/1)*p^11

private theorem vertexAffine5R_exact10 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[10] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row10 p := by
  have H := clearedMoment_forward_eval 10 10 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row10,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive10_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row10 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row10 p = (3023534304/25)*u^0*(1-u)^11+(31548392568/25)*u^1*(1-u)^10+(29470990752/5)*u^2*(1-u)^9+(81283852188/5)*u^3*(1-u)^8+29390090625*u^4*(1-u)^7+(1825959799251/50)*u^5*(1-u)^6+(12707523164511/400)*u^6*(1-u)^5+(3088950481449/160)*u^7*(1-u)^4+(10253936838663/1280)*u^8*(1-u)^3+(1103412418983/512)*u^9*(1-u)^2+(17264879156007/51200)*u^10*(1-u)^1+(4748321911851/204800)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row10,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive10_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5R_row10 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row10 p = (4748321911851/204800)*u^0*(1-u)^11+(17527021293411/81920)*u^1*(1-u)^10+(143999763047721/163840)*u^2*(1-u)^9+(692178823079037/327680)*u^3*(1-u)^8+(1075079949791211/327680)*u^4*(1-u)^7+(11237240114376507/3276800)*u^5*(1-u)^6+(3188072085120153/1310720)*u^6*(1-u)^5+(3014946549875421/2621440)*u^7*(1-u)^4+(3630149193145419/10485760)*u^8*(1-u)^3+(1285114853853999/20971520)*u^9*(1-u)^2+(1245555316556649/209715200)*u^10*(1-u)^1+(31743120552633/83886080)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row10,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive10_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row10 p := by
  let u := (p-(3/8))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row10 p = (31743120552633/83886080)*u^0*(1-u)^11+(250158156919083/104857600)*u^1*(1-u)^10+(134968962783879/5242880)*u^2*(1-u)^9+(245437691714397/1310720)*u^3*(1-u)^8+(119835514948149/163840)*u^4*(1-u)^7+(14033050761303/8192)*u^5*(1-u)^6+(132470180835867/51200)*u^6*(1-u)^5+(6657620387733/2560)*u^7*(1-u)^4+(2224433477133/1280)*u^8*(1-u)^3+(238205897307/320)*u^9*(1-u)^2+(14838968907/80)*u^10*(1-u)^1+(2048853933/100)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row10,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg10 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[10] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact10]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive10_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5R_positive10_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      exact vertexAffine5R_positive10_2 p (by linarith) h1

def vertexAffine5R_row11 (p : ℚ) : ℚ := (90910512/25)+(-210660912/25)*p^1+(-35126784/1)*p^2+79833600*p^3+39916800*p^4+(-79833600/1)*p^5+239500800*p^6+(-1077753600/1)*p^7+1756339200*p^8+(-1357171200/1)*p^9+518918400*p^10+(-79833600/1)*p^11

private theorem vertexAffine5R_exact11 (p : ℚ) :
    (fwdDiff (1 : ℚ))^[11] (vertexAffine5R_poly p).eval 32 = vertexAffine5R_row11 p := by
  have H := clearedMoment_forward_eval 10 11 32 vertexAffine5R_f vertexAffine5R_Y (0) p
  simp only [Nat.cast_ofNat] at H
  rw [vertexAffine5R_poly,H]
  norm_num [vertexAffine5R_f,vertexAffine5R_Y,vertexAffine5R_row11,ratFalling,Finset.sum_range_succ,Finset.prod_range_succ,Nat.choose] <;> ring

private theorem vertexAffine5R_positive11_0 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ (1/4)) :
    0 ≤ vertexAffine5R_row11 p := by
  let u := (p-0)/(1/4)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row11 p = (90910512/25)*u^0*(1-u)^11+(947350404/25)*u^1*(1-u)^10+(883708056/5)*u^2*(1-u)^9+(2433502764/5)*u^3*(1-u)^8+878325525*u^4*(1-u)^7+(54458172153/50)*u^5*(1-u)^6+(189051372279/200)*u^6*(1-u)^5+(183308779269/320)*u^7*(1-u)^4+(75808508391/320)*u^8*(1-u)^3+(32495562099/512)*u^9*(1-u)^2+(1011547477017/102400)*u^10*(1-u)^1+(138145614453/204800)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row11,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive11_1 (p : ℚ) (h0 : (1/4) ≤ p) (h1 : p ≤ (3/8)) :
    0 ≤ vertexAffine5R_row11 p := by
  let u := (p-(1/4))/(1/8)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row11 p = (138145614453/204800)*u^0*(1-u)^11+(507142064583/81920)*u^1*(1-u)^10+(4137491074563/163840)*u^2*(1-u)^9+(19703976260661/327680)*u^3*(1-u)^8+(30212840113533/327680)*u^4*(1-u)^7+(309934737568071/3276800)*u^5*(1-u)^6+(85392508414059/1310720)*u^6*(1-u)^5+(76791481102413/2621440)*u^7*(1-u)^4+(83726677776357/10485760)*u^8*(1-u)^3+(23285502895347/20971520)*u^9*(1-u)^2+(10018116578547/209715200)*u^10*(1-u)^1+(78064019649/83886080)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row11,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive11_2 (p : ℚ) (h0 : (3/8) ≤ p) (h1 : p ≤ (13/32)) :
    0 ≤ vertexAffine5R_row11 p := by
  let u := (p-(3/8))/(1/32)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row11 p = (78064019649/83886080)*u^0*(1-u)^11+(1431372246381/1677721600)*u^1*(1-u)^10+(117707027823/1342177280)*u^2*(1-u)^9+(623495043866079/5368709120)*u^3*(1-u)^8+(7742302755708213/10737418240)*u^4*(1-u)^7+(88208436173851917/42949672960)*u^5*(1-u)^6+(2970337429511286219/858993459200)*u^6*(1-u)^5+(2563075366527161871/687194767360)*u^7*(1-u)^4+(14420246382976907781/5497558138880)*u^8*(1-u)^3+(25722325205089344909/21990232555520)*u^9*(1-u)^2+(26522604110731389507/87960930222080)*u^10*(1-u)^1+(60388007050125262431/1759218604441600)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row11,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive11_3 (p : ℚ) (h0 : (13/32) ≤ p) (h1 : p ≤ (7/16)) :
    0 ≤ vertexAffine5R_row11 p := by
  let u := (p-(13/32))/(1/32)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row11 p = (60388007050125262431/1759218604441600)*u^0*(1-u)^11+(399042036444063991671/879609302220800)*u^1*(1-u)^10+(236705296157107476237/87960930222080)*u^2*(1-u)^9+(416411599007709759069/43980465111040)*u^3*(1-u)^8+(48332095148394658755/2199023255552)*u^4*(1-u)^7+(972581917629807494163/27487790694400)*u^5*(1-u)^6+(554490787410920316033/13743895347200)*u^6*(1-u)^5+(44819830694551735053/1374389534720)*u^7*(1-u)^4+(25186458982412365407/1374389534720)*u^8*(1-u)^3+(937722473826104043/137438953472)*u^9*(1-u)^2+(2603688100541584749/1717986918400)*u^10*(1-u)^1+(130768180880692509/858993459200)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row11,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_positive11_4 (p : ℚ) (h0 : (7/16) ≤ p) (h1 : p ≤ (1/2)) :
    0 ≤ vertexAffine5R_row11 p := by
  let u := (p-(7/16))/(1/16)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : 0 ≤ 1-u := by dsimp [u]; linarith
  have H : vertexAffine5R_row11 p = (130768180880692509/858993459200)*u^0*(1-u)^11+(106978866782579253/53687091200)*u^1*(1-u)^10+(31445838641712033/2684354560)*u^2*(1-u)^9+(857151856071819/20971520)*u^3*(1-u)^8+(394820782390881/4194304)*u^4*(1-u)^7+(985678281204309/6553600)*u^5*(1-u)^6+(278953648287237/1638400)*u^6*(1-u)^5+(349844051403/2560)*u^7*(1-u)^4+(780970002813/10240)*u^8*(1-u)^3+(3609807201/128)*u^9*(1-u)^2+(4977456561/800)*u^10*(1-u)^1+(15517656/25)*u^11*(1-u)^0 := by dsimp [vertexAffine5R_row11,u]; ring
  rw [H]
  positivity

private theorem vertexAffine5R_nonneg11 (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1/2) :
    0 ≤ (fwdDiff (1 : ℚ))^[11] (vertexAffine5R_poly p).eval 32 := by
  rw [vertexAffine5R_exact11]
  by_cases h_0 : p ≤ (1/4)
  · exact vertexAffine5R_positive11_0 p h0 h_0
  · have hL_0 : (1/4) ≤ p := by linarith
    by_cases h_1 : p ≤ (3/8)
    · exact vertexAffine5R_positive11_1 p (by linarith) h_1
    · have hL_1 : (3/8) ≤ p := by linarith
      by_cases h_2 : p ≤ (13/32)
      · exact vertexAffine5R_positive11_2 p (by linarith) h_2
      · have hL_2 : (13/32) ≤ p := by linarith
        by_cases h_3 : p ≤ (7/16)
        · exact vertexAffine5R_positive11_3 p (by linarith) h_3
        · have hL_3 : (7/16) ≤ p := by linarith
          exact vertexAffine5R_positive11_4 p (by linarith) h1

theorem vertexAffine5R_high (p : ℚ) (hp0 : 0 ≤ p) (hp : p ≤ 1/2) (n : ℕ) (hn : 32 ≤ n) :
    0 ≤ (vertexAffine5R_poly p).eval (n : ℚ) := by
  apply polynomial_eval_nonneg_of_forward (d:=11) (n₀:=32) (by exact natDegree_clearedMomentPoly _ _ _ _ _) hn
  intro s hs
  interval_cases s
  · exact vertexAffine5R_nonneg0 p hp0 hp
  · exact vertexAffine5R_nonneg1 p hp0 hp
  · exact vertexAffine5R_nonneg2 p hp0 hp
  · exact vertexAffine5R_nonneg3 p hp0 hp
  · exact vertexAffine5R_nonneg4 p hp0 hp
  · exact vertexAffine5R_nonneg5 p hp0 hp
  · exact vertexAffine5R_nonneg6 p hp0 hp
  · exact vertexAffine5R_nonneg7 p hp0 hp
  · exact vertexAffine5R_nonneg8 p hp0 hp
  · exact vertexAffine5R_nonneg9 p hp0 hp
  · exact vertexAffine5R_nonneg10 p hp0 hp
  · exact vertexAffine5R_nonneg11 p hp0 hp

#print axioms vertexAffine5R_high

end HTTrees.ForestAnalytic
