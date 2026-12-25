module

public import HTTrees.TreeLargeOrderBound
public import HTTrees.ForestTemplateD1

@[expose] public section

namespace HTTrees.Exterior
 
open ForestAnalytic

def matchingDeltaStar (t : ℚ) : ℚ := 1-(145/100*t+75625/1000000)/(7753125/10000000)

def matchingDelta (r t : ℚ) : ℚ := matchingDeltaStar t-(48/100)/r

def matchingBStar (t : ℚ) : ℚ := t+(1-templateR)*matchingDeltaStar t

def matchingAlpha (r t X : ℚ) : ℚ := matchingDelta r t*(5/100*X+(43/100)/r)

theorem matching_delta_bounds {r t : ℚ} (hr : 62≤r)
    (ht : 362/1000≤t) (ht' : t≤templateR-(35/100)/r) :
    (17745/100000:ℚ)<matchingDelta r t ∧ matchingDelta r t≤matchingDeltaStar t ∧
      matchingDeltaStar t<22545/100000 := by
  have rp : 0<r := by linarith
  have ri : 0≤1/r := by positivity
  have ru : 1/r≤1/62 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
  have E₀ : (35/100:ℚ)/r=(35/100)*(1/r) := by ring
  have E₁ : (48/100:ℚ)/r=(48/100)*(1/r) := by ring
  unfold matchingDelta matchingDeltaStar
  rw [E₁]
  rw [E₀] at ht'
  rw [one_div] at ri ru ⊢
  norm_num [templateR] at ht'
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem matching_first_brace_aux {t X k : ℚ}
    (hX : 0≤X) (hX' : X≤441/1000)
    (h : (t≤368/1000 ∧ k=6) ∨ (t≤372/1000 ∧ k=5)) :
    (37/100000:ℚ)< 2*matchingBStar t-1+(1989/100000)*X*(1-X)+
      (6/1000)*max (1-k*X) 0 := by
  rcases h with ⟨ht,rfl⟩|⟨ht,rfl⟩
  · by_cases T : X≤1/6
    · rw [max_eq_left (by linarith)]
      have J := mul_nonneg hX (show 0≤1/6-X by linarith)
      unfold matchingBStar matchingDeltaStar
      norm_num [templateR] at *
      nlinarith only [ht,hX,T,J]
    · rw [max_eq_right (by linarith)]
      have J := mul_nonneg (show 0≤X-1/6 by linarith) (show 0≤441/1000-X by linarith)
      unfold matchingBStar matchingDeltaStar
      norm_num [templateR] at *
      nlinarith only [ht,T,hX',J]
  · by_cases T : X≤1/5
    · rw [max_eq_left (by linarith)]
      have J := mul_nonneg hX (show 0≤1/5-X by linarith)
      unfold matchingBStar matchingDeltaStar
      norm_num [templateR] at *
      nlinarith only [ht,hX,T,J]
    · rw [max_eq_right (by linarith)]
      have J := mul_nonneg (show 0≤X-1/5 by linarith) (show 0≤441/1000-X by linarith)
      unfold matchingBStar matchingDeltaStar
      norm_num [templateR] at *
      nlinarith only [ht,T,hX',J]

/-- M1 first-range numerical contradiction. The substantive input is the
graph-side terminal support budget, with order excess expressed as rX. -/
theorem matching_first_range_budget_impossible {r t X k : ℚ} (hr : 62≤r)
    (ht : 362/1000≤t) (ht' : t≤372/1000)
    (hX : 0≤X) (hX' : X≤441/1000)
    (h : (t≤368/1000 ∧ k=6) ∨ (t≤372/1000 ∧ k=5))
    (hBudget : 2*r*(t+(1-templateR)*matchingDelta r t)+
      (2*r-2*r*X-5)*matchingAlpha r t X+(3/1000)*max (2*r-2*k*r*X-5) 0
      ≤r-1+t+10/100) : False := by
  have rp : 0<r := by linarith
  have ri : 0≤1/r := by positivity
  have ru : 1/r≤1/62 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
  have Dlo : (1989/10000:ℚ)≤matchingDelta r t := by
    unfold matchingDelta matchingDeltaStar
    rw [show (48/100:ℚ)/r=(48/100)*(1/r) by ring]
    linarith only [ht',ru]
  have Dhi : matchingDelta r t≤22545/100000 := by
    unfold matchingDelta matchingDeltaStar
    rw [show (48/100:ℚ)/r=(48/100)*(1/r) by ring]
    linarith only [ht,ri]
  have U : (43/100:ℚ)/r=(43/100)*(1/r) := by ring
  have alo : 0≤5/100*X+(43/100)/r := by positivity
  have ahi : matchingAlpha r t X≤66/10000 := by
    unfold matchingAlpha
    rw [U]
    have L := mul_le_mul Dhi (show 5/100*X+43/100*(1/r)≤5/100*(441/1000)+43/100*(1/62) by linarith)
      (by rw [← U]; exact alo) (by norm_num)
    exact L.trans (by norm_num)
  have aLow : (1989/10000)*(5/100*X+(43/100)/r)≤matchingAlpha r t X :=
    mul_le_mul_of_nonneg_right Dlo alo
  have A := mul_le_mul_of_nonneg_left aLow (show 0≤2*r*(1-X) by exact mul_nonneg (by positivity) (by linarith))
  have E : 2*r*(1-X)*((1989/10000)*(5/100*X+(43/100)/r))=
      r*((1989/100000)*X*(1-X))+(86/100)*(1989/10000)*(1-X) := by
    field_simp [rp.ne']
    ring
  rw [E] at A
  have W : 2*r*(t+(1-templateR)*matchingDelta r t)=2*r*matchingBStar t-(96/100)*(1-templateR) := by
    unfold matchingBStar matchingDelta
    field_simp [rp.ne']
    ring
  have maxBound : 2*r*max (1-k*X) 0-5≤max (2*r-2*k*r*X-5) 0 := by
    by_cases H : 0≤1-k*X
    · rw [max_eq_left H]
      have K : 2*r*(1-k*X)-5=2*r-2*k*r*X-5 := by ring
      rw [K]
      exact le_max_left _ _
    · rw [max_eq_right (by linarith)]
      have := le_max_right (2*r-2*k*r*X-5) (0:ℚ)
      linarith
  have L := mul_lt_mul_of_pos_left (matching_first_brace_aux hX hX' h) rp
  rw [W] at hBudget
  norm_num [templateR] at *
  nlinarith only [A,ahi,L,hBudget,maxBound,hr,hX',ht']

def matchingG (t : ℚ) : ℚ :=
  min (5/1000) ((1-templateR)/(1+templateR)*(t-(1+2*templateR)*matchingDeltaStar t))

def matchingSecondBrace (t X : ℚ) : ℚ :=
  2*matchingBStar t-1+2*(1-X)*matchingG t

private theorem matching_second_scalar {t X : ℚ}
    (h : (372/1000≤t ∧ t≤380/1000 ∧ X=269/1000) ∨
      (380/1000≤t ∧ t≤templateR ∧ X=131/1000)) :
    0<matchingG t ∧ 0<matchingSecondBrace t X ∧
    0<62*matchingSecondBrace t X-17*matchingG t+1-t-10/100-(96/100)*(1-templateR)+
      (2*(1-X)-17/62)*(43/100)*(matchingDeltaStar t-(48/100)/62) := by
  rcases h with ⟨hl,hu,rfl⟩|⟨hl,hu,rfl⟩ <;>
    unfold matchingSecondBrace matchingG matchingBStar matchingDeltaStar <;>
    norm_num [templateR, min_def] at * <;>
    split <;> refine ⟨?_,?_,?_⟩ <;> (norm_num at * <;> linarith only [hl,hu])

/-- M1 second-range numerical contradiction, isolating the graph budget. -/
theorem matching_second_range_budget_impossible {r t X Y : ℚ} (hr : 62≤r)
    (ht : t≤templateR-(35/100)/r) (hX : 0≤X) (hXY : X≤Y)
    (h : (372/1000≤t ∧ t≤380/1000 ∧ Y=269/1000) ∨
      (380/1000≤t ∧ t≤templateR ∧ Y=131/1000))
    (hBudget : 2*r*(t+(1-templateR)*matchingDelta r t)+
      (2*r-2*r*X-17)*(matchingAlpha r t X+matchingG t)≤r-1+t+10/100) : False := by
  have rp : 0<r := by linarith
  have U : (48/100:ℚ)/r=(48/100)*(1/r) := by ring
  have ru : 1/r≤1/62 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
  have htl : (362/1000:ℚ)≤t := by rcases h with ⟨H,_,_⟩|⟨H,_,_⟩ <;> linarith
  obtain ⟨Dpos,_,_⟩ := matching_delta_bounds hr htl ht
  have Yhi : Y≤269/1000 := by rcases h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> norm_num
  have Dlo : matchingDeltaStar t-(48/100)/62≤matchingDelta r t := by
    unfold matchingDelta
    rw [U]
    linarith only [ru]
  have DSpos : 0≤matchingDeltaStar t-(48/100)/62 := by
    have H := matching_delta_bounds (r:=62) (by norm_num) (t:=templateR-35/100/62)
      (by norm_num [templateR]) le_rfl
    have ht' : t≤templateR := by exact ht.trans (by linarith only [show (0:ℚ)≤(35/100)/r by positivity])
    unfold matchingDeltaStar
    norm_num [templateR] at ht'
    linarith only [ht']
  have T : 0≤2*(1-Y)-17/62 := by linarith
  have AA : (43/100)*(matchingDeltaStar t-(48/100)/62)≤r*matchingAlpha r t X := by
    have H := mul_le_mul_of_nonneg_left Dlo (show (0:ℚ)≤43/100 by norm_num)
    have J := mul_nonneg (show 0≤matchingDelta r t by linarith) (show 0≤r*(5/100)*X by positivity)
    have K : r*matchingAlpha r t X=matchingDelta r t*(r*(5/100)*X+43/100) := by
      unfold matchingAlpha
      field_simp [rp.ne']
    rw [K]
    nlinarith only [H,J]
  have F : (2*(1-Y)-17/62)*r≤2*r-2*r*X-17 := by
    have H := mul_le_mul_of_nonneg_left hXY (show 0≤2*r by positivity)
    nlinarith only [H,hr]
  have AN : 0≤matchingAlpha r t X := by
    unfold matchingAlpha
    exact mul_nonneg (by linarith) (by positivity)
  have AL : (2*(1-Y)-17/62)*((43/100)*(matchingDeltaStar t-(48/100)/62)) ≤
      (2*r-2*r*X-17)*matchingAlpha r t X :=
    (mul_le_mul_of_nonneg_left AA T).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right F AN)
  obtain ⟨gp,mp,sp⟩ := matching_second_scalar h
  have gLower := mul_le_mul_of_nonneg_right (show 2*r*(1-Y)-17≤2*r-2*r*X-17 by
    nlinarith only [mul_le_mul_of_nonneg_left hXY (show 0≤2*r by positivity)]) gp.le
  have W : 2*r*(t+(1-templateR)*matchingDelta r t)=2*r*matchingBStar t-(96/100)*(1-templateR) := by
    unfold matchingBStar matchingDelta
    field_simp [rp.ne']
    ring
  have M := mul_le_mul_of_nonneg_right hr mp.le
  rw [W,mul_add] at hBudget
  unfold matchingSecondBrace at M sp
  nlinarith only [hBudget,AL,gLower,M,sp]

def matchingLambda : ℚ := (1-templateR)/(1+templateR)

/-- M8 local compensation. At most three incident terminal supports
can be paid for by a vertex's unused adjusted weight. -/
theorem matching_terminal_reserve {δ h e A g k : ℚ}
    (hk : 0≤k) (hg : 0≤g) (hg' : g≤matchingLambda*(h-templateR*δ))
    (hA : e/templateR≤A)
    (hcap : k≤3 ∨ e≤h-g/matchingLambda) :
    k*g≤k*matchingLambda*max (h-e) 0 +
      min (k*g) (max (A-e-(1-templateR)*δ) 0) := by
  have lp : 0<matchingLambda := by norm_num [matchingLambda,templateR]
  have z0 : 0≤min (k*g) (max (A-e-(1-templateR)*δ) 0) :=
    le_min (mul_nonneg hk hg) (le_max_right _ _)
  have pay : e≤h-g/matchingLambda →
      k*g≤k*matchingLambda*max (h-e) 0 := by
    intro he
    have H := (div_le_iff₀ lp).mp (show g/matchingLambda≤h-e by linarith)
    have J := mul_le_mul_of_nonneg_left (le_max_left (h-e) (0:ℚ)) lp.le
    have I := mul_le_mul_of_nonneg_left (show g≤matchingLambda*max (h-e) 0 by nlinarith only [H,J]) hk
    simpa only [mul_assoc] using I
  rcases hcap with k3|he
  · by_cases hev : e≤templateR*δ
    · have hJ := mul_le_mul_of_nonneg_left
        (show h-templateR*δ≤h-e by linarith) lp.le
      have hB := (div_le_iff₀ lp).mpr (show g≤(h-e)*matchingLambda by nlinarith only [hg',hJ])
      exact (pay (by linarith only [hB])).trans (le_add_of_nonneg_right z0)
    · have U : 0≤e-templateR*δ := by linarith
      have s : 3*matchingLambda≤(1-templateR)/templateR := by norm_num [matchingLambda,templateR]
      have m := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right k3 lp.le).trans s) U
      have B : k*matchingLambda*(e-templateR*δ)≤A-e-(1-templateR)*δ := by
        have I : ((1-templateR)/templateR)*(e-templateR*δ) =
            e/templateR-e-(1-templateR)*δ := by
          norm_num [templateR] <;> ring
        rw [I] at m
        linarith only [m,hA]
      have T := mul_le_mul_of_nonneg_left hg' hk
      have S := mul_le_mul_of_nonneg_left (le_max_left (h-e) (0:ℚ)) (mul_nonneg hk lp.le)
      by_cases W : k*g≤max (A-e-(1-templateR)*δ) 0
      · rw [min_eq_left W]
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg hk lp.le) (le_max_right _ _))
      · rw [min_eq_right (by linarith)]
        have C := le_max_left (A-e-(1-templateR)*δ) (0:ℚ)
        nlinarith only [B,C,T,S]
  · exact (pay he).trans (le_add_of_nonneg_right z0)

#print axioms matching_delta_bounds
#print axioms matching_first_range_budget_impossible
#print axioms matching_second_range_budget_impossible
#print axioms matching_terminal_reserve

end HTTrees.Exterior
