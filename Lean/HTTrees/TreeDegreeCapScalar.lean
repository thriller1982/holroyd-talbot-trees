module

public import HTTrees.TreeMatchingComplete

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic

def degreeCutFactor (u : ℚ) : ℚ := 1/4+u/(4*(2-5*u))

theorem degree_cut_factor_bound {u : ℚ} (u0 : 0≤u) (u1 : u≤1/62) :
    let c := degreeCutFactor u
    1+c+c^2*(1+c)/2≤12890625/10000000+(18/100)*u := by
  let d := u/(4*(2-5*u))
  have p : 0<4*(2-5*u) := by linarith
  have d0 : 0≤d := div_nonneg u0 p.le
  have D : d≤(62/476)*u := by
    apply (div_le_iff₀ p).mpr
    have H := mul_nonneg u0 (sub_nonneg.mpr u1)
    nlinarith only [H]
  have C : d≤1/476 := by linarith only [D,u1]
  have E := mul_le_mul_of_nonneg_right C d0
  have F := mul_le_mul_of_nonneg_right E d0
  change 1+(1/4+d)+(1/4+d)^2*(1+(1/4+d))/2≤12890625/10000000+(18/100)*u
  nlinarith only [D,C,E,F,u0]

/-- The three local ratio rows imply the common .41 cap
when the dyadic cut lies at or below 165/256. -/
theorem degree_small_cut_numeric {u Y y : ℚ} (u0 : 0≤u) (u1 : u≤1/62)
    (Y0 : 0≤Y) (y0 : 0≤y)
    (hrow : (Y≤82/100 ∧ y≤templateR-(115/1000)*u) ∨
      (Y≤705/1000 ∧ y≤40/100) ∨ (Y≤54/100 ∧ y≤1/2)) :
    Y*y*(1+degreeCutFactor u+(degreeCutFactor u)^2*(1+degreeCutFactor u)/2)<41/100 := by
  have E := mul_le_mul_of_nonneg_left (degree_cut_factor_bound u0 u1) (mul_nonneg Y0 y0)
  apply lt_of_le_of_lt E
  have P : 0≤(12890625/10000000:ℚ)+(18/100)*u := by positivity
  rcases hrow with ⟨Ys,ys⟩|⟨Ys,ys⟩|⟨Ys,ys⟩
  · have H := mul_le_mul_of_nonneg_right (mul_le_mul Ys ys y0 (by norm_num)) P
    have J : (82/100)*(templateR-(115/1000)*u)*(12890625/10000000+(18/100)*u)<41/100 := by
      norm_num [templateR]
      nlinarith only [u0,sq_nonneg u]
    exact H.trans_lt J
  · have H := mul_le_mul_of_nonneg_right (mul_le_mul Ys ys y0 (by norm_num)) P
    exact H.trans_lt (by linarith only [u1])
  · have H := mul_le_mul_of_nonneg_right (mul_le_mul Ys ys y0 (by norm_num)) P
    exact H.trans_lt (by linarith only [u1])

def degreeCutBracket (u y : ℚ) : ℚ :=
  (4/3)*y-(147/100)*y^2+((35/100)*y+(147/100)*(151/1000))*u

theorem degree_bracket_le_rho {u y : ℚ} (u0 : 0≤u) (y0 : 0≤y) (y1 : y≤templateR) :
    degreeCutBracket u y≤degreeCutBracket u templateR := by
  have E := mul_nonneg (sub_nonneg.mpr y1)
    (show 0≤4/3-(147/100)*(templateR+y)+(35/100)*u by
      norm_num [templateR] at y1 ⊢
      linarith only [y1,u0])
  unfold degreeCutBracket
  nlinarith only [E]

theorem degree_bracket_global {u y : ℚ} (u0 : 0≤u) (y1 : y≤1/2) :
    degreeCutBracket u y≤((4/3)^2/(4*(147/100)))+((175/1000)+(147/100)*(151/1000))*u := by
  have E := mul_le_mul_of_nonneg_right y1 u0
  unfold degreeCutBracket
  nlinarith only [E,sq_nonneg (y-(4/3)/(2*(147/100)))]

/-- S5: the residual dyadic range cannot carry a violating family. -/
theorem degree_middle_cut_numeric {a Q u Y y : ℚ}
    (a0 : 362/1000≤a) (a1 : a≤templateR) (u0 : 0≤u) (u1 : u≤1/62)
    (Q0 : templateQ0 a+(53/100)*u≤Q) (Y0 : 0≤Y) (y0 : 0≤y)
    (hrow : (Y≤Q ∧ y≤templateR) ∨ (Y≤705/1000 ∧ y≤1/2)) :
    (147/100)*a+Y*degreeCutBracket u y+(1/100)*u<Q := by
  rcases hrow with ⟨hY,hy⟩|⟨hY,hy⟩
  · let c := degreeCutBracket u templateR
    have c0 : 0≤c := by
      dsimp [c,degreeCutBracket]
      norm_num [templateR]
      linarith only [u0]
    have c1 : c≤1 := by
      dsimp [c,degreeCutBracket]
      norm_num [templateR]
      linarith only [u1]
    have E := mul_le_mul hY (degree_bracket_le_rho u0 y0 hy) (by
      unfold degreeCutBracket
      have L := mul_nonneg y0 (show 0≤4/3-(147/100)*y by norm_num [templateR] at hy; linarith only [hy])
      have R := mul_nonneg u0 (show 0<=(35/100)*y+(147/100)*(151/1000) by positivity)
      nlinarith only [L,R]) (Y0.trans hY)
    have F := mul_le_mul_of_nonneg_right Q0 (sub_nonneg.mpr c1)
    have slope : (1-c)/(61234/100000)≤147/100 := by
      dsimp [c,degreeCutBracket]
      norm_num [templateR]
      linarith only [u0]
    have L := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr slope)
    have V : (147/100)*templateR+(1/100)*u<
        (templateQ0 templateR+(53/100)*u)*(1-c) := by
      have vv := mul_nonneg u0 (sub_nonneg.mpr u1)
      dsimp [c,degreeCutBracket,templateQ0]
      norm_num [templateR]
      nlinarith only [u0,u1,vv]
    unfold templateQ0 at *
    nlinarith only [V,L,F,E]
  · let c : ℚ := (4/3)^2/(4*(147/100))+((175/1000)+(147/100)*(151/1000))*u
    have E := mul_le_mul hY (degree_bracket_global u0 hy) (by
      unfold degreeCutBracket
      have L := mul_nonneg y0 (show 0≤4/3-(147/100)*y by linarith only [hy])
      have R := mul_nonneg u0 (show 0<=(35/100)*y+(147/100)*(151/1000) by positivity)
      nlinarith only [L,R]) (by norm_num : (0:ℚ)≤705/1000)
    have F : (147/100)*a+(705/1000)*c+(1/100)*u<templateQ0 a+(53/100)*u := by
      unfold c templateQ0
      linarith only [a0,u0]
    change Y*degreeCutBracket u y≤(705/1000)*c at E
    linarith only [E,F,Q0]

#print axioms degree_small_cut_numeric
#print axioms degree_middle_cut_numeric

end HTTrees.Exterior
