module

public import HTTrees.C1DifferentialScalar

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem c1MomentGain_nonneg {ε x : ℚ} (hε : 0≤ε) (hx0 : 0≤x) (hx1 : x≤1/2) :
    0≤c1MomentGain ε x :=
  div_nonneg (mul_nonneg hx0 (by linarith)) (c1MomentDenom_pos hε hx0 hx1).le

theorem c1MomentGain_le {ε x : ℚ} (hε : 0≤ε) (hx0 : 0≤x) (hx1 : x≤1/2) :
    c1MomentGain ε x≤23/200 := by
  apply (div_le_iff₀ (c1MomentDenom_pos hε hx0 hx1)).mpr
  have E : max 0 ((x^2-ε)/3)≤x^2/3 := max_le (by positivity) (by linarith)
  unfold c1MomentDenom
  have H := sq_nonneg (x-393/1154)
  nlinarith only [H,E]

private def c1PieceDen (c a x : ℚ) : ℚ := c+3*x-a*x^2

private theorem c1PieceDen_pos {c a x : ℚ} (hc : 1≤c) (ha : a≤1/3)
    (hx : 0≤x) (hx' : x≤1/2) : 0<c1PieceDen c a x := by
  unfold c1PieceDen
  have A := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have B := mul_nonneg hx (show 0≤1/2-x by linarith)
  nlinarith only [hc,hx,A,B]

private theorem c1Piece_monotone {c a x y : ℚ} (hc : 1≤c) (ha : 0≤a) (ha' : a≤1/3)
    (hx : 0≤x) (hxy : x≤y) (hy : y≤1/2) :
    x*(1-x)/c1PieceDen c a x + x/8 ≤ y*(1-y)/c1PieceDen c a y + y/8 := by
  have hx' : x≤1/2 := hxy.trans hy
  have hy0 : 0≤y := hx.trans hxy
  have X := c1PieceDen_pos hc ha' hx hx'
  have Y := c1PieceDen_pos hc ha' hy0 hy
  let L := a^2*x^2*y^2+(c-1)^2+(c-1)*(10-5*(x+y)-a*(x^2+y^2))+
    a*x*y*(8-3*(x+y))-a*(x^2+y^2)+(9-5*(x+y)-15*x*y)
  have Qx := mul_nonneg hx (show 0≤1/2-x by linarith)
  have Qy := mul_nonneg hy0 (show 0≤1/2-y by linarith)
  have Qxy := mul_le_mul_of_nonneg_right hx' hy0
  have Hsum : x^2+y^2≤1/2 := by nlinarith only [Qx,Qy,hx',hy]
  have Haxy := mul_le_mul ha' Hsum (by positivity) (by norm_num)
  have HL : 0≤L := by
    have H₀ := mul_nonneg (sq_nonneg a) (mul_nonneg (sq_nonneg x) (sq_nonneg y))
    have H₁ := sq_nonneg (c-1)
    have H₂ := mul_nonneg (sub_nonneg.mpr hc) (show 0≤10-5*(x+y)-a*(x^2+y^2) by linarith only [Haxy,hx',hy])
    have H₃ := mul_nonneg (mul_nonneg (mul_nonneg ha hx) hy0) (show 0≤8-3*(x+y) by linarith)
    dsimp only [L]
    nlinarith only [H₀,H₁,H₂,H₃,Haxy,Qxy,hx',hy]
  have H := mul_nonneg (sub_nonneg.mpr hxy) HL
  have K : 0<(8*c1PieceDen c a x)*c1PieceDen c a y := mul_pos (mul_pos (by norm_num) X) Y
  apply (mul_le_mul_iff_left₀ K).mp
  have E₀ : (x*(1-x)/c1PieceDen c a x+x/8)*((8*c1PieceDen c a x)*c1PieceDen c a y) =
      (8*(x*(1-x))+x*c1PieceDen c a x)*c1PieceDen c a y := by field_simp
  have E₁ : (y*(1-y)/c1PieceDen c a y+y/8)*((8*c1PieceDen c a x)*c1PieceDen c a y) =
      (8*(y*(1-y))+y*c1PieceDen c a y)*c1PieceDen c a x := by field_simp
  rw [E₀,E₁]
  dsimp only [L,c1PieceDen] at H ⊢
  linarith only [H]

theorem c1MomentGain_plus_eighth_mono {ε x y : ℚ}
    (hε : 0≤ε) (hx : 0≤x) (hxy : x≤y) (hy : y≤1/2) :
    c1MomentGain ε x + x/8 ≤ c1MomentGain ε y+y/8 := by
  let F (c a t : ℚ) := t*(1-t)/c1PieceDen c a t
  have E (t : ℚ) (ht : 0≤t) (ht' : t≤1/2) :
      c1MomentGain ε t = max (F 1 0 t) (F (1+ε/3) (1/3) t) := by
    have Z₀ := c1PieceDen_pos (c:=1) (a:=0) le_rfl (by norm_num) ht ht'
    have Z₁ := c1PieceDen_pos (c:=1+ε/3) (a:=1/3) (by linarith) le_rfl ht ht'
    have C : c1PieceDen (1+ε/3) (1/3) t = (1+3*t)-(t^2-ε)/3 := by unfold c1PieceDen; ring
    have C₀ : c1PieceDen 1 0 t=1+3*t := by simp [c1PieceDen]
    have K : 0≤t*(1-t) := mul_nonneg ht (by linarith)
    dsimp only [F,c1MomentGain,c1MomentDenom]
    by_cases h : 0≤(t^2-ε)/3
    · have hden : c1PieceDen (1+ε/3) (1/3) t≤c1PieceDen 1 0 t := by rw [C,C₀]; linarith
      have hF : t*(1-t)/c1PieceDen 1 0 t≤t*(1-t)/c1PieceDen (1+ε/3) (1/3) t :=
        (div_le_div_iff₀ Z₀ Z₁).mpr (mul_le_mul_of_nonneg_left hden K)
      rw [max_eq_right h,max_eq_right hF,C]
    · have hden : c1PieceDen 1 0 t≤c1PieceDen (1+ε/3) (1/3) t := by rw [C,C₀]; linarith
      have hF : t*(1-t)/c1PieceDen (1+ε/3) (1/3) t≤t*(1-t)/c1PieceDen 1 0 t :=
        (div_le_div_iff₀ Z₁ Z₀).mpr (mul_le_mul_of_nonneg_left hden K)
      rw [max_eq_left (by linarith : (t^2-ε)/3≤0),max_eq_left hF,C₀,sub_zero]
  rw [E x hx (hxy.trans hy),E y (hx.trans hxy) hy,max_add,max_add]
  exact max_le_max (c1Piece_monotone le_rfl le_rfl (by norm_num) hx hxy hy)
    (c1Piece_monotone (by linarith : 1≤1+ε/3) (by norm_num) le_rfl hx hxy hy)

#print axioms c1MomentGain_le
#print axioms c1MomentGain_plus_eighth_mono

end HTTrees.ForestAnalytic
