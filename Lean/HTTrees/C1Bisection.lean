module

public import HTTrees.C1GainBounds

@[expose] public section

namespace HTTrees.ForestAnalytic

def c1MomentTest (M D ε y : ℚ) : ℚ := M*y+D*c1MomentGain ε y

theorem c1MomentTest_increment {M D ε x y : ℚ}
    (hD : 0≤D) (hε : 0≤ε) (hx : 0≤x) (hxy : x≤y) (hy : y≤1/2) :
    (M-D/8)*(y-x)≤c1MomentTest M D ε y-c1MomentTest M D ε x := by
  have E := mul_le_mul_of_nonneg_left (c1MomentGain_plus_eighth_mono hε hx hxy hy) hD
  unfold c1MomentTest
  linarith only [E]

theorem c1MomentTest_strict {M D ε x y : ℚ}
    (hD : 0≤D) (hM : D/8<M) (hε : 0≤ε) (hx : 0≤x) (hxy : x<y) (hy : y≤1/2) :
    c1MomentTest M D ε x<c1MomentTest M D ε y := by
  have E := c1MomentTest_increment (M:=M) hD hε hx hxy.le hy
  have H := mul_pos (sub_pos.mpr hM) (sub_pos.mpr hxy)
  linarith only [E,H]

theorem c1MomentTest_above_gives_upper {K M D ε x y : ℚ}
    (hD : 0≤D) (hM : D/8<M) (hε : 0≤ε) (hx0 : 0≤x)
    (hy : y≤1/2) (hlo : c1MomentTest M D ε y≤K) (hhi : K<c1MomentTest M D ε x) :
    y<x := by
  by_contra! h
  rcases eq_or_lt_of_le h with rfl|h
  · exact (not_lt_of_ge hlo) hhi
  · exact (not_lt_of_ge hlo) (hhi.trans (c1MomentTest_strict hD hM hε hx0 h hy))

def c1Bisect (K M D ε : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, _, hi => hi
  | n+1, lo, hi =>
    let mid := (lo+hi)/2
    if K<c1MomentTest M D ε mid then c1Bisect K M D ε n lo mid
    else c1Bisect K M D ε n mid hi

theorem c1Bisect_upper {K M D ε y : ℚ}
    (hD : 0≤D) (hM : D/8<M) (hε : 0≤ε)
    (hTest : c1MomentTest M D ε y≤K) (n : ℕ) {lo hi : ℚ}
    (hlo : 0≤lo) (hhi : lo≤hi) (hhalf : hi≤1/2) (hy : y≤hi) :
    y≤c1Bisect K M D ε n lo hi := by
  induction n generalizing lo hi with
  | zero => exact hy
  | succ n ih =>
    rw [c1Bisect]
    dsimp only
    split
    · rename_i h
      have E := c1MomentTest_above_gives_upper hD hM hε (by linarith)
        (hy.trans hhalf) hTest h
      exact ih hlo (by linarith) (by linarith) E.le
    · exact ih (by linarith) (by linarith) hhalf hy

def c1Rho : ℚ := 38766/100000

def c1SupportRatio (r : ℚ) : ℚ := c1Rho-(44/100)/r

theorem c1_support_ratio_test {r : ℚ} (hr : 4≤r) :
    r-2<c1MomentTest (2*r-2) (2*r-3) (1/(4*(r-3))) (c1SupportRatio r) := by
  let R := c1SupportRatio r
  let den := 1+3*R-R^2/3+1/(12*(r-3))
  let s := r-4
  have rpos : 0<r := by linarith
  have rm : 0<r-3 := by linarith
  have hs : 0≤s := sub_nonneg.mpr hr
  have hR0 : 0≤R := by
    unfold R c1SupportRatio c1Rho
    have H := (div_le_iff₀ rpos).mpr (show (44/100 : ℚ)≤(38766/100000)*r by linarith)
    linarith only [H]
  have hR1 : R≤1/2 := by
    unfold R c1SupportRatio c1Rho
    have H : 0≤(44/100 : ℚ)/r := by positivity
    linarith only [H]
  have dpos : 0<den := by
    dsimp only [den]
    have H : 0≤R*(1/2-R) := mul_nonneg hR0 (by linarith)
    have E : 0≤1/(12*(r-3)) := by positivity
    nlinarith only [H,hR0,E]
  have hK : 0<(2*r-3) := by linarith
  have Hpoly : 12*(r-3)*r^3*(((2*r-2)*R-(r-2))*den+(2*r-3)*R*(1-R)) =
      (69615674215839/244140625000)+
      (17556936610393/39062500000)*s+
      (740795989861749/3906250000000)*s^2+
      (424378982079187/15625000000000)*s^3+
      (835908402863/976562500000)*s^4+
      (6767470113/15625000000000)*s^5 := by
    dsimp only [den,R,s,c1SupportRatio,c1Rho]
    field_simp [rpos.ne',rm.ne'] <;> ring
  have hPolyPos : 0<12*(r-3)*r^3*(((2*r-2)*R-(r-2))*den+(2*r-3)*R*(1-R)) := by
    rw [Hpoly]
    positivity
  have P := (mul_pos_iff_of_pos_left (show 0<12*(r-3)*r^3 by positivity)).mp hPolyPos
  have L : r-2<(2*r-2)*R+(2*r-3)*(R*(1-R)/den) := by
    have Z := (lt_div_iff₀ dpos).mpr (show ((r-2)-(2*r-2)*R)*den<(2*r-3)*R*(1-R) by linarith only [P])
    rw [mul_assoc,mul_div_assoc] at Z
    linarith only [Z]
  have Dpos := c1MomentDenom_pos (show (0:ℚ)≤1/(4*(r-3)) by positivity) hR0 hR1
  have Dle : c1MomentDenom (1/(4*(r-3))) R≤den := by
    unfold c1MomentDenom den
    have E := le_max_right 0 ((R^2-1/(4*(r-3)))/3)
    have F : (1/(4*(r-3)) : ℚ)/3=1/(12*(r-3)) := by rw [div_div]; congr 1; ring
    linarith only [E,F]
  have E : R*(1-R)/den≤c1MomentGain (1/(4*(r-3))) R := by
    exact (div_le_div_iff₀ dpos Dpos).mpr (mul_le_mul_of_nonneg_left Dle (mul_nonneg hR0 (by linarith)))
  exact L.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left E hK.le))

#print axioms c1Bisect_upper
#print axioms c1_support_ratio_test

end HTTrees.ForestAnalytic
