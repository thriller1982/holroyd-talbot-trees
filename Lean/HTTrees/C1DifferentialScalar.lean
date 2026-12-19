module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HTTrees.ForestAnalytic

def c1MomentDenom (ε y : ℚ) : ℚ := 1+3*y-max 0 ((y^2-ε)/3)

def c1MomentGain (ε y : ℚ) : ℚ := y*(1-y)/c1MomentDenom ε y

theorem c1MomentDenom_pos {ε y : ℚ} (hε : 0≤ε) (hy0 : 0≤y) (hy1 : y≤1/2) :
    0<c1MomentDenom ε y := by
  unfold c1MomentDenom
  have E := mul_nonneg hy0 (show 0≤1/2-y by linarith)
  have L : max 0 ((y^2-ε)/3)≤y/6 := max_le (by linarith) (by nlinarith only [E,hε])
  linarith

theorem c1Moment_combine {k m D y J V U ε : ℚ}
    (hy0 : 0≤y) (hy1 : y≤1/2) (hJ : 0≤J) (hV0 : 0≤V) (hV : V≤J*y)
    (hU : 0≤U) (hε : 0≤ε) (hJensen : V^2≤J*(U+ε*J))
    (hEuler : k=m*y+J-V) (hDiff : D*y≤J+3*V-U/3) :
    m*y+D*c1MomentGain ε y≤k := by
  have hDen := c1MomentDenom_pos hε hy0 hy1
  have E : D*y≤J*c1MomentDenom ε y := by
    rcases eq_or_lt_of_le hJ with hJ0|hJp
    · have hV' : V=0 := by rw [← hJ0,zero_mul] at hV; linarith
      rw [← hJ0,hV'] at hDiff
      rw [← hJ0,zero_mul]
      linarith only [hDiff,hU]
    · let x := V/J
      have hx0 : 0≤x := div_nonneg hV0 hJ
      have hx1 : x≤y := (div_le_iff₀ hJp).mpr (by simpa only [mul_comm] using hV)
      have hxV : x*J=V := div_mul_cancel₀ V (ne_of_gt hJp)
      unfold c1MomentDenom
      by_cases h : y^2≤ε
      · rw [max_eq_left (by linarith)]
        linarith only [hDiff,hV,hU]
      · rw [max_eq_right (by linarith)]
        have hsq : J*(x^2-ε)≤U := by
          apply (mul_le_mul_iff_right₀ hJp).mp
          rw [← hxV,mul_pow] at hJensen
          nlinarith only [hJensen]
        have hpoly : 3*x-x^2/3≤3*y-y^2/3 := by
          have H := mul_nonneg (sub_nonneg.mpr hx1) (show 0≤3-(x+y)/3 by linarith)
          nlinarith only [H]
        have M := mul_le_mul_of_nonneg_right hpoly hJ
        rw [← hxV] at hDiff
        nlinarith only [hDiff,hsq,M]
  have F := mul_le_mul_of_nonneg_right E (show 0≤1-y by linarith)
  have L : D*c1MomentGain ε y≤J*(1-y) := by
    unfold c1MomentGain
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hDen).mpr
    linarith only [F]
  nlinarith only [hEuler,L,hV]

theorem c1Moment_combine_raw {k m D A Y J V U ε : ℚ}
    (hA : 0<A) (hY : 0≤Y) (hYmax : 2*Y≤A) (hJ : 0≤J) (hV0 : 0≤V)
    (hV : A*V≤J*Y) (hU : 0≤U) (hε : 0≤ε) (hJensen : V^2≤J*(U+ε*J))
    (hEuler : k*A=m*Y+J-V) (hDiff : D*Y≤J+3*V-U/3) :
    m*(Y/A)+D*c1MomentGain ε (Y/A)≤k := by
  have hAn : A≠0 := ne_of_gt hA
  apply c1Moment_combine (y:=Y/A) (J:=J/A) (V:=V/A) (U:=U/A)
    (div_nonneg hY hA.le) ((div_le_iff₀ hA).mpr (by linarith)) (div_nonneg hJ hA.le)
    (div_nonneg hV0 hA.le) ?_ (div_nonneg hU hA.le) hε ?_ ?_ ?_
  · have L := div_le_div_of_nonneg_right hV (sq_nonneg A)
    convert L using 1 <;> field_simp <;> ring
  · have L := div_le_div_of_nonneg_right hJensen (sq_nonneg A)
    convert L using 1 <;> field_simp <;> ring
  · apply (mul_left_cancel₀ hAn)
    field_simp
    linarith only [hEuler]
  · have L := div_le_div_of_nonneg_right hDiff hA.le
    convert L using 1 <;> field_simp <;> ring

#print axioms c1Moment_combine
#print axioms c1Moment_combine_raw

end HTTrees.ForestAnalytic
