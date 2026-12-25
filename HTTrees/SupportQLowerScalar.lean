module

public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem support_Q_lower {a Q d Y e eps : ℚ}
    (hd : 0≤d) (hY : 0≤Y) (he : 0≤e) (hε : 0≤eps)
    (hYm : Y≤1-d) (hQ : 1-d≤Q) (ha : d+e≤a)
    (hJ : d^2≤Y*(e+eps*Y)) :
    1/(1+a+eps)≤Q := by
  let z := 1-d
  have hz : 0≤z := hY.trans hYm
  have hz1 : z≤1 := by dsimp only [z]; linarith
  have hY1 : Y≤1 := hYm.trans hz1
  have hεY : eps*Y≤eps := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hY1 hε
  have T : d^2≤z*(e+eps) := hJ.trans <| mul_le_mul hYm (add_le_add le_rfl hεY)
    (by positivity) hz
  have E := mul_le_mul_of_nonneg_left ha hz
  have U : 1≤z*(1+a+eps) := by
    dsimp only [z] at *
    nlinarith only [T,E]
  have hpos : 0<1+a+eps := by linarith
  exact (div_le_iff₀ hpos).mpr (U.trans (mul_le_mul_of_nonneg_right hQ hpos.le))

#print axioms support_Q_lower

end HTTrees.ForestAnalytic
