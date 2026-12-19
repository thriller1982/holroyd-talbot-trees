module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace HTTrees.ForestAnalytic

theorem smallRank_four_scalar {n P Pa : ℚ} (hn : 16≤n)
    (hP : (n-1)*(n-2)*(n-3)/6-(n-1)*(n-3)+n-2≤P)
    (hPa : Pa=n*(n-1)/2-(n-1)-2*n+3) :
    274*(n-4)/12≤P ∧ 0<P ∧ Pa/P≤76/274 := by
  let d := n-16
  have hd : 0≤d := sub_nonneg.mpr hn
  have d2 : 0≤d^2 := sq_nonneg d
  have d3 : 0≤d^3 := pow_nonneg hd _
  have N : n=16+d := by dsimp [d]; ring
  have A : (n-1)*(n-2)*(n-3)/6-(n-1)*(n-3)+n-2 =
      274+(425/6)*d+6*d^2+d^3/6 := by rw [N]; ring
  have B : Pa=76+(25/2)*d+d^2/2 := by rw [hPa,N]; ring
  rw [A] at hP
  have L : 274*(n-4)/12≤P := by
    rw [N]
    linarith only [hP,hd,d2,d3]
  have Ppos : 0<P := by linarith only [hP,hd,d2,d3]
  refine ⟨L,Ppos,(div_le_iff₀ Ppos).mpr ?_⟩
  rw [B]
  linarith only [hP,hd,d2,d3]

def c1TreeCoefTwoLower (r d : ℚ) : ℚ :=
  (2*r+d)*(2*r+d+1)/2-(4*r+d-1)

def c1TreeCoefThreeLower (r d : ℚ) : ℚ :=
  (2*r+d)*(2*r+d+1)*(2*r+d+2)/6-(2*r+d)*(4*r+d-1)+(4*r+d-2)

theorem tree_coeff23_linear_scale {r d : ℚ} (hr : 4≤r) (hd : 0≤d) :
    c1TreeCoefTwoLower r 0 * (1+d/(4*r-4))≤c1TreeCoefTwoLower r d ∧
    c1TreeCoefThreeLower r 0 * (1+d/(4*r-4))≤c1TreeCoefThreeLower r d := by
  let u := r-4
  have U : 0≤u := sub_nonneg.mpr hr
  have hr' : r=u+4 := by dsimp [u]; ring
  have H : 0<4*r-4 := by linarith
  have L (c : ℚ → ℚ → ℚ) (hc : 0≤(4*r-4)*c r d-(4*r-4+d)*c r 0) :
      c r 0*(1+d/(4*r-4))≤c r d := by
    apply (mul_le_mul_iff_right₀ H).mp
    have E : (4*r-4)*(c r 0*(1+d/(4*r-4)))=(4*r-4+d)*c r 0 := by
      calc
        _ = c r 0*((4*r-4)+(d/(4*r-4))*(4*r-4)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ H.ne']; ring
    rw [E]
    linarith only [hc]
  constructor
  · apply L
    rw [hr']
    have E : (4*(u+4)-4)*c1TreeCoefTwoLower (u+4) d-
        (4*(u+4)-4+d)*c1TreeCoefTwoLower (u+4) 0=d*(u+3)*(2*d+6*u+23) := by
      unfold c1TreeCoefTwoLower; ring
    rw [E]
    positivity
  · apply L
    rw [hr']
    have E : (4*(u+4)-4)*c1TreeCoefThreeLower (u+4) d-
        (4*(u+4)-4+d)*c1TreeCoefThreeLower (u+4) 0=
        2*d*(u+3)*(d^2+6*d*u+21*d+10*u^2+63*u+103)/3 := by
      unfold c1TreeCoefThreeLower; ring
    rw [E]
    positivity

#print axioms tree_coeff23_linear_scale

#print axioms smallRank_four_scalar

end HTTrees.ForestAnalytic
