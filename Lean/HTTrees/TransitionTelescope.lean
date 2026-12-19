module

public import HTTrees.ForestMiddleMomentFinal
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

/-- The two cancellations behind the alternating-prefix increments. -/
theorem transition_t9_series (b : ℚ⟦X⟧) :
    X^2*((1-X)*(1-b))-(1-X)^2*(X*b)=momentX*(X-b) ∧
    X*((1-X)*b)-(1-X)^2*(X*b)=X*momentX*b := by
  rw [momentX]
  constructor <;> ring

private theorem transition_sum_step_series (b : ℚ⟦X⟧) (d : ℕ) :
    ((1-momentX^(d+1))*momentF+momentX^(d+1)*b)-
      ((1-momentX^d)*momentF+momentX^d*b) =
    momentX^d*(momentX*(X-b)+X*(X-b)-((1-X)^2-X^2)*((1-X)*b)) := by
  have E : momentX*(X-b)+X*(X-b)-((1-X)^2-X^2)*((1-X)*b)=
      momentG-(1-momentX)*b := by
    rw [momentG,momentX]
    ring
  rw [E,← momentF_mul_one_sub,pow_succ]
  ring

/-- (T10) follows from the three local increments in (T9), at
every endpoint of the interpolation. -/
theorem transition_t10_of_t9 {k M maxD : ℕ} (S b : ℚ⟦X⟧)
    (U V G : ℕ → ℚ) (h0 : U 0+V 0+G 0=phi k M (b*S))
    (hU : ∀ d<maxD, U (d+1)-U d=phi k M (momentX^d*(momentX*(X-b))*S))
    (hV : ∀ d<maxD, V (d+1)-V d=phi k M (momentX^d*(X*(X-b))*S))
    (hG : ∀ d<maxD, G (d+1)-G d = -phi k M (momentX^d*(((1-X)^2-X^2)*((1-X)*b))*S)) :
    ∀ d≤maxD, U d+V d+G d=phi k M (((1-momentX^d)*momentF+momentX^d*b)*S) := by
  intro d hd
  induction d with
  | zero => simpa only [pow_zero,sub_self,zero_mul,zero_add,one_mul] using h0
  | succ d ih =>
    have H := congrArg (fun E : ℚ⟦X⟧ => phi k M (E*S)) (transition_sum_step_series b d)
    have HR (P Q R : ℚ⟦X⟧) :
        momentX^d*(P+Q-R)*S=momentX^d*P*S+momentX^d*Q*S-momentX^d*R*S := by ring
    rw [HR,sub_mul,phi_sub,phi_sub,phi_add] at H
    linear_combination hU d (by omega)+hV d (by omega)+hG d (by omega)+ih (by omega)-H

#print axioms transition_t9_series
#print axioms transition_t10_of_t9

end HTTrees.ForestAnalytic
