module

public import HTTrees.SpectralExpression
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace HTTrees.SpectralCert

open Separation
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def midpoint (B : Box ι) (i : ι) : ℚ := ((B i).1+(B i).2)/2
def radius (B : Box ι) (i : ι) : ℚ := ((B i).2-(B i).1)/2
def mag (a : Ivl) : ℚ := max |a.1| |a.2|

theorem abs_le_mag {a : Ivl} {x : ℚ} (h : In x a) : |x|  ≤  mag a := by
  apply abs_le.mpr
  refine ⟨?_,h.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have H := (neg_abs_le a.1).trans h.1
  exact (neg_le_neg (le_max_left _ _)).trans H

theorem radius_nonnegative {B : Box ι} {x : ι→ℚ} (h : B.Contains x) (i : ι) :
    0  ≤  radius B i := by
  unfold radius
  linarith only [(h i).1,(h i).2]

theorem midpoint_contains {B : Box ι} {x : ι→ℚ} (h : B.Contains x) : B.Contains (midpoint B) := by
  intro i
  unfold midpoint
  constructor <;> linarith only [(h i).1,(h i).2]

theorem abs_sub_midpoint {B : Box ι} {x : ι→ℚ} (h : B.Contains x) (i : ι) :
    |x i-midpoint B i|  ≤  radius B i := by
  apply abs_le.mpr
  unfold midpoint radius
  constructor <;> linarith only [(h i).1,(h i).2]

private theorem abs_sub_triangle (u v w : ℚ) : |u-w| ≤ |u-v|+|v-w| := by
  have E : u-w=(u-v)+(v-w) := by ring
  rw [E]
  exact abs_add_le _ _

private theorem finite_telescoping (f : Finset ι→ℚ) (M : ι→ℚ)
    (step : ∀ i S, i∉S → |f (insert i S)-f S| ≤ M i) (S : Finset ι) :
    |f S-f ∅| ≤ ∑ i∈S,M i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S ih ihE =>
    rw [Finset.sum_insert ih]
    exact (abs_sub_triangle (f (insert i S)) (f S) (f ∅)).trans (add_le_add (step i S ih) ihE)

theorem Expr.centered_error {B : Box ι} {a : Expr ι} {U : Expr.Bound ι}
    (hu : Expr.EnclosureSound B a U) {x : ι→ℚ} (hx : B.Contains x) :
    |a.eval x-a.eval (midpoint B)|  ≤  ∑ i, mag (U.2 i)*radius B i := by
  let y := midpoint B
  have hy : B.Contains y := midpoint_contains hx
  let mix (S : Finset ι) (j : ι) := if j∈S then x j else y j
  have inside (S : Finset ι) : B.Contains (mix S) := by
    intro i
    unfold mix
    split
    · exact hx i
    · exact hy i
  have step (i : ι) (S : Finset ι) (hi : i∉S) :
      |a.eval (mix (insert i S))-a.eval (mix S)| ≤ mag (U.2 i)*radius B i := by
    have eq (j : ι) (hj : j≠i) : mix (insert i S) j=mix S j := by simp [mix,hj]
    obtain ⟨d,hd,J⟩ := hu.2 _ _ (inside _) (inside _) i eq
    rw [J,abs_mul,show mix (insert i S) i=x i by simp [mix],
      show mix S i=y i by simp [mix,hi],mul_comm]
    exact mul_le_mul (abs_le_mag hd) (abs_sub_midpoint hx i) (abs_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
  have E := finite_telescoping (fun S=>a.eval (mix S)) (fun i=>mag (U.2 i)*radius B i) step Finset.univ
  have E1 : mix Finset.univ=x := by funext i; simp [mix]
  have E0 : mix ∅=y := by funext i; simp [mix]
  simpa only [E1,E0] using E

def certifiedPositive (a : Expr ι) (B : Box ι) : Bool :=
  match a.enclosure B with
  | none => false
  | some A => decide (0<A.1.1 ∨ (∑ i,mag (A.2 i)*radius B i)<a.eval (midpoint B))

theorem certifiedPositive_sound {a : Expr ι} {B : Box ι} {x : ι→ℚ}
    (h : certifiedPositive a B=true) (hx : B.Contains x) : 0<a.eval x := by
  unfold certifiedPositive at h
  split at h
  · contradiction
  · rename_i A hA
    have H := Expr.enclosure_sound B a hA
    rcases of_decide_eq_true h with pos|mid
    · exact pos.trans_le (H.1 x hx).1
    · have R := Expr.centered_error H hx
      have E := (abs_le.mp R).1
      linarith only [E,mid]

#print axioms certifiedPositive_sound
end HTTrees.SpectralCert
