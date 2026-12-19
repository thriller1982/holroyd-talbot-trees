module

public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Ring.Defs

@[expose] public section

namespace HTTrees

/-- Scalar consequences of the three possible balance cuts in the
small-rank near-cross argument. The error quantities may initially be negative. -/
def RefinedNearError (bX bW x y : ℚ) : Prop :=
  max (max 0 x) (max 0 y)≤max bX bW+1 ∧ max 0 x+max 0 y≤bX+bW+2

theorem refinedNearError_equal {bX bW g aX aW zX zW x y : ℚ}
    (bX0 : 0≤bX) (bW0 : 0≤bW)
    (hx : x≤g+zW-aX) (hy : y≤g+zX-aW)
    (hX : g-aX≤bX) (hW : g-aW≤bW) (zX1 : zX≤1) (zW1 : zW≤1) :
    RefinedNearError bX bW x y := by
  have E : max 0 x≤bX+1 := max_le (by linarith) (by linarith only [hx,hX,zW1])
  have F : max 0 y≤bW+1 := max_le (by linarith) (by linarith only [hy,hW,zX1])
  refine ⟨max_le (E.trans (add_le_add_left (le_max_left _ _) _))
    (F.trans (add_le_add_left (le_max_right _ _) _)),by linarith only [E,F]⟩

theorem refinedNearError_left {bX bW aX aW zW x y : ℚ} {gX gW : ℤ}
    (bX0 : 0≤bX) (bW0 : 0≤bW) (hgap : gW<gX)
    (aX0 : 0≤aX) (aW0 : 0≤aW) (zW1 : zW≤1)
    (hx : x≤(gW:ℚ)+zW-aX) (hy : y≤(gX:ℚ)-aW)
    (hX : (gX:ℚ)≤bX+1) (hW : (gW:ℚ)-aW≤bW) :
    RefinedNearError bX bW x y := by
  have gap : (gW : ℚ)+1≤gX := by exact_mod_cast (show gW+1≤gX by omega)
  have E : max 0 x≤bX+1 := max_le (by linarith) (by linarith only [hx,hX,zW1,aX0,gap])
  have F : max 0 y≤bX+1 := max_le (by linarith) (by linarith only [hy,hX,aW0])
  refine ⟨max_le (E.trans (add_le_add_left (le_max_left _ _) _))
    (F.trans (add_le_add_left (le_max_left _ _) _)),?_⟩
  rcases le_total x 0 with h|h
  · rw [max_eq_left h,zero_add]
    linarith only [F,bW0]
  rcases le_total y 0 with y0|y0
  · rw [max_eq_left y0,add_zero]
    linarith only [E,bW0]
  rw [max_eq_right h,max_eq_right y0]
  linarith only [hx,hy,hX,hW,zW1,aX0]

theorem refinedNearError_right {bX bW aX aW zX x y : ℚ} {gX gW : ℤ}
    (bX0 : 0≤bX) (bW0 : 0≤bW) (hgap : gX<gW)
    (aX0 : 0≤aX) (aW0 : 0≤aW) (zX1 : zX≤1)
    (hx : x≤(gW:ℚ)-aX) (hy : y≤(gX:ℚ)+zX-aW)
    (hW : (gW:ℚ)≤bW+1) (hX : (gX:ℚ)-aX≤bX) :
    RefinedNearError bX bW x y := by
  have H := refinedNearError_left bW0 bX0 hgap aW0 aX0 zX1 hy hx hW hX
  unfold RefinedNearError at *
  simpa only [max_comm,add_comm,add_left_comm] using H

/-- On a finite integer interval with single-step increments, an increasing
integer-valued balance either reaches zero, or has one strict sign. -/
theorem discrete_balance_cases (lo hi : ℕ) (h : lo≤hi) (g : ℕ→ℤ)
    (hm : Monotone g) (hs : ∀ t,lo≤t → t<hi → g (t+1)≤g t+1) :
    (∃ t,lo≤t ∧ t≤hi ∧ g t=0) ∨ (0<g lo) ∨ (g hi<0) := by
  by_cases L : 0<g lo
  · exact Or.inr (Or.inl L)
  by_cases R : g hi<0
  · exact Or.inr (Or.inr R)
  have E (t : ℕ) (ht : lo≤t) (ht' : t≤hi) (hneg : 0≤g t) :
      ∃ s,lo≤s ∧ s≤t ∧ g s=0 := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases Z : g t=0
      · exact ⟨t,ht,le_rfl,Z⟩
      have tlo : lo<t := by
        by_contra! tle
        have K := hm tle
        omega
      have prev : t-1<t := by omega
      have S := hs (t-1) (by omega) (by omega)
      rw [show t-1+1=t by omega] at S
      obtain ⟨s,h₁,h₂,h₃⟩ := ih (t-1) prev (by omega) (by omega) (by omega)
      exact ⟨s,h₁,h₂.trans (Nat.sub_le ..),h₃⟩
  exact Or.inl (E hi h le_rfl (by omega))

#print axioms refinedNearError_equal
#print axioms refinedNearError_left
#print axioms discrete_balance_cases

end HTTrees
