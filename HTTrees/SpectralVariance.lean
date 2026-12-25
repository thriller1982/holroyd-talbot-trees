module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace HTTrees

variable {F I : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

open scoped BigOperators

def avgOn (D : Finset I) (f : I → F) : F := (∑ i ∈ D, f i) / (D.card : F)

def varianceOn (D : Finset I) (f : I → F) : F := avgOn D (fun i => (f i)^2) - (avgOn D f)^2

def odds (p : F) : F := p / (1-p)

/-- A zero set of given size forces an explicit lower bound on
variance, using Cauchy--Schwarz only on the remaining terms. -/
theorem variance_lower_of_zero_set [DecidableEq I] {D Z : Finset I} (hZD : Z ⊆ D)
    (hcard : Z.card < D.card) (f : I → F) (hz : ∀ i ∈ Z, f i = 0) :
    (avgOn D f)^2 * odds ((Z.card : F) / (D.card : F)) ≤ varianceOn D f := by
  let T := D \ Z
  let n : F := D.card
  let z : F := Z.card
  let s := ∑ i ∈ D, f i
  let u := ∑ i ∈ D, f i ^ 2
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < D.card by omega)
  have hz' : z < n := by dsimp [z,n]; exact_mod_cast hcard
  have hd : 0 < n-z := sub_pos.mpr hz'
  have hc : ((T.card : ℕ) : F) = n-z := by
    change ((D \ Z).card : F) = _
    rw [Finset.card_sdiff_of_subset hZD,Nat.cast_sub (Finset.card_le_card hZD)]
  have he (g : I → F) (hg : ∀ i ∈ Z, g i = 0) : ∑ i ∈ T, g i = ∑ i ∈ D, g i := by
    have H := Finset.sum_sdiff hZD (f := g)
    rw [Finset.sum_eq_zero (fun i hi => hg i hi),add_zero] at H
    exact H
  have hC := Finset.sum_mul_sq_le_sq_mul_sq T f (fun _ => (1 : F))
  have hC' : s^2 ≤ (n-z)*u := by
    simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hC
    rw [he f hz,he (fun i => f i^2) (fun i hi => by simp [hz i hi]),hc] at hC
    simpa [s,u,mul_comm] using hC
  change (s/n)^2 * (z/n/(1-z/n)) ≤ u/n-(s/n)^2
  have heq : z/n/(1-z/n) = z/(n-z) := by
    rw [show 1-z/n = (n-z)/n by field_simp]
    field_simp
  rw [heq]
  have hmul := (div_le_div_iff_of_pos_right (show 0 < n*(n-z) by positivity)).mpr hC'
  have H : u/n - (s/n)^2 - (s/n)^2*(z/(n-z)) =
      u/n - s^2/(n*(n-z)) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [H]
  apply sub_nonneg.mpr
  simpa only [mul_comm (n-z) u, mul_div_mul_right _ _ hd.ne'] using hmul

/-- Converts the two variance lower bounds and one weighted spectral
upper bound into the odds inequality used for a projection in Section 9. -/
theorem odds_combined_spectral {A H J lam W vH vJ : F}
    (hA : 0 < A) (hA' : A < 1) (hl : 0 ≤ lam)
    (hH : A^2 * odds H ≤ vH) (hJ : A^2 * odds J ≤ vJ)
    (hs : vH + lam*vJ ≤ A * (1-A) * W) :
    odds A * (odds H + lam*odds J) ≤ W := by
  have hq : 0 < 1-A := sub_pos.mpr hA'
  have h := (add_le_add hH (mul_le_mul_of_nonneg_left hJ hl)).trans hs
  have H₁ : A^2 * (odds H+lam*odds J) ≤ A^2 * ((1-A)/A*W) := by
    have hh : A^2 * ((1-A)/A*W) = A*(1-A)*W := by
      field_simp <;> ring
    rw [hh]
    simpa only [mul_add,mul_left_comm lam] using h
  have H₂ := (mul_le_mul_iff_right₀ (sq_pos_of_pos hA)).mp H₁
  have H₃ := mul_le_mul_of_nonneg_left H₂ (div_nonneg hA.le hq.le)
  calc
    _ ≤ (A/(1-A))*((1-A)/A*W) := H₃
    _ = W := by field_simp

#print axioms variance_lower_of_zero_set
#print axioms odds_combined_spectral

end HTTrees
