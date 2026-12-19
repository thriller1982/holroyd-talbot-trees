module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HTTrees

variable {F I : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [LinearOrder I]

open scoped BigOperators

/-- Oppositely ordered functions have nonpositive weighted covariance.
The base weights are arbitrary nonnegative counts, not uniform. -/
theorem weighted_antitone_sum (D : Finset I) (p w f : I → F)
    (hp : ∀ i ∈ D, 0 ≤ p i) (hw : Monotone w) (hf : Antitone f) :
    (∑ i ∈ D, p i) * (∑ i ∈ D, p i * w i * f i) ≤
      (∑ i ∈ D, p i * w i) * (∑ i ∈ D, p i * f i) := by
  let L : F := (∑ i ∈ D, p i) * (∑ i ∈ D, p i * w i * f i)
  let R : F := (∑ i ∈ D, p i * w i) * (∑ i ∈ D, p i * f i)
  have H (i j : I) (hi : i ∈ D) (hj : j ∈ D) :
      p i * p j * ((w i - w j) * (f i - f j)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp i hi) (hp j hj))
    rcases le_total i j with hij | hji
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw hij)) (sub_nonneg.mpr (hf hij))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hw hji)) (sub_nonpos.mpr (hf hji))
  have HL : (∑ i ∈ D, ∑ j ∈ D, p i * (p j * w j * f j)) = L := by
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    rfl
  have HR : (∑ i ∈ D, ∑ j ∈ D, (p i * w i) * (p j * f j)) = R := by
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    rfl
  have Hsum : (∑ i ∈ D, ∑ j ∈ D, p i * p j * ((w i-w j)*(f i-f j))) = 2*(L-R) := by
    calc
      _ = ∑ i ∈ D, ∑ j ∈ D, ((p i * (p j*w j*f j) + p j * (p i*w i*f i)) -
          ((p i*w i)*(p j*f j) + (p j*w j)*(p i*f i))) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = 2*(L-R) := by
        simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,HL,HR]
        rw [Finset.sum_comm (f := fun i j => p j * (p i*w i*f i)),HL]
        rw [Finset.sum_comm (f := fun i j => (p j*w j)*(p i*f i)),HR]
        ring
  have Hle : 0 ≥ ∑ i ∈ D, ∑ j ∈ D, p i * p j * ((w i-w j)*(f i-f j)) :=
    Finset.sum_nonpos (fun i hi => Finset.sum_nonpos (fun j hj => H i j hi hj))
  rw [Hsum] at Hle
  change L ≤ R
  linarith

/-- Reweighting a decreasing density by increasing weights can only
decrease its mean. -/
theorem weighted_antitone_mean (D : Finset I) (p w f : I → F)
    (hp : ∀ i ∈ D, 0 ≤ p i) (hw : Monotone w) (hf : Antitone f)
    (h₁ : 0 < ∑ i ∈ D, p i) (h₂ : 0 < ∑ i ∈ D, p i * w i) :
    (∑ i ∈ D, p i * w i * f i) / (∑ i ∈ D, p i * w i) ≤
      (∑ i ∈ D, p i * f i) / (∑ i ∈ D, p i) := by
  apply (div_le_div_iff₀ h₂ h₁).mpr
  simpa only [mul_comm] using weighted_antitone_sum D p w f hp hw hf

#print axioms weighted_antitone_mean

end HTTrees
