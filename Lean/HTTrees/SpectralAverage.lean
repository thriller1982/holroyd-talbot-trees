module

public import HTTrees.SpectralVariance
public import HTTrees.WeightedProjection

@[expose] public section

namespace HTTrees

variable {F I : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [LinearOrder I]

open scoped BigOperators

theorem weighted_same_order_sum (D : Finset I) (p w f : I → F)
    (hp : ∀ i ∈ D, 0 ≤ p i) (hw : Monotone w) (hf : Monotone f) :
    (∑ i ∈ D, p i * w i) * (∑ i ∈ D, p i * f i) ≤
      (∑ i ∈ D, p i) * (∑ i ∈ D, p i * w i * f i) := by
  have H := weighted_antitone_sum D p w (fun i => -f i) hp hw
    (fun _ _ hij => neg_le_neg (hf hij))
  simp only [mul_neg,Finset.sum_neg_distrib] at H
  exact le_of_neg_le_neg H

/-- Supporting line inequality for odds, with the nonnegative
remainder written explicitly. -/
theorem odds_supporting_line {x y : F} (hx : x < 1) (hy : y < 1) :
    odds x + (y-x)/(1-x)^2 ≤ odds y := by
  have h : odds y - (odds x + (y-x)/(1-x)^2) =
      (y-x)^2 / ((1-y)*(1-x)^2) := by
    unfold odds
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hy.le) (sq_nonneg _))

/-- Finite weighted Jensen for odds. The average identity is written without
division, allowing weighted coefficients already normalized to one. -/
theorem odds_weighted_jensen (D : Finset I) (p a : I → F) (A : F)
    (hp : ∀ i ∈ D, 0 ≤ p i) (hs : ∑ i ∈ D, p i = 1)
    (ha : ∀ i ∈ D, a i < 1) (hA : A < 1) (havg : ∑ i ∈ D, p i*a i = A) :
    odds A ≤ ∑ i ∈ D, p i*odds (a i) := by
  have H (i : I) (hi : i ∈ D) :
      p i * (odds A+(a i-A)/(1-A)^2) ≤ p i*odds (a i) :=
    mul_le_mul_of_nonneg_left (odds_supporting_line hA (ha i hi)) (hp i hi)
  have he : (∑ i ∈ D, p i * (odds A+(a i-A)/(1-A)^2)) = odds A := by
    simp only [mul_add,div_eq_mul_inv,← mul_assoc,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hs,havg,one_mul,sub_self,zero_mul,add_zero]
  rw [← he]
  exact Finset.sum_le_sum H

theorem odds_mono_below_one {a b : F} (hab : a ≤ b) (hb : b < 1) :
    odds a ≤ odds b := by
  apply (div_le_div_iff₀ (sub_pos.mpr (hab.trans_lt hb)) (sub_pos.mpr hb)).mpr
  linarith

theorem odds_nonnegative {a : F} (h0 : 0 ≤ a) (h1 : a < 1) :
    0 ≤ odds a := div_nonneg h0 (sub_nonneg.mpr h1.le)

/-- Averaging the local spectral bound: Jensen and positive correlation
apply to the three projected densities, with no change of the index law. -/
theorem odds_average_bound (D : Finset I) (p a h j f : I → F) (A H J lam : F)
    (hp : ∀ i ∈ D, 0 ≤ p i) (hs : ∑ i ∈ D, p i = 1)
    (ha0 : Antitone a) (hh0 : Antitone h) (hj0 : Antitone j)
    (ha1 : ∀ i, a i < 1) (hh1 : ∀ i, h i < 1) (hj1 : ∀ i, j i < 1)
    (hAl : 0 ≤ A) (hAu : A < 1) (hHl : 0 ≤ H) (hHu : H < 1)
    (hJl : 0 ≤ J) (hJu : J < 1)
    (haA : ∑ i ∈ D, p i*a i = A) (hhH : ∑ i ∈ D, p i*h i = H)
    (hjJ : ∑ i ∈ D, p i*j i = J) (hl : 0 ≤ lam)
    (hlocal : ∀ i ∈ D, odds (a i)*(odds (h i)+lam*odds (j i)) ≤ f i) :
    odds A*(odds H+lam*odds J) ≤ ∑ i ∈ D, p i*f i := by
  have Hₐ := odds_weighted_jensen D p a A hp hs (fun i _ => ha1 i) hAu haA
  have Hₕ := odds_weighted_jensen D p h H hp hs (fun i _ => hh1 i) hHu hhH
  have Hⱼ := odds_weighted_jensen D p j J hp hs (fun i _ => hj1 i) hJu hjJ
  let g := fun i => odds (h i)+lam*odds (j i)
  have hg (i l : I) (hil : i ≤ l) : g l ≤ g i :=
    add_le_add (odds_mono_below_one (hh0 hil) (hh1 i))
      (mul_le_mul_of_nonneg_left (odds_mono_below_one (hj0 hil) (hj1 i)) hl)
  have hcov := weighted_same_order_sum D p (fun i => -odds (a i)) (fun i => -g i) hp
    (fun i l hil => neg_le_neg (odds_mono_below_one (ha0 hil) (ha1 i)))
    (fun i l hil => neg_le_neg (hg i l hil))
  simp only [mul_neg,neg_mul,neg_neg,Finset.sum_neg_distrib,hs,one_mul] at hcov
  have Hₕⱼ : odds H+lam*odds J ≤ ∑ i ∈ D, p i*g i := by
    have H' := add_le_add Hₕ (mul_le_mul_of_nonneg_left Hⱼ hl)
    simpa [g,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm lam] using H'
  calc
    _ ≤ (∑ i ∈ D, p i*odds (a i))*(∑ i ∈ D, p i*g i) :=
      mul_le_mul Hₐ Hₕⱼ (add_nonneg (odds_nonnegative hHl hHu) (mul_nonneg hl (odds_nonnegative hJl hJu)))
        ((odds_nonnegative hAl hAu).trans Hₐ)
    _ ≤ ∑ i ∈ D, p i * odds (a i) * g i := by exact hcov
    _ ≤ _ := Finset.sum_le_sum (fun i hi => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlocal i hi) (hp i hi))

#print axioms odds_average_bound
#print axioms weighted_same_order_sum
#print axioms odds_weighted_jensen

end HTTrees
