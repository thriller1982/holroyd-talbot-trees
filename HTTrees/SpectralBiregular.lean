module

public import HTTrees.SpectralVariance
public import HTTrees.SpectralHarmonicDecomposition

@[expose] public section

namespace HTTrees

open scoped BigOperators
variable {I J : Type*}

noncomputable def relationAverage (D : Finset I) (R : J→I→Prop) [∀ y x, Decidable (R y x)]
    (f : I→ℝ) (y : J) : ℝ := avgOn (D.filter (R y)) f

theorem relationAverage_mean (D : Finset I) (E : Finset J) (R : J→I→Prop) [∀ y x, Decidable (R y x)]
    (d e : ℕ) (hd : ∀ y∈E, (D.filter (R y)).card=d)
    (he : ∀ x∈D, (E.filter (R · x)).card=e) (he₀ : 0<e) (f : I→ℝ) :
    avgOn E (relationAverage D R f)=avgOn D f := by
  have B (z : I→ℝ) :
      (∑ y∈E, ∑ x∈D.filter (R y), z x)=(e:ℝ)*∑ x∈D,z x := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x h
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,he x h]
  have C : (E.card:ℝ)*(d:ℝ)=(D.card:ℝ)*(e:ℝ) := by
    have H := B (fun _=>1)
    rw [Finset.sum_congr (g:=fun _ => (d:ℝ)) rfl (fun y hy=>by simp [hd y hy])] at H
    simpa [nsmul_eq_mul,mul_comm (e:ℝ)] using H
  unfold relationAverage avgOn
  rw [Finset.sum_congr rfl (fun y hy=>congrArg (fun n : ℕ => (∑ x∈D.filter (R y),f x)/(n:ℝ)) (hd y hy)),
    ←Finset.sum_div,div_div,mul_comm (d:ℝ),C,B,mul_comm (e:ℝ),mul_div_mul_right _ _]
  exact_mod_cast he₀.ne'

theorem avgOn_square_le (D : Finset I) (f : I→ℝ) :
    (avgOn D f)^2≤avgOn D (fun x=>f x^2) := by
  by_cases h : D.card=0
  · simp [avgOn,h]
  · have H := Finset.sum_mul_sq_le_sq_mul_sq D f (fun _=> (1:ℝ))
    simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at H
    have P : (0:ℝ)<D.card := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [avgOn,avgOn,div_pow,div_le_div_iff₀ (by positivity) P]
    nlinarith [mul_le_mul_of_nonneg_right H P.le]

theorem relationAverage_variance (D : Finset I) (E : Finset J) (R : J→I→Prop) [∀ y x, Decidable (R y x)]
    (d e : ℕ) (hd : ∀ y∈E, (D.filter (R y)).card=d)
    (he : ∀ x∈D, (E.filter (R · x)).card=e) (he₀ : 0<e) (f : I→ℝ) :
    varianceOn E (relationAverage D R f)≤varianceOn D f := by
  rw [varianceOn,varianceOn,relationAverage_mean D E R d e hd he he₀ f,sub_le_sub_iff_right]
  rw [← relationAverage_mean D E R d e hd he he₀ (fun x=>f x^2)]
  unfold avgOn
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun y _=>avgOn_square_le (D.filter (R y)) f)

#print axioms relationAverage_variance
end HTTrees
