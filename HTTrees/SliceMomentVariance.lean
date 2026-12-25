module

public import HTTrees.TemplateFirstRow
public import HTTrees.ForestMomentSubstitution

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

private theorem chooseMoment_eq_phi {k M : ℕ} (h : k≤M) (q : ℕ) : chooseMoment M k q=phi k M (X^q) := by
  rw [phi_monomial h,chooseMoment]

/-- Two-moment binomial-slice lower bound, without dividing by the total mass. -/
theorem phi_slice_two_moment {H : ℚ⟦X⟧} (hH : CoeffNN H) {k B : ℕ} (hB : 2≤B) :
    (phi k (k+B) (X*H))^2 ≤
      phi k (k+B) H*(phi k (k+B) (X^2*H) + (4/27)/((B : ℚ)-1)*phi k (k+B) H) := by
  let R := Finset.range (k+1)
  let w (i : ℕ) := coeff i H * chooseMoment ((k-i)+B) (k-i) 0
  let p (i : ℕ) : ℚ := ((k-i : ℕ) : ℚ)/((k-i : ℕ)+B : ℕ)
  let c : ℚ := (4/27)/((B : ℚ)-1)
  let A := phi k (k+B) H
  let D := phi k (k+B) (X*H)
  have w0 (i : ℕ) (hi : i∈R) : 0≤w i := by
    dsimp [w]; rw [chooseMoment_zero]
    exact mul_nonneg (hH i) (by positivity)
  have W : ∑ i ∈ R,w i = A := by
    change ∑ i ∈ R,w i=∑ i ∈ R,coeff i H*((k+B-i).choose (k-i) : ℚ)
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp only [w]
    rw [chooseMoment_zero,show k+B-i=k-i+B by omega]
  have Dp : ∑ i ∈ R,w i*p i = D := by
    dsimp only [D]
    rw [mul_comm X H,phi_mixture (by omega : k≤k+B)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show k+B-i=k-i+B by omega,← pow_one X,← chooseMoment_eq_phi (by omega : k-i≤k-i+B)]
    have E := (chooseMoments_two_normalized (K:=k-i) (B:=B) hB).1
    change _ = coeff i H*chooseMoment (k-i+B) (k-i) 1
    rw [E]
    dsimp only [w,p]
    ring
  have Bnd : ∑ i ∈ R,w i*p i^2 ≤ phi k (k+B) (X^2*H)+c*A := by
    rw [mul_comm (X^2) H,phi_mixture (by omega : k≤k+B),← W,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [show k+B-i=k-i+B by omega,← chooseMoment_eq_phi (by omega : k-i≤k-i+B)]
    have E := (chooseMoments_two_normalized (K:=k-i) (B:=B) hB).2
    have V := templateMoment_two_deficit (K:=k-i) (B:=B) hB
    change p i^2 - _ ≤ c at V
    have G := mul_le_mul_of_nonneg_left V (w0 i hi)
    rw [E]
    dsimp only [w] at G ⊢
    linarith only [G]
  have hA : 0≤A := phi_nonneg k (k+B) hH
  have E := Finset.sum_nonneg (s:=R) (f:=fun i => w i*(p i*A-D)^2) (fun i hi =>
    mul_nonneg (w0 i hi) (sq_nonneg _))
  have Q : ∑ i ∈ R,w i*(p i*A-D)^2 = A^2*(∑ i ∈ R,w i*p i^2)-A*D^2 := by
    calc
      _ = ∑ i ∈ R,(A^2*(w i*p i^2)-2*A*D*(w i*p i)+D^2*w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
          ← Finset.mul_sum,Dp,W]
        ring
  let B0 := phi k (k+B) (X^2*H)+c*A
  change D^2≤A*B0
  by_cases h : A=0
  · have F := mul_le_mul_of_nonneg_left Bnd hA
    have C : D=0 := by
      have W0 (i : ℕ) (hi : i∈R) : w i=0 := by
        have L := Finset.single_le_sum (f:=w) (fun j hj => w0 j hj) hi
        rw [W,h] at L
        exact le_antisymm L (w0 i hi)
      rw [← Dp]
      exact Finset.sum_eq_zero (fun i hi => by rw [W0 i hi,zero_mul])
    rw [h,C,zero_mul]
    norm_num
  · have hpos : 0<A := lt_of_le_of_ne hA (Ne.symm h)
    rw [Q] at E
    apply (mul_le_mul_iff_right₀ hpos).mp
    have M := mul_le_mul_of_nonneg_left Bnd (sq_nonneg A)
    change A*D^2 ≤ A*(A*B0)
    have E₁ : A*D^2≤A^2*(∑ i ∈ R,w i*p i^2) := by
      exact sub_nonneg.mp E
    have E₂ : A^2*(∑ i ∈ R,w i*p i^2) ≤ A^2*B0 := M
    exact (E₁.trans E₂).trans_eq (by ring)

#print axioms phi_slice_two_moment

end HTTrees.ForestAnalytic
