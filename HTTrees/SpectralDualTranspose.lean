module

public import HTTrees.SpectralWeightedPositivity

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped BigOperators PowerSeries

theorem weighted_derivative_transpose (r : ℕ) (w : ℕ→ℚ) (H : ℚ⟦X⟧) :
    (∑ j∈Finset.range r,w j*coeff j (derivative H)) =
      ∑ j∈Finset.range (r+1), (j:ℚ)*w (j-1)*coeff j H := by
  rw [Finset.sum_range_succ']
  simp [coeff_forest_derivative, mul_left_comm, mul_comm, mul_assoc]

theorem weighted_X_derivative_transpose (r : ℕ) (w : ℕ→ℚ) (H : ℚ⟦X⟧)
    (hw : w r=0) :
    (∑ j∈Finset.range r,w j*coeff j (X*derivative H)) =
      ∑ j∈Finset.range (r+1), (j:ℚ)*w j*coeff j H := by
  have E (j : ℕ) : coeff j (X*derivative H)=(j:ℚ)*coeff j H := by
    rw [coeff_X_mul_forest_derivative,mul_comm]
  rw [Finset.sum_congr rfl fun j _=>by rw [E],Finset.sum_range_succ,hw,mul_zero,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem weighted_X_sq_derivative_transpose (r : ℕ) (w : ℕ→ℚ) (H : ℚ⟦X⟧)
    (hw : w r=0) (hw' : w (r+1)=0) :
    (∑ j∈Finset.range r,w j*coeff j (X^2*derivative H)) =
      ∑ j∈Finset.range (r+1), (j:ℚ)*w (j+1)*coeff j H := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Finset.sum_range_succ',Finset.sum_range_succ,Finset.sum_range_succ]
    simp only [hw,hw',zero_mul,mul_zero,add_zero]
    have E (j : ℕ) : coeff (j+1) ((X:ℚ⟦X⟧)^2*derivative H)=(j:ℚ)*coeff j H := by
      rw [pow_two,mul_assoc,coeff_succ_X_mul,coeff_X_mul_forest_derivative,mul_comm]
    rw [show coeff 0 ((X:ℚ⟦X⟧)^2*derivative H)=0 by rw [pow_two,mul_assoc,coeff_zero_X_mul],
      mul_zero,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [E]
    ring

theorem weighted_X_transpose (r : ℕ) (w : ℕ→ℚ) (H : ℚ⟦X⟧)
    (hw : w r=0) (hw' : w (r+1)=0) :
    (∑ j∈Finset.range r,w j*coeff j (X*H)) =
      ∑ j∈Finset.range (r+1), w (j+1)*coeff j H := by
  cases r with
  | zero => simp [hw']
  | succ r =>
    rw [Finset.sum_range_succ',Finset.sum_range_succ,Finset.sum_range_succ]
    simp only [Nat.succ_eq_add_one,hw,hw',coeff_succ_X_mul,coeff_zero_X_mul,zero_mul,mul_zero,add_zero]

theorem weighted_E_transpose (r : ℕ) (w : ℕ→ℚ) (H : ℚ⟦X⟧) (c : ℚ)
    (hw : w r=0) (hw' : w (r+1)=0) :
    (∑ j∈Finset.range r,w j*coeff j (differentialE c H)) =
      ∑ j∈Finset.range (r+1), ((j:ℚ)*w (j-1)+(3*(j:ℚ)-c)*w j-
        (j:ℚ)/3*w (j+1))*coeff j H := by
  unfold differentialE differentialPoly
  simp only [sub_mul,add_mul,one_mul,mul_assoc,map_sub,map_add,coeff_C_mul,mul_sub,mul_add,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have E (p : ℚ⟦X⟧) (a : ℚ) :
      ∑ j∈Finset.range r, w j*(a*coeff j p) =
        a*∑ j∈Finset.range r,w j*coeff j p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [E,E,E,weighted_derivative_transpose,weighted_X_derivative_transpose _ _ _ hw,
    weighted_X_sq_derivative_transpose _ _ _ hw hw']
  have F : (∑ j∈Finset.range r,w j*coeff j H) =
      ∑ j∈Finset.range (r+1), w j*coeff j H := by rw [Finset.sum_range_succ,hw,zero_mul,add_zero]
  rw [F]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem weighted_reverse_transpose (r : ℕ) (w : ℕ→ℚ) (H : ℚ⟦X⟧) (c d : ℚ)
    (hw : w r=0) (hw' : w (r+1)=0) :
    (∑ j∈Finset.range r,w j*coeff j ((C c+C d*X)*H-(1-X^2)*derivative H)) =
      ∑ j∈Finset.range (r+1),
        (c*w j-(j:ℚ)*w (j-1)+(d+(j:ℚ))*w (j+1))*coeff j H := by
  simp only [sub_mul,add_mul,one_mul,mul_assoc,map_sub,map_add,coeff_C_mul,mul_sub,mul_add,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have E (p : ℚ⟦X⟧) (a : ℚ) :
      ∑ j∈Finset.range r, w j*(a*coeff j p) =
        a*∑ j∈Finset.range r,w j*coeff j p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [E,E,weighted_derivative_transpose,weighted_X_transpose _ _ _ hw hw',
    weighted_X_sq_derivative_transpose _ _ _ hw hw']
  have F : (∑ j∈Finset.range r,w j*coeff j H) =
      ∑ j∈Finset.range (r+1), w j*coeff j H := by rw [Finset.sum_range_succ,hw,zero_mul,add_zero]
  rw [F]
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

#print axioms weighted_reverse_transpose
#print axioms weighted_E_transpose
end HTTrees.ForestAnalytic
