module

public import HTTrees.TreeJ7GroupMixture
public import HTTrees.Section8J7SoundRows

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 PowerSeries
open scoped PowerSeries BigOperators

variable {V : Type*} [LinearOrder V]

theorem j7Measure_add (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ)
    (R : ℚ⟦X⟧) (j : Fin 2) (f g : ℚ⟦X⟧) :
    j7Measure G D v r R j (f+g)=j7Measure G D v r R j f+j7Measure G D v r R j g := by
  by_cases h : j=0 <;> simp only [j7Measure,h,ite_true,ite_false,j2Measure_add,add_mul,phi_add] <;> ring

theorem j7Measure_sub (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ)
    (R : ℚ⟦X⟧) (j : Fin 2) (f g : ℚ⟦X⟧) :
    j7Measure G D v r R j (f-g)=j7Measure G D v r R j f-j7Measure G D v r R j g := by
  by_cases h : j=0 <;> simp only [j7Measure,h,ite_true,ite_false,j2Measure_sub,sub_mul,phi_sub] <;> ring

theorem j7Measure_C_mul (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ)
    (R : ℚ⟦X⟧) (j : Fin 2) (c : ℚ) (f : ℚ⟦X⟧) :
    j7Measure G D v r R j (C c*f)=c*j7Measure G D v r R j f := by
  by_cases h : j=0 <;> simp only [j7Measure,h,ite_true,ite_false,j2Measure_C_mul,mul_assoc,phi_C_mul] <;> ring

theorem j7Measure_zero_poly (G : SimpleGraph V) (D : Finset V) (v : V) (r : ℕ)
    (R : ℚ⟦X⟧) (j : Fin 2) : j7Measure G D v r R j 0=0 := by
  simp [j7Measure,j2Measure,phi]

noncomputable def j7MomentLinear (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (R : ℚ⟦X⟧) (j : Fin 2) : ℚ⟦X⟧ →ₗ[ℚ] ℚ where
  toFun P := j7Measure G D v r R j P / momentL G D r X
  map_add' P Q := by simp only [j7Measure_add,add_div]
  map_smul' c P := by
    change j7Measure G D v r R j (c • P)/momentL G D r X =
      c • (j7Measure G D v r R j P/momentL G D r X)
    have E : c • P = C c*P := by rw [Algebra.smul_def]; rfl
    rw [E,j7Measure_C_mul,smul_eq_mul,mul_div_assoc]

@[simp] theorem j7MomentLinear_apply (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (R : ℚ⟦X⟧) (j : Fin 2) (f : ℚ⟦X⟧) :
    j7MomentLinear G D v r R j f = j7Measure G D v r R j f/momentL G D r X := rfl

noncomputable def j7BracketMass (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (R : ℚ⟦X⟧) (f : Weight) (k : ℕ) : ℚ :=
  ∑ g : Fin 2, j7MomentLinear G D v r R g (intPolyToSeries (bracketPoly f g.val k))

theorem j7BracketMass_pair (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (R : ℚ⟦X⟧) (f : Weight) (k : ℕ) :
    j7BracketMass G D v r R f k =
      (j7Measure G D v r R 0 (intPolyToSeries (bracketPoly f 0 k)) +
        j7Measure G D v r R 1 (intPolyToSeries (bracketPoly f 1 k))) / momentL G D r X := by
  rw [j7BracketMass,Fin.sum_univ_two]
  simp only [j7MomentLinear_apply,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,add_div]

end HTTrees.Exterior
