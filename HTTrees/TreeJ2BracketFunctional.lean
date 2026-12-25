module

public import HTTrees.Section8J2SoundRows

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 PowerSeries
open scoped PowerSeries BigOperators

variable {V : Type*} [LinearOrder V]

noncomputable def j2MomentLinear (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (j : Fin 2) : ℚ⟦X⟧ →ₗ[ℚ] ℚ where
  toFun P := j2Measure G D v r j P / momentL G D r X
  map_add' P Q := by simp only [j2Measure_add,add_div]
  map_smul' c P := by
    change j2Measure G D v r j (c • P)/momentL G D r X =
      c • (j2Measure G D v r j P/momentL G D r X)
    have E : c • P = C c*P := by rw [Algebra.smul_def]; rfl
    rw [E,j2Measure_C_mul,smul_eq_mul,mul_div_assoc]

@[simp] theorem j2MomentLinear_apply (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (j : Fin 2) (f : ℚ⟦X⟧) :
    j2MomentLinear G D v r j f = j2Measure G D v r j f/momentL G D r X := rfl

noncomputable def j2BracketMass (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (f : Weight) (k : ℕ) : ℚ :=
  ∑ g : Fin 2, j2MomentLinear G D v r g (intPolyToSeries (bracketPoly f g.val k))

theorem j2BracketMass_pair (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (f : Weight) (k : ℕ) :
    j2BracketMass G D v r f k =
      (j2Measure G D v r 0 (intPolyToSeries (bracketPoly f 0 k)) +
        j2Measure G D v r 1 (intPolyToSeries (bracketPoly f 1 k))) / momentL G D r X := by
  rw [j2BracketMass,Fin.sum_univ_two]
  simp only [j2MomentLinear_apply,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,add_div]

theorem j2BracketMass_f₀ (G : SimpleGraph V) (D : Finset V) (v : V) (r k : ℕ) :
    j2BracketMass G D v r j2f₀ k =
      j2Measure G D v r 1 (X*initialGridPoly 12 k)/momentL G D r X := by
  have E0 : bracketPoly j2f₀ 0 k=0 := by simp [bracketPoly,j2f₀,Section8.weight]
  have E1 : bracketPoly j2f₀ 1 k=Polynomial.X*dyadicPrefixPoly 12 k := by
    simp [bracketPoly,j2f₀,Section8.weight]
  rw [j2BracketMass_pair,E0,E1,map_zero,map_mul,intPolyToSeries_X,intPolyToSeries_dyadic]
  simp [j2Measure,phi]

theorem j2BracketMass_f₁ (G : SimpleGraph V) (D : Finset V) (v : V) (r k : ℕ) :
    j2BracketMass G D v r j2f₁ k =
      j2Measure G D v r 1 ((1-X)*initialGridPoly 12 k)/momentL G D r X := by
  have E0 : bracketPoly j2f₁ 0 k=0 := by simp [bracketPoly,j2f₁,Section8.weight]
  have E1 : bracketPoly j2f₁ 1 k=(1-Polynomial.X)*dyadicPrefixPoly 12 k := by
    simp [bracketPoly,j2f₁,Section8.weight]; ring
  rw [j2BracketMass_pair,E0,E1,map_zero,map_mul,map_sub,map_one,intPolyToSeries_X,intPolyToSeries_dyadic]
  simp [j2Measure,phi]

theorem j2BracketMass_f₂ (G : SimpleGraph V) (D : Finset V) (v : V) (r k : ℕ) :
    j2BracketMass G D v r j2f₂ k =
      j2Measure G D v r 0 (initialGridPoly 12 k)/momentL G D r X := by
  have E0 : bracketPoly j2f₂ 0 k=dyadicPrefixPoly 12 k := by simp [bracketPoly,j2f₂,Section8.weight]
  have E1 : bracketPoly j2f₂ 1 k=0 := by simp [bracketPoly,j2f₂,Section8.weight]
  rw [j2BracketMass_pair,E0,E1,map_zero,intPolyToSeries_dyadic]
  simp [j2Measure,phi]

theorem j2BracketMass_f₃ {G : SimpleGraph V} {D : Finset V} {v : V} (hv : v∈D)
    {r k : ℕ} (hr : 62≤r) (hk : k≤4096)
    (hP : 0≤momentL G D r X) (H : momentL G D r 1≤5*momentL G D r X) :
    atomicQuotaMass (forestH G (D.erase v) (2*r-1:ℤ)) r (r-2) ((k:ℚ)/4096) /
      momentL G D r X ≤ j2BracketMass G D v r j2f₃ k := by
  rw [j2BracketMass_pair]
  exact div_le_div_of_nonneg_right (j2_delete_bracket_upper hv hr hk H) hP

#print axioms j2BracketMass_f₀
#print axioms j2BracketMass_f₁
#print axioms j2BracketMass_f₂
#print axioms j2BracketMass_f₃

end HTTrees.Exterior
