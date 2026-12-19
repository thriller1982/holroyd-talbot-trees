module

public import HTTrees.TreeJ7BracketFunctional
public import HTTrees.TreeJ7FullDeletion
public import HTTrees.Section8LaurentBridge

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 PowerSeries
open scoped PowerSeries BigOperators

variable {V : Type*} [LinearOrder V]

theorem j7_regular_bracket_poly (f : Weight) (g : Int) {i : ℕ} (hi : i≤4096)
    (h0 : f g (-1)=0) (A : ℚ⟦X⟧) (hA : successWeight f g=X*A) :
    intPolyToSeries (bracketPoly f g i)=A*initialGridPoly 12 i := by
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R:=ℚ))
  by_cases h : i=4096
  · subst i
    rw [bracketSeries_full,hA,h0,Int.cast_zero,map_zero,zero_mul,add_zero,mul_assoc]
  · rw [bracketSeries_below f g (by omega),hA,mul_assoc]

theorem j7_regular_bracket_mass (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (R : ℚ⟦X⟧) (f : Weight) {i : ℕ} (hi : i≤4096)
    (h0 : f 0 (-1)=0) (h1 : f 1 (-1)=0)
    (A B : ℚ⟦X⟧) (hA : successWeight f 0=X*A) (hB : successWeight f 1=X*B) :
    j7BracketMass G D v r R f i =
      (j7Measure G D v r R 0 (A*initialGridPoly 12 i)+j7Measure G D v r R 1 (B*initialGridPoly 12 i)) /
        momentL G D r X := by
  rw [j7BracketMass_pair,j7_regular_bracket_poly f 0 hi h0 A hA,j7_regular_bracket_poly f 1 hi h1 B hB]

private theorem C2 : (C (2:ℚ):ℚ⟦X⟧)=2 := map_ofNat _ _
private theorem C3 : (C (3:ℚ):ℚ⟦X⟧)=3 := map_ofNat _ _

theorem j7_success_weights :
    successWeight j7f₀ 0=X*0 ∧ successWeight j7f₀ 1=X*X^2 ∧
    successWeight j7f₁ 0=X*0 ∧ successWeight j7f₁ 1=X*(X*(1-X)) ∧
    successWeight j7f₂ 0=X*X ∧ successWeight j7f₂ 1=X*(X*(1-X)) ∧
    successWeight j7f₃ 0=X*(1-X) ∧ successWeight j7f₃ 1=X*(1-X)^2 ∧
    successWeight (crossWeight j7f₀) 0=X*0 ∧ successWeight (crossWeight j7f₀) 1=X*(X*(1-X)) ∧
    successWeight (crossWeight j7f₁) 0=X*0 ∧ successWeight (crossWeight j7f₁) 1=X*(1-X)^2 ∧
    successWeight (crossWeight j7f₂) 0=X*(1-X) ∧ successWeight (crossWeight j7f₂) 1=X*(1-X)^2 ∧
    successWeight (crossWeight j7f₃) 0=(1-X)^2 ∧ successWeight (crossWeight j7f₃) 1=(1-X)^3 ∧
    successWeight wtT 0=X*X ∧ successWeight wtT 1=X*X := by
  repeat' constructor
  all_goals norm_num [successWeight,j7f₀,j7f₁,j7f₂,j7f₃,crossWeight,wtT,Section8.weight,C2,C3] <;> ring

theorem j7_regular_bracket_clamp (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (R : ℚ⟦X⟧) (f : Weight) (i : ℕ)
    (h0 : f 0 (-1)=0) (h1 : f 1 (-1)=0) :
    j7BracketMass G D v r R f (min i 4096)=j7BracketMass G D v r R f i := by
  have P : dyadicPrefixPoly 12 (min i 4096)=dyadicPrefixPoly 12 i := by
    by_cases h : i≤4096
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega),dyadicPrefixPoly_saturates (d:=12) (k:=i) (by omega)]
      exact dyadicPrefixPoly_full 12
  have poly (g : Int) (h : f g (-1)=0) :
      bracketPoly f g (min i 4096)=bracketPoly f g i := by
    simp [bracketPoly,P,h]
  rw [j7BracketMass_pair,j7BracketMass_pair,poly 0 h0,poly 1 h1]

theorem j7_regular_masses (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (R : ℚ⟦X⟧) {i : ℕ} (hi : i≤4096) :
    let L := initialGridPoly 12 i
    let q := (1-X : ℚ⟦X⟧)
    let P := momentL G D r X
    let m := j7Measure G D v r R
    let b := j7BracketMass G D v r R
    b j7f₀ i = m 1 (X^2*L)/P ∧
    b j7f₁ i = m 1 (X*q*L)/P ∧
    b j7f₂ i = (m 0 (X*L)+m 1 (X*q*L))/P ∧
    b j7f₃ i = (m 0 (q*L)+m 1 (q^2*L))/P ∧
    b (crossWeight j7f₀) i = m 1 (X*q*L)/P ∧
    b (crossWeight j7f₁) i = m 1 (q^2*L)/P ∧
    b (crossWeight j7f₂) i = (m 0 (q*L)+m 1 (q^2*L))/P ∧
    b wtT i = (m 0 (X*L)+m 1 (X*L))/P := by
  rcases j7_success_weights with ⟨A0,A1,B0,B1,C0,C1,D0,D1,E0,E1,F0,F1,G0,G1,_,_,U0,U1⟩
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [zero_mul,j7Measure_zero_poly,zero_add] using
      j7_regular_bracket_mass G D v r R j7f₀ hi (by decide) (by decide) _ _ A0 A1
  · simpa only [zero_mul,j7Measure_zero_poly,zero_add] using
      j7_regular_bracket_mass G D v r R j7f₁ hi (by decide) (by decide) _ _ B0 B1
  · simpa only [zero_mul,j7Measure_zero_poly,zero_add] using
      j7_regular_bracket_mass G D v r R j7f₂ hi (by decide) (by decide) _ _ C0 C1
  · simpa only [zero_mul,j7Measure_zero_poly,zero_add] using
      j7_regular_bracket_mass G D v r R j7f₃ hi (by decide) (by decide) _ _ D0 D1
  · simpa only [zero_mul,j7Measure_zero_poly,zero_add] using
      j7_regular_bracket_mass G D v r R (crossWeight j7f₀) hi (by decide) (by decide) _ _ E0 E1
  · simpa only [zero_mul,j7Measure_zero_poly,zero_add] using
      j7_regular_bracket_mass G D v r R (crossWeight j7f₁) hi (by decide) (by decide) _ _ F0 F1
  · simpa only [zero_mul,j7Measure_zero_poly,zero_add] using
      j7_regular_bracket_mass G D v r R (crossWeight j7f₂) hi (by decide) (by decide) _ _ G0 G1
  · simpa only [zero_mul,j7Measure_zero_poly,zero_add] using
      j7_regular_bracket_mass G D v r R wtT hi (by decide) (by decide) _ _ U0 U1

#print axioms j7_success_weights

end HTTrees.Exterior
