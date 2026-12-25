module

public import HTTrees.Section8BracketBridge
public import HTTrees.TreeJ8LaurentBound

@[expose] public section

namespace HTTrees.Section8

open PowerSeries ForestAnalytic
open scoped Polynomial PowerSeries

/-- Multiply the Laurent weight by one success. The below-full cut
then has no negative exponent, since the prefix is divisible by X. -/
noncomputable def successWeight (f : Weight) (g : Int) : ℚ⟦X⟧ :=
  C (f g (-1) : ℚ) + C (f g 0 : ℚ)*X + C (f g 1 : ℚ)*X^2 + C (f g 2 : ℚ)*X^3

theorem bracketSeries_below (f : Weight) (g : Int) {k : ℕ} (hk : k<4096) :
    X*intPolyToSeries (bracketPoly f g k) =
      successWeight f g * Exterior.initialGridPoly 12 k := by
  have E := congrArg intPolyToSeries (dyadicPrefixPoly_divX_below (d:=12) (k:=k) hk)
  simp only [map_mul,intPolyToSeries_X,intPolyToSeries_dyadic] at E
  simp only [bracketPoly,show k≠4096 by omega,ite_false,map_add,map_mul,intPolyToSeries_C,
    intPolyToSeries_X,intPolyToSeries_dyadic,map_zero,add_zero,successWeight]
  linear_combination C (f g (-1) : ℚ) * E

theorem bracketSeries_full (f : Weight) (g : Int) :
    X*intPolyToSeries (bracketPoly f g 4096) =
      successWeight f g * Exterior.initialGridPoly 12 4096 +
        C (f g (-1) : ℚ)*(5*X-1) := by
  have E : dyadicPrefixPoly 12 4096=1 := dyadicPrefixPoly_full 12
  have Y := congrArg intPolyToSeries E
  simp only [intPolyToSeries_dyadic,map_one] at Y
  simp only [bracketPoly,E,Polynomial.divX_one,mul_zero,mul_one,zero_add,ite_true,map_add,
    map_mul,intPolyToSeries_C,intPolyToSeries_X,Y,successWeight,Int.cast_ofNat,map_mul]
  have F : (C (5:ℚ) : ℚ⟦X⟧)=5 := by
    exact map_ofNat _ _
  rw [F]
  ring

/-- The arithmetic replacement at the full cut is valid in a group
with bounded zero-success mass when its inverse-power coefficient is nonnegative. -/
theorem bracketSeries_upper {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Finset V} {r : ℕ}
    (f : Weight) (g : Int) {k : ℕ} (hk : k≤4096)
    (hLaurent : 0≤f g (-1)) (hMass : momentL G D r 1≤5*momentL G D r X) :
    momentL G D r (successWeight f g * Exterior.initialGridPoly 12 k) ≤
      momentL G D r (X*intPolyToSeries (bracketPoly f g k)) := by
  by_cases H : k=4096
  · subst k
    rw [bracketSeries_full,map_add]
    have F (a : ℚ) (P : ℚ⟦X⟧) : C a * P = a • P := by rw [Algebra.smul_def]; rfl
    have Q : 0≤momentL G D r (5*X-1) := by
      have E : (5:ℚ⟦X⟧)*X=(5:ℚ) • X := by rw [Algebra.smul_def]; rfl
      rw [map_sub,E,map_smul,smul_eq_mul]
      linarith only [hMass]
    rw [F,map_smul,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hLaurent) Q)
  · rw [bracketSeries_below f g (by omega)]

#print axioms bracketSeries_upper


open scoped BigOperators

/-- All bracket rows can be transported through any group moment
functionals agreeing on the monomials through degree fourteen. -/
theorem rowLinear_bracket_functionals (s : System) (f : Weight) (k : ℕ)
    (x : Fin s.nvar→ℚ) (L : Fin s.groups→Fin 16→ℚ)
    (F : Fin s.groups→(ℚ⟦X⟧ →ₗ[ℚ] ℚ))
    (hf : ∀ (g : Fin s.groups) (h : Fin 15), L g h.castSucc=F g (X^h.val)) :
    rowLinear s (bracket s f k) x L =
      (scale:ℚ)*∑ g : Fin s.groups, F g (intPolyToSeries (bracketPoly f g.val k)) := by
  rw [rowLinear_bracket]
  congr 1
  apply Finset.sum_congr rfl
  intro g hg
  rw [intPolyToSeries_sum_coeff _ (bracketPoly_natDegree_le f g.val k),map_sum]
  apply Finset.sum_congr rfl
  intro h hh
  rw [hf]
  have E : C ((bracketPoly f (g.val:Int) k).coeff h.val : ℚ)*X^h.val =
      ((bracketPoly f (g.val:Int) k).coeff h.val : ℚ) • X^h.val := by rw [Algebra.smul_def]; rfl
  rw [E,map_smul,smul_eq_mul]

#print axioms rowLinear_bracket_functionals

end HTTrees.Section8
