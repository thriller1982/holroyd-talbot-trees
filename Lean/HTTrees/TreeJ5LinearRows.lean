module

public import HTTrees.Section8BracketBridge

@[expose] public section

namespace HTTrees.Section8

open ForestAnalytic PowerSeries
open scoped Polynomial PowerSeries BigOperators

theorem j5_rowLinear_moment (j : Fin 16) (c : Int) (x : Fin (.j5 : System).nvar → ℚ)
    (L : Fin 16→ℚ) :
    rowLinear .j5 (moment .j5 j.val c) x (fun _ => L) = (c:ℚ)*L j := by
  have E := rowLinear_moment .j5 j c none x (fun _ => L)
  simp only [true_or,ite_true] at E
  change _ = (c:ℚ)*∑ k : Fin 1, (fun _ : Fin 1 => L j) k at E
  simpa only [Fin.sum_univ_one] using E

theorem j5_rowLinear_constant (c : Int) (x : Fin (.j5 : System).nvar → ℚ)
    (L : Fin 16→ℚ) (L0 : L 0=1) :
    rowLinear .j5 (constant6 .j5 c) x (fun _ => L) = (c:ℚ)*30617 := by
  rw [constant6,show (0:ℕ)=(0:Fin 16).val by rfl,j5_rowLinear_moment,L0,mul_one,Int.cast_mul]
  norm_num

theorem j5_rowLinear_first (c : Int) (x : Fin (.j5 : System).nvar → ℚ) (L : Fin 16→ℚ) :
    rowLinear .j5 (first6 .j5 c) x (fun _ => L) = (c:ℚ)*30617*L 1 := by
  rw [first6,show (1:ℕ)=(1:Fin 16).val by rfl,j5_rowLinear_moment,Int.cast_mul]
  norm_num

theorem j5_rowLinear_threshold (x : Fin (.j5 : System).nvar → ℚ) (L : Fin 16→ℚ)
    (L0 : L 0=1) :
    rowLinear .j5 (relaxedThreshold .j5) x (fun _ => L) =
      (scale:ℚ)*(templateQ0 (L 1)+(52/100)*L 15) := by
  simp only [relaxedThreshold,rowLinear_add]
  have E0 := j5_rowLinear_moment 0 (scale - 25000*1000000) x L
  have E1 := j5_rowLinear_moment 1 (50000*1000000) x L
  have E15 := j5_rowLinear_moment 15 (520000*30617) x L
  simp only [Fin.val_zero,Fin.val_one] at E0 E1
  change rowLinear .j5 (moment .j5 15 (520000*30617)) x (fun _ => L) = _ at E15
  rw [E0,E1,E15,L0,mul_one]
  norm_num [scale,templateQ0]
  ring

theorem j5_rowLinear_bracket_forest {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Finset V} {r : ℕ}
    (m : AtomIndex→ℚ) (M : ∀ h : Fin 16, h.val≤14 →
      (∑ a, m a * normalizedEntry a h)=momentL G D r (X*X^h.val) / momentL G D r X)
    (x : Fin (.j5 : System).nvar→ℚ) (f : Weight) (k : ℕ) :
    rowLinear .j5 (bracket .j5 f k) x
      (fun _ h => ∑ a, m a * normalizedEntry a h) =
      (scale:ℚ)*(momentL G D r (X*intPolyToSeries (bracketPoly f 0 k))/momentL G D r X) := by
  rw [rowLinear_bracket]
  apply congrArg ((scale:ℚ)*·)
  change (∑ g : Fin 1, ∑ h : Fin 15,
    ((bracketPoly f (g.val:Int) k).coeff h.val : ℚ) *
      (∑ a, m a * normalizedEntry a h.castSucc)) = _
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero,Nat.cast_zero]
  let P := bracketPoly f 0 k
  calc
    (∑ h : Fin 15, (P.coeff h.val : ℚ)*(∑ a, m a*normalizedEntry a h.castSucc)) =
        ∑ a, m a * ∑ h : Fin 15, (P.coeff h.val : ℚ)*normalizedEntry a (h.castLE (by decide)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro h hh
      change (P.coeff h.val : ℚ)*(m a*normalizedEntry a h.castSucc) =
        m a*((P.coeff h.val : ℚ)*normalizedEntry a h.castSucc)
      ring
    _ = _ := by
      rw [tilted_forest_atom_polynomial m M, ← intPolyToSeries_sum_coeff P
        (bracketPoly_natDegree_le f 0 k)]

theorem j5_wtT (k : ℕ) :
    intPolyToSeries (bracketPoly wtT 0 k) = X*Exterior.initialGridPoly 12 k := by
  simp [bracketPoly,wtT,weight,intPolyToSeries_dyadic]

theorem j5_wtQ (k : ℕ) :
    intPolyToSeries (bracketPoly wtQ 0 k) = (1-X)*Exterior.initialGridPoly 12 k := by
  simp [bracketPoly,wtQ,weight,intPolyToSeries_dyadic]
  ring

theorem j5_wtQ2T_below (k : ℕ) (hk : k<4096) :
    X*intPolyToSeries (bracketPoly wtQ2T 0 k) =
      (1-X)^2*Exterior.initialGridPoly 12 k := by
  have E := congrArg intPolyToSeries (dyadicPrefixPoly_divX_below (d:=12) (k:=k) hk)
  simp only [map_mul,intPolyToSeries_X,intPolyToSeries_dyadic] at E
  simp [bracketPoly,wtQ2T,weight,show k≠4096 by omega,intPolyToSeries_dyadic]
  have I : intPolyToSeries (2:ℤ[X])=2 := map_ofNat _ _
  rw [I]
  linear_combination E

theorem j5_wtQ2T_full :
    X*intPolyToSeries (bracketPoly wtQ2T 0 4096) =
      (1-X)^2*Exterior.initialGridPoly 12 4096 + (5*X-1) := by
  have E : dyadicPrefixPoly 12 4096=1 := dyadicPrefixPoly_full 12
  have Y := congrArg intPolyToSeries E
  simp only [intPolyToSeries_dyadic,map_one] at Y
  have I : intPolyToSeries (2:ℤ[X])=2 := map_ofNat _ _
  have J : intPolyToSeries (5:ℤ[X])=5 := map_ofNat _ _
  simp [bracketPoly,wtQ2T,weight,E,Polynomial.divX_one,Y,I,J]
  ring

#print axioms j5_rowLinear_bracket_forest
#print axioms j5_rowLinear_threshold


theorem j5_wtQ2T_capacity {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {D : Finset V} {r k : ℕ} (hk : k≤4096)
    (hP : 0 < momentL G D r X) (H : momentL G D r 1 ≤ 5*momentL G D r X) :
    momentL G D r ((1-X)^2*Exterior.initialGridPoly 12 k) / momentL G D r X ≤
      momentL G D r (X*intPolyToSeries (bracketPoly wtQ2T 0 k))/momentL G D r X := by
  by_cases E : k=4096
  · subst k
    rw [j5_wtQ2T_full,map_add,map_sub]
    apply div_le_div_of_nonneg_right _ hP.le
    have L : momentL G D r (5*X) = 5*momentL G D r X := by
      have E : (5:ℚ⟦X⟧)*X=(5:ℚ) • X := by
        rw [Algebra.smul_def]
        rfl
      rw [E,map_smul,smul_eq_mul]
    rw [L]
    linarith only [H]
  · rw [j5_wtQ2T_below _ (by omega)]

#print axioms j5_wtQ2T_capacity

end HTTrees.Section8
