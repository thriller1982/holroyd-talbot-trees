module

public import HTTrees.Section8ConvexHull
public import HTTrees.TreeJ8Relaxation
public import HTTrees.MomentBinom

@[expose] public section

namespace HTTrees.ForestAnalytic

open scoped BigOperators

theorem chooseMoment_factorization {n K h : ℕ} (hN : h≤n) :
    chooseMoment n K h =
      chooseMoment n K 0 * ∏ v ∈ Finset.range h, ((K:ℚ)-v)/((n:ℚ)-v) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.prod_range_succ,← mul_assoc,← ih (by omega)]
    have N : (h:ℚ)<n := by exact_mod_cast (show h<n by omega)
    rw [← mul_div_assoc, eq_div_iff (by linarith : (n:ℚ)-h≠0)]
    have H := chooseMoment_succ_mul (n:=n) (K:=K) (j:=h) (by omega)
    rw [Nat.cast_sub (show h≤n by omega)] at H
    by_cases hK : h≤K
    · rwa [Nat.cast_sub hK] at H
    · have h0 : chooseMoment n K h=0 := by simp [chooseMoment,hK]
      rw [h0,zero_mul] at H
      rwa [h0,zero_mul]

end HTTrees.ForestAnalytic

namespace HTTrees.Section8

open ForestAnalytic
open scoped BigOperators

theorem chartMoment_chooseMoment {n K h : ℕ} (hN : 61≤n) (hh : h≤14) (hK : K≤n) :
    chartMoment ((K:ℚ)/n) (1/(n:ℚ)) h = chooseMoment n K h / chooseMoment n K 0 := by
  have n0 : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  rw [chartMoment,ite_eq_right (by omega), chooseMoment_factorization (by omega)]
  have C : chooseMoment n K 0 ≠ 0 := by
    rw [chooseMoment_zero]
    exact_mod_cast (Nat.choose_pos hK).ne'
  rw [mul_comm (a := chooseMoment n K 0),mul_div_cancel_right₀ _ C]
  rw [← Finset.prod_filter]
  have F : (Finset.range 14).filter (fun v => v < h) = Finset.range h := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [F]
  apply Finset.prod_congr rfl
  intro v hv
  have vn : (v:ℚ)<n := by
    apply (Nat.cast_lt (α:=ℚ)).mpr
    have := Finset.mem_range.mp hv
    omega
  field_simp [n0.ne', sub_ne_zero.mpr vn.ne']

/-- Kernel-checked normalized atom masses for the actual binomial components
in Section 8, not merely for formal products in the chart. -/
theorem atom_convex_hull_of_component {K B r : ℕ} (hK : K≤B) (hB : r-1≤B) (hr : 62≤r) :
    let n := K+B
    let d := (1/(n:ℚ))*(1+(K:ℚ)/n)
    ∃ m : AtomIndex → ℚ, (∀ a, 0≤m a) ∧ (∑ a, m a=1) ∧
      (∀ h : Fin 16, h.val≤14 →
        (∑ a, m a * ((atomEntry a h : ℚ)/(atomEntry a 0 : ℚ))) =
          chooseMoment n K h.val / chooseMoment n K 0) ∧
      (∑ a, m a * ((atomEntry a 15 : ℚ)/(atomEntry a 0 : ℚ))) = d ∧
      d≤1/((r:ℚ)-1) := by
  dsimp only
  have ⟨hu₀,hu₁,hw₀,hw₁,hd⟩ := Exterior.j8_component_parameter hK hB hr
  obtain ⟨m,hm,hm1,hM⟩ := atom_convex_hull hu₀ hu₁ hw₀ hw₁
  refine ⟨m,hm,hm1,?_,?_,hd⟩
  · intro h hh
    rw [hM]
    exact chartMoment_chooseMoment (by omega) hh (by omega)
  · rw [hM]
    rfl

#print axioms atom_convex_hull_of_component

end HTTrees.Section8
