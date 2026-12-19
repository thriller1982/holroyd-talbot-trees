module

public import HTTrees.ExteriorShiftStep
public import HTTrees.ExteriorNaturality

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [LinearOrder V]

noncomputable def vertexShear (c : L) (lo hi : V) : VertexSpace L V →ₗ[L] VertexSpace L V :=
  LinearMap.id +
    c • (evalCovector (fun x => if x = hi then 1 else 0)).smulRight (Finsupp.single lo 1)

theorem vertexShear_map_generator (c : L) (lo hi x : V) :
    ExteriorAlgebra.map (vertexShear c lo hi) (generator L x) =
      if x = hi then generator L x + c • generator L lo else generator L x := by
  by_cases hx : x = hi
  · simp [generator,vertexShear,ExteriorAlgebra.map_apply_ι,hx]
    rw [← Finsupp.smul_single_one, map_smul]
  · simp [generator,vertexShear,ExteriorAlgebra.map_apply_ι,hx]

private theorem coordinate_product_eq_zero_of_notMem (hi : V) (l : List V) (h : hi ∉ l) :
    coordinate L hi (l.map (generator L)).prod = 0 := by
  induction l with
  | nil => simp [coordinate]
  | cons x l ih =>
    have hxl : x ≠ hi := fun e => h (List.mem_cons.mpr (Or.inl e.symm))
    have hl : hi ∉ l := fun e => h (List.mem_cons.mpr (Or.inr e))
    simp only [coordinate,List.map_cons,List.prod_cons,contraction_mul_generator]
    rw [show (contraction (fun z : V => if z = hi then 1 else 0)) (l.map (generator L)).prod = 0 from ih hl]
    simp [hxl]

private theorem vertexShear_map_product (c : L) (lo hi : V) (l : List V) (h : l.Nodup) :
    ExteriorAlgebra.map (vertexShear c lo hi) (l.map (generator L)).prod =
      (l.map (generator L)).prod + c • (generator L lo * coordinate L hi (l.map (generator L)).prod) := by
  induction l with
  | nil => simp [coordinate]
  | cons x l ih =>
    let U := (l.map (generator L)).prod
    have hh := List.nodup_cons.mp h
    simp only [List.map_cons,List.prod_cons,map_mul,vertexShear_map_generator]
    rw [ih hh.2]
    change (if x = hi then generator L x + c • generator L lo else generator L x) *
      (U + c • (generator L lo * coordinate L hi U)) = _
    by_cases hxi : x = hi
    · subst x
      have hz := coordinate_product_eq_zero_of_notMem (L := L) hi l hh.1
      change coordinate L hi U = 0 at hz
      have hc : coordinate L hi (generator L hi * U) = U := by
        change contraction (fun z : V => if z = hi then (1 : L) else 0) (generator L hi * U) = U
        rw [contraction_mul_generator]
        simp [show contraction (fun z : V => if z = hi then (1 : L) else 0) U = 0 from hz]
      change (if hi = hi then generator L hi + c • generator L lo else generator L hi) *
        (U + c • (generator L lo * coordinate L hi U)) =
          generator L hi * U + c • (generator L lo * coordinate L hi (generator L hi * U))
      rw [ite_eq_left rfl,hz,mul_zero,smul_zero,add_zero,hc,add_mul,smul_mul_assoc]
    · have hc : coordinate L hi (generator L x * U) = -(generator L x * coordinate L hi U) := by
        change contraction (fun z : V => if z = hi then (1 : L) else 0) (generator L x * U) = _
        rw [contraction_mul_generator]
        simp [hxi,coordinate]
      rw [ite_eq_right hxi,hc,mul_add,mul_smul_comm]
      rw [← mul_assoc, generator_mul_swap x lo, neg_mul, mul_assoc, mul_neg]

/-- A rank-one shear on the vertex module acts on exterior faces by
one signed replacement; higher terms vanish on squarefree monomials. -/
theorem exterior_map_vertexShear [Fintype V] (c : L) (lo hi : V) (u : E L V) :
    ExteriorAlgebra.map (vertexShear c lo hi) u = shearExterior c lo hi u := by
  have H : (ExteriorAlgebra.map (vertexShear c lo hi)).toLinearMap = shearExterior c lo hi := by
    apply (faceBasis (K := L) (V := V)).ext
    intro s
    simp only [AlgHom.toLinearMap_apply,shearExterior,LinearMap.add_apply,LinearMap.id_apply,
      LinearMap.smul_apply,LinearMap.comp_apply,insertOperator_eq_generator_mul,faceBasis_eq_prod]
    exact vertexShear_map_product c lo hi s.sort (Finset.sort_nodup s (· ≤ ·))
  exact DFunLike.congr_fun H u

#print axioms exterior_map_vertexShear

end HTTrees.Exterior
