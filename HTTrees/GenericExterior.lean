module

public import HTTrees.GenericShear
public import HTTrees.ExteriorConjugacyRing
public import HTTrees.ExteriorShiftedCriterion

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K V : Type*} [Field K] [LinearOrder V] [Fintype V]

local notation "Q" => MatrixFunction K V

noncomputable def genericVertex : VertexSpace Q V →ₗ[Q] VertexSpace Q V :=
  (Finsupp.basisSingleOne : Module.Basis V Q (VertexSpace Q V)).constr Q
    (fun j => ∑ i : V, matrixEntry K i j • Finsupp.single i 1)

@[simp] theorem genericVertex_single_one (j : V) :
    genericVertex (K := K) (Finsupp.single j 1) =
      ∑ i : V, matrixEntry K i j • Finsupp.single i 1 := by
  unfold genericVertex
  exact Module.Basis.constr_basis _ _ _ _

noncomputable def genericExterior : E Q V →ₐ[Q] E Q V :=
  ExteriorAlgebra.map (genericVertex (K := K) (V := V))

theorem genericExterior_generator (j : V) :
    genericExterior (K := K) (generator Q j) = ∑ i : V, matrixEntry K i j • generator Q i := by
  rw [genericExterior,generator,ExteriorAlgebra.map_apply_ι,genericVertex_single_one,map_sum]
  simp only [map_smul,generator]

private theorem conjugate_generic_generator (c : K) {lo hi : V} (hne : hi ≠ lo) (j : V) :
    coefficientConj (rationalShearEquiv c lo hi hne)
      (genericExterior (K := K) (generator Q j)) =
    ExteriorAlgebra.map (vertexShear (algebraMap K Q c) lo hi)
      (genericExterior (K := K) (generator Q j)) := by
  classical
  rw [genericExterior_generator]
  let d : Q := algebraMap K Q c
  have hLeft : coefficientConj (rationalShearEquiv c lo hi hne)
      (∑ i : V, matrixEntry K i j • generator Q i) =
      ∑ i : V, (if i = lo then matrixEntry K i j + d * matrixEntry K hi j
              else matrixEntry K i j) • generator Q i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smulₛₗ,coefficientConj_generator]
    change rationalShearEquiv c lo hi hne (matrixEntry K i j) • generator Q i = _
    rw [rationalShear_matrixEntry]
  have hRight : ExteriorAlgebra.map (vertexShear d lo hi)
      (∑ i : V, matrixEntry K i j • generator Q i) =
      ∑ i : V, matrixEntry K i j •
        (if i = hi then generator Q i + d • generator Q lo else generator Q i) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (ExteriorAlgebra.map (vertexShear d lo hi)).toLinearMap (matrixEntry K i j • generator Q i) = _
    rw [map_smul,AlgHom.toLinearMap_apply,vertexShear_map_generator]
  rw [hLeft,hRight]
  have hL : ∀ i : V, ((if i = lo then matrixEntry K i j + d * matrixEntry K hi j
              else matrixEntry K i j) : Q) • generator Q i =
       matrixEntry K i j • generator Q i +
         if i = lo then (d * matrixEntry K hi j) • generator Q lo else 0 := by
    intro i
    by_cases h : i = lo
    · subst i
      simp [add_smul]
    · simp [h]
  have hR : ∀ i : V, matrixEntry K i j •
       (if i = hi then generator Q i + d • generator Q lo else generator Q i) =
       matrixEntry K i j • generator Q i +
         if i = hi then (d * matrixEntry K hi j) • generator Q lo else 0 := by
    intro i
    by_cases h : i = hi
    · subst i
      simp [smul_add,smul_smul,mul_comm]
    · simp [h]
  simp_rw [hL,hR,Finset.sum_add_distrib]
  simp

/-- Scalar conjugacy intertwines the generic exterior map with the
corresponding row shear. -/
theorem conjugate_genericExterior (c : K) {lo hi : V} (hne : hi ≠ lo) (u : E Q V) :
    coefficientConj (rationalShearEquiv c lo hi hne) (genericExterior (K := K) u) =
      ExteriorAlgebra.map (vertexShear (algebraMap K Q c) lo hi)
        (genericExterior (K := K) (coefficientConj (rationalShearEquiv c lo hi hne) u)) := by
  let σ := rationalShearEquiv c lo hi hne
  let f := genericExterior (K := K) (V := V)
  let g := ExteriorAlgebra.map (vertexShear (algebraMap K Q c) lo hi)
  have he (s : Finset V) : coefficientConj σ (f (faceBasis s)) = g (f (faceBasis s)) := by
    rw [faceBasis_eq_prod]
    have hList (l : List V) :
        coefficientConj σ (f (l.map (generator Q)).prod) =
          g (f (l.map (generator Q)).prod) := by
      induction l with
      | nil =>
        change coefficientConjRing σ (f 1) = g (f 1)
        simp only [map_one]
      | cons x l ih =>
        rw [List.map_cons,List.prod_cons,map_mul,coefficientConj_mul,map_mul,ih]
        rw [conjugate_generic_generator c hne x]
    exact hList _
  change coefficientConj σ (f u) = g (f (coefficientConj σ u))
  conv_lhs => rw [← (faceBasis (K := Q)).sum_repr u]
  conv_rhs => rw [← (faceBasis (K := Q)).sum_repr u]
  simp only [map_sum,map_smul,map_smulₛₗ,coefficientConj_basis,he]

/-- Passing all vectors of a field-invariant subspace through the generic
basis change realizes every unit shear by scalar conjugation. -/
theorem generic_shear_eq_conjugate {U : Submodule Q (E Q V)}
    (c : K) {lo hi : V} (hne : hi ≠ lo)
    (hU : conjugateSpace (rationalShearEquiv c lo hi hne) U = U) :
    let S := U.map (genericExterior (K := K)).toLinearMap
    S.map (ExteriorAlgebra.map (vertexShear (algebraMap K Q c) lo hi)).toLinearMap =
      conjugateSpace (rationalShearEquiv c lo hi hne) S := by
  dsimp only
  apply le_antisymm
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hw
    have hu' : u ∈ conjugateSpace (rationalShearEquiv c lo hi hne) U := by rwa [hU]
    obtain ⟨z,hz,hzu⟩ := mem_conjugateSpace.mp hu'
    refine mem_conjugateSpace.mpr ⟨genericExterior (K := K) z, Submodule.mem_map.mpr ⟨z,hz,rfl⟩,?_⟩
    rw [conjugate_genericExterior c hne z,hzu]
    rfl
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_conjugateSpace.mp hv
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hw
    have hu' : coefficientConj (rationalShearEquiv c lo hi hne) u ∈ U := by
      rw [← hU]
      exact mem_conjugateSpace.mpr ⟨u,hu,rfl⟩
    refine Submodule.mem_map.mpr ⟨genericExterior (K := K) (coefficientConj _ u),
      Submodule.mem_map.mpr ⟨_,hu',rfl⟩,?_⟩
    exact (conjugate_genericExterior c hne u).symm

#print axioms generic_shear_eq_conjugate

end HTTrees.Exterior
