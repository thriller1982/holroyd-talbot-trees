module

public import HTTrees.MatrixContractionTransport
public import HTTrees.ExteriorScalarExact
public import HTTrees.GenericCovectorTower

@[expose] public section

namespace HTTrees.Exterior

open ExactCover
open scoped BigOperators

variable {n : ℕ}

local notation "VN" => Fin n
local notation "MQ" => MatrixFunction ℚ VN
local notation "CL" => CovectorField VN

noncomputable def covectorMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (CovectorField (Fin n)) :=
  fun i j => covectorVariable (i.val,j)

theorem covectorMatrix_entries_independent :
    AlgebraicIndependent ℚ (fun ij : VN×VN => covectorMatrix n ij.1 ij.2) := by
  let e (ij : VN×VN) : ℕ×VN := (ij.1.val,ij.2)
  have he : Function.Injective e := by
    intro x y h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (congrArg (fun p : ℕ×VN => p.2) h)
  exact covectorVariable_independent.comp e he

noncomputable def matrixPolyToCovector : MatrixPolynomial ℚ VN →ₐ[ℚ] CL :=
  MvPolynomial.aeval (fun (ij : VN×VN) => covectorMatrix n ij.1 ij.2)

theorem matrixPolyToCovector_injective : Function.Injective (matrixPolyToCovector (n:=n)) :=
  covectorMatrix_entries_independent (n:=n)

noncomputable def matrixFunctionToCovector : MQ →+* CL :=
  IsFractionRing.lift (g:=(matrixPolyToCovector (n:=n)).toRingHom) matrixPolyToCovector_injective

noncomputable local instance : Algebra MQ CL :=
  matrixFunctionToCovector.toAlgebra

theorem matrixEntry_covectorMatrix (i j : VN) :
    algebraMap MQ CL (matrixEntry ℚ i j)=covectorMatrix n i j := by
  change matrixFunctionToCovector (matrixEntry ℚ i j)=_
  rw [matrixFunctionToCovector,matrixEntry,IsFractionRing.lift_algebraMap]
  simp [matrixPolyToCovector]

theorem covectorMatrix_det_ne_zero : (covectorMatrix n).det≠0 := by
  let A : Matrix VN VN MQ := fun i j => matrixEntry ℚ i j
  have E : (algebraMap MQ CL).mapMatrix A=covectorMatrix n := by
    ext i j; exact matrixEntry_covectorMatrix i j
  intro h
  rw [← E,← RingHom.map_det] at h
  exact generic_matrix_det_ne_zero ((algebraMap MQ CL).injective (h.trans (map_zero _).symm))

private theorem faceBasis_singleton_lift {R : Type*} [Field R] (x : VN) :
    faceBasis (K:=R) ({x} : Finset VN)=generator R x := by
  rw [faceBasis_eq_prod,Finset.sort_singleton]
  simp

private theorem matrixExterior_generator_lift (A : Matrix VN VN CL) (j : VN) :
    matrixExterior A (generator CL j) = ∑ i : VN, A i j • generator CL i := by
  rw [matrixExterior,generator,ExteriorAlgebra.map_apply_ι,matrixVertex_single_one,map_sum]
  simp only [map_smul,generator]

private theorem exteriorScalarEmbed_generator_lift (x : VN) :
    exteriorScalarEmbed (Q:=CL) (generator MQ x)=generator CL x := by
  rw [← faceBasis_singleton_lift,exteriorScalarEmbed_basis,faceBasis_singleton_lift]

/-- The actual matrix over the existing generic covector field is the
scalar extension of the square rational generic matrix. -/
theorem genericExterior_in_covectorField (x : E MQ VN) :
    exteriorScalarEmbed (Q:=CL) (genericExterior (K:=ℚ) x)=
      matrixExterior (covectorMatrix n) (exteriorScalarEmbed (Q:=CL) x) := by
  have H (j : VN) :
      exteriorScalarEmbed (Q:=CL) (genericExterior (K:=ℚ) (generator MQ j)) =
        matrixExterior (covectorMatrix n) (exteriorScalarEmbed (Q:=CL) (generator MQ j)) := by
    rw [genericExterior_generator,map_sum,exteriorScalarEmbed_generator_lift,matrixExterior_generator_lift]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smulₛₗ,exteriorScalarEmbed_generator_lift,matrixEntry_covectorMatrix]
  have E : (exteriorScalarEmbed (K:=MQ) (Q:=CL) (V:=VN)).comp (genericExterior (K:=ℚ)).toLinearMap =
      (matrixExterior (covectorMatrix n)).toLinearMap.comp exteriorScalarEmbed := by
    apply (faceBasis (K:=MQ) (V:=VN)).ext
    intro s
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,faceBasis_eq_prod]
    induction s.sort (·≤·) with
    | nil =>
      simp only [List.map_nil,List.prod_nil,map_one]
      rw [← faceBasis_empty (K:=MQ) (V:=VN),exteriorScalarEmbed_basis,faceBasis_empty]
      simp
    | cons j l ih =>
      simp only [List.map_cons,List.prod_cons,map_mul,exteriorScalarEmbed_mul,H,ih]
  exact DFunLike.congr_fun E x

theorem covector_matrix_pivots (U : Submodule MQ (E MQ VN)) :
    pivots (lexWeight VN)
      ((scalarGroundSpan (Q:=CL) U).map (matrixExterior (covectorMatrix n)).toLinearMap) =
    pivots (lexWeight VN) (U.map (genericExterior (K:=ℚ)).toLinearMap) := by
  have E := scalarGroundSpan_map (K:=MQ) (L:=CL)
    (genericExterior (K:=ℚ) (V:=VN)).toLinearMap
    (matrixExterior (covectorMatrix n)).toLinearMap
    (fun x => (genericExterior_in_covectorField x).symm) U
  rw [E,pivots_scalarGroundSpan]

#print axioms covectorMatrix_det_ne_zero
#print axioms covector_matrix_pivots

end HTTrees.Exterior
