module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace HTTrees.Exterior

variable {K V : Type*} [Field K] [DecidableEq V]

abbrev MatrixPolynomial (K V : Type*) [CommSemiring K] := MvPolynomial (V × V) K
abbrev MatrixFunction (K V : Type*) [CommRing K] := FractionRing (MatrixPolynomial K V)

noncomputable def polyShear (c : K) (lo hi : V) :
    MatrixPolynomial K V →ₐ[K] MatrixPolynomial K V :=
  MvPolynomial.aeval (fun p =>
    if p.1 = lo then MvPolynomial.X p + MvPolynomial.C c * MvPolynomial.X (hi,p.2)
    else MvPolynomial.X p)

@[simp] theorem polyShear_X (c : K) (lo hi : V) (p : V × V) :
    polyShear c lo hi (MvPolynomial.X p) =
      if p.1 = lo then MvPolynomial.X p + MvPolynomial.C c * MvPolynomial.X (hi,p.2)
      else MvPolynomial.X p := by
  simp [polyShear]

theorem polyShear_comp_neg (c : K) (lo hi : V) (hne : hi ≠ lo) :
    (polyShear c lo hi).comp (polyShear (-c) lo hi) = AlgHom.id K (MatrixPolynomial K V) := by
  apply MvPolynomial.algHom_ext
  rintro ⟨i,j⟩
  by_cases h : i = lo
  · subst i
    simp [hne]
  · simp [h]

noncomputable def polyShearEquiv (c : K) (lo hi : V) (hne : hi ≠ lo) :
    MatrixPolynomial K V ≃ₐ[K] MatrixPolynomial K V :=
  AlgEquiv.ofAlgHom (polyShear c lo hi) (polyShear (-c) lo hi)
    (polyShear_comp_neg c lo hi hne) (by simpa using polyShear_comp_neg (-c) lo hi hne)

noncomputable def rationalShearEquiv (c : K) (lo hi : V) (hne : hi ≠ lo) :
    MatrixFunction K V ≃+* MatrixFunction K V :=
  IsFractionRing.ringEquivOfRingEquiv (polyShearEquiv c lo hi hne).toRingEquiv

noncomputable def matrixEntry (K : Type*) [Field K] (i j : V) : MatrixFunction K V :=
  algebraMap (MatrixPolynomial K V) (MatrixFunction K V) (MvPolynomial.X (i,j))

/-- The row shear of the generic matrix is induced by a coefficient
automorphism of its rational function field. -/
theorem rationalShear_matrixEntry (c : K) (lo hi : V) (hne : hi ≠ lo) (i j : V) :
    rationalShearEquiv c lo hi hne (matrixEntry K i j) =
      if i = lo then matrixEntry K i j + algebraMap K (MatrixFunction K V) c * matrixEntry K hi j
      else matrixEntry K i j := by
  unfold rationalShearEquiv matrixEntry
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  change algebraMap (MatrixPolynomial K V) (MatrixFunction K V)
    (polyShear c lo hi (MvPolynomial.X (i,j))) = _
  rw [polyShear_X]
  by_cases h : i = lo
  · simp [h,IsScalarTower.algebraMap_apply K (MatrixPolynomial K V) (MatrixFunction K V)]
  · simp [h]

/-- The generic matrix is invertible: specializing the polynomial
determinant at the identity gives one. -/
theorem generic_matrix_det_ne_zero [Fintype V] :
    Matrix.det (fun i j : V => matrixEntry K i j) ≠ 0 := by
  let P : Matrix V V (MatrixPolynomial K V) := fun i j => MvPolynomial.X (i,j)
  let f : MatrixPolynomial K V →ₐ[K] K := MvPolynomial.aeval
    (fun p => if p.1 = p.2 then 1 else 0)
  have hP : P.map f = 1 := by
    ext i j
    change f (MvPolynomial.X (i,j)) = (1 : Matrix V V K) i j
    simp [f,Matrix.one_apply]
  have hdet : P.det ≠ 0 := by
    intro hz
    have H := congrArg f hz
    change f.toRingHom P.det = f.toRingHom 0 at H
    rw [RingHom.map_det, map_zero] at H
    change (P.map f).det = 0 at H
    rw [hP,Matrix.det_one] at H
    exact one_ne_zero H
  intro hz
  change (P.map (algebraMap (MatrixPolynomial K V) (MatrixFunction K V))).det = 0 at hz
  change ((algebraMap (MatrixPolynomial K V) (MatrixFunction K V)).mapMatrix P).det = 0 at hz
  rw [← RingHom.map_det] at hz
  exact hdet (IsFractionRing.injective (MatrixPolynomial K V) (MatrixFunction K V)
    (hz.trans (map_zero _).symm))

#print axioms rationalShear_matrixEntry

end HTTrees.Exterior
