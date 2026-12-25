module

public import HTTrees.GenericDimension
public import HTTrees.ExteriorNaturality
public import HTTrees.ExteriorProjection

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [LinearOrder V] [Fintype V]

noncomputable def matrixVertex (A : Matrix V V L) : VertexSpace L V →ₗ[L] VertexSpace L V :=
  (Finsupp.basisSingleOne : Module.Basis V L (VertexSpace L V)).constr L
    (fun j => ∑ i : V, A i j • Finsupp.single i 1)

@[simp] theorem matrixVertex_single_one (A : Matrix V V L) (j : V) :
    matrixVertex A (Finsupp.single j 1)=∑ i : V, A i j • Finsupp.single i 1 := by
  exact Module.Basis.constr_basis _ _ _ _

noncomputable def matrixExterior (A : Matrix V V L) : E L V →ₐ[L] E L V :=
  ExteriorAlgebra.map (matrixVertex A)

theorem matrixExterior_injective_of_det_ne_zero (A : Matrix V V L) (hA : A.det≠0) :
    Function.Injective (matrixExterior A) := by
  let B : Module.Basis V L (VertexSpace L V) := Finsupp.basisSingleOne
  letI : Module.Finite L (VertexSpace L V) := Module.Finite.of_basis B
  have E : LinearMap.toMatrix B B (matrixVertex A)=A := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change B.repr (matrixVertex A (Finsupp.single j 1)) i = _
    rw [matrixVertex_single_one]
    classical
    simp [B,Finsupp.single_apply]
  have hdet : (matrixVertex A).det≠0 := by
    rw [← LinearMap.det_toMatrix B,E]
    exact hA
  exact ExteriorAlgebra.map_injective_field (by
    by_contra hn
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))

theorem pull_coordinate_matrix (A : Matrix V V L) (i : V) :
    pullCovector (fun j => if j=i then 1 else 0) (matrixVertex A)=A i := by
  classical
  funext j
  rw [pullCovector,matrixVertex_single_one,map_sum]
  simp only [map_smul,evalCovector_single_one,smul_eq_mul]
  simp

/-- After a generic change of vertex basis, contracting with a coordinate
is exactly contracting before the change with the corresponding row. -/
theorem coordinate_matrixExterior (A : Matrix V V L) (i : V) (x : E L V) :
    coordinate L i (matrixExterior A x)=matrixExterior A (contraction (A i) x) := by
  rw [coordinate,matrixExterior,contraction_map,pull_coordinate_matrix]

theorem matrixExterior_map_contraction (A : Matrix V V L) (i : V) (S : Submodule L (E L V)) :
    (S.map (matrixExterior A).toLinearMap).map (coordinate L i) =
      (S.map (contraction (A i))).map (matrixExterior A).toLinearMap := by
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨contraction (A i) u,Submodule.mem_map.mpr ⟨u,hu,rfl⟩,(coordinate_matrixExterior A i u).symm⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨matrixExterior A u,Submodule.mem_map.mpr ⟨u,hu,rfl⟩,coordinate_matrixExterior A i u⟩

/-- Kernels commute with transport as well, when the matrix is invertible. -/
theorem matrixExterior_cycleSpace (A : Matrix V V L) (hA : A.det≠0)
    (i : V) (S : Submodule L (E L V)) :
    ExactCover.CycleSpace (coordinate L i) (S.map (matrixExterior A).toLinearMap) =
      (ExactCover.CycleSpace (contraction (A i)) S).map (matrixExterior A).toLinearMap := by
  ext x
  constructor
  · intro h
    obtain ⟨⟨u,hu,rfl⟩,hz⟩ := ExactCover.mem_cycleSpace.mp h
    change coordinate L i (matrixExterior A u)=0 at hz
    rw [coordinate_matrixExterior,← map_zero (matrixExterior A)] at hz
    exact Submodule.mem_map.mpr ⟨u,ExactCover.mem_cycleSpace.mpr
      ⟨hu,matrixExterior_injective_of_det_ne_zero A hA hz⟩,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨hU,hz⟩ := ExactCover.mem_cycleSpace.mp hu
    exact ExactCover.mem_cycleSpace.mpr ⟨Submodule.mem_map.mpr ⟨u,hU,rfl⟩,by
      change coordinate L i (matrixExterior A u)=0
      rw [coordinate_matrixExterior,hz,map_zero]⟩

#print axioms matrixExterior_map_contraction
#print axioms matrixExterior_cycleSpace

end HTTrees.Exterior
