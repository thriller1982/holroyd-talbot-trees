module

public import HTTrees.MatrixContractionTransport
public import HTTrees.ExteriorPivotExtension

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [LinearOrder V] [Fintype V]

theorem projectDegree_insert_succ (k : ℕ) (v : V) (x : E L V) :
    projectDegree L (k+1) (insertOperator L v x) =
      insertOperator L v (projectDegree L k x) := by
  have E : (projectDegree L (k+1)).comp (insertOperator L v) =
      (insertOperator L v).comp (projectDegree L k) := by
    apply (faceBasis (K:=L) (V:=V)).ext
    intro s
    simp only [LinearMap.comp_apply,projectDegree_basis,insertOperator_basis]
    by_cases h : v∈s
    · by_cases hk : s.card=k <;> simp [h,hk,insertOperator_basis]
    · simp only [h,ite_false,map_smul,projectDegree_basis,Finset.card_insert_of_notMem h,add_left_inj]
      by_cases hk : s.card=k <;> simp [hk,h,insertOperator_basis]
  exact DFunLike.congr_fun E x

theorem projectDegree_mul_generator_eq_self {k : ℕ} (v : V) {x : E L V}
    (hx : projectDegree L k x=x) :
    projectDegree L (k+1) (generator L v*x)=generator L v*x := by
  rw [← insertOperator_eq_generator_mul,projectDegree_insert_succ,hx]

theorem matrixExterior_generator (A : Matrix V V L) (j : V) :
    matrixExterior A (generator L j) = ∑ i : V, A i j • generator L i := by
  rw [matrixExterior,generator,ExteriorAlgebra.map_apply_ι,matrixVertex_single_one,map_sum]
  simp only [map_smul,generator]

theorem matrixExterior_prod_generator_grade (A : Matrix V V L) (s : List V) :
    projectDegree L s.length (matrixExterior A (s.map (generator L)).prod)=
      matrixExterior A (s.map (generator L)).prod := by
  induction s with
  | nil =>
    simp only [List.length_nil,List.map_nil,List.prod_nil,map_one]
    rw [← faceBasis_empty (K:=L) (V:=V),projectDegree_basis]
    simp
  | cons j s ih =>
    simp only [List.length_cons,List.map_cons,List.prod_cons,map_mul,matrixExterior_generator,Finset.sum_mul]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_mul_assoc,map_smul,projectDegree_mul_generator_eq_self i ih]

theorem matrixExterior_faceBasis_grade (A : Matrix V V L) (s : Finset V) :
    projectDegree L s.card (matrixExterior A (faceBasis s))=matrixExterior A (faceBasis s) := by
  rw [faceBasis_eq_prod]
  simpa using matrixExterior_prod_generator_grade A (s.sort (·≤·))

theorem projectDegree_matrixExterior (A : Matrix V V L) (k : ℕ) (u : E L V) :
    projectDegree L k (matrixExterior A u)=matrixExterior A (projectDegree L k u) := by
  have E : (projectDegree L k).comp (matrixExterior A).toLinearMap=
      (matrixExterior A).toLinearMap.comp (projectDegree L k) := by
    apply (faceBasis (K:=L) (V:=V)).ext
    intro s
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,projectDegree_basis]
    by_cases hs : s.card=k
    · rw [if_pos hs,← hs]
      exact matrixExterior_faceBasis_grade A s
    · rw [if_neg hs,map_zero]
      have H := matrixExterior_faceBasis_grade A s
      apply (faceBasis (K:=L) (V:=V)).repr.injective
      ext t
      change faceCoeff (projectDegree L k (matrixExterior A (faceBasis s))) t=faceCoeff 0 t
      rw [faceCoeff_projectDegree]
      by_cases ht : t.card=k
      · rw [if_pos ht]
        have HH := congrArg (fun x => faceCoeff x t) H
        rw [faceCoeff_projectDegree,if_neg (ht ▸ Ne.symm hs)] at HH
        simpa [faceCoeff] using HH.symm
      · simp [ht,faceCoeff]
  exact DFunLike.congr_fun E u

#print axioms projectDegree_matrixExterior

end HTTrees.Exterior
