module

public import HTTrees.ExteriorConjugacy
public import HTTrees.ExteriorLeibniz

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {L V : Type*} [Field L] [LinearOrder V]

@[simp] theorem coefficientConj_basis (σ : L ≃+* L) (s : Finset V) :
    coefficientConj σ (faceBasis s) = faceBasis s := by
  classical
  apply (faceBasis (K := L) (V := V)).repr.injective
  ext t
  change faceCoeff (coefficientConj σ (faceBasis s)) t = faceCoeff (faceBasis s) t
  rw [faceCoeff_coefficientConj]
  by_cases h : s = t <;> simp [h,faceCoeff]

theorem coefficientConj_basis_mul (σ : L ≃+* L) (s t : Finset V) :
    coefficientConj σ (faceBasis s * faceBasis t) = faceBasis (K := L) s * faceBasis t := by
  by_cases hd : Disjoint s t
  · let BS : Module.Basis V L (VertexSpace L V) := Finsupp.basisSingleOne
    let S : Set.powersetCard V s.card := Set.powersetCard.ofCard (s := s) rfl
    let T : Set.powersetCard V t.card := Set.powersetCard.ofCard (s := t) rfl
    have H := ExteriorAlgebra.basis_mul_of_disjoint BS S T hd
    change faceBasis s * faceBasis t =
      (Set.powersetCard.permOfDisjoint (s := S) (t := T) hd).sign • faceBasis (s.disjUnion t hd) at H
    rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint (s := S) (t := T) hd).sign with hσ | hσ
    · rw [H,hσ,one_smul,coefficientConj_basis]
    · rw [H,hσ,Units.neg_smul,one_smul,map_neg,coefficientConj_basis]
  · rw [basis_mul_eq_zero hd,map_zero]

theorem wedge_basis_expansion [Fintype V] (u v : E L V) :
    u*v = ∑ s : Finset V, ∑ t : Finset V,
      (faceCoeff u s * faceCoeff v t) • (faceBasis s * faceBasis t) := by
  conv_lhs => rw [← (faceBasis (K := L)).sum_repr u, ← (faceBasis (K := L)).sum_repr v]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul,faceCoeff]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  rw [mul_comm]

theorem coefficientConj_mul [Fintype V] (σ : L ≃+* L) (u v : E L V) :
    coefficientConj σ (u*v) = coefficientConj σ u * coefficientConj σ v := by
  rw [wedge_basis_expansion u v,wedge_basis_expansion (coefficientConj σ u) (coefficientConj σ v)]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smulₛₗ,coefficientConj_basis_mul,faceCoeff_coefficientConj,faceCoeff_coefficientConj]
  change σ (faceCoeff u s * faceCoeff v t) • (faceBasis s * faceBasis t) = _
  rw [map_mul]

/-- Field automorphisms extend multiplicatively on exterior coefficients. -/
noncomputable def coefficientConjRing [Fintype V] (σ : L ≃+* L) : E L V →+* E L V where
  toFun := coefficientConj σ
  map_zero' := map_zero _
  map_one' := by rw [← faceBasis_empty (K := L) (V := V),coefficientConj_basis]
  map_add' := map_add _
  map_mul' := coefficientConj_mul σ

@[simp] theorem coefficientConjRing_apply [Fintype V] (σ : L ≃+* L) (u : E L V) :
    coefficientConjRing σ u = coefficientConj σ u := rfl

theorem generator_eq_faceBasis_singleton (v : V) :
    generator L v = faceBasis (K := L) {v} := by rw [faceBasis_eq_prod]; simp

@[simp] theorem coefficientConj_generator (σ : L ≃+* L) (v : V) :
    coefficientConj σ (generator L v) = generator L v := by
  rw [generator_eq_faceBasis_singleton,coefficientConj_basis]

#print axioms coefficientConj_mul

end HTTrees.Exterior
