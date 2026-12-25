module

public import HTTrees.ExteriorConjugacyRing

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K Q V : Type*} [Field K] [Field Q] [Algebra K Q] [LinearOrder V]

def scalarSemi : K →ₛₗ[algebraMap K Q] Q where
  toFun := algebraMap K Q
  map_add' := map_add _
  map_smul' := map_mul _

noncomputable def exteriorScalarEmbed : E K V →ₛₗ[algebraMap K Q] E Q V := by
  let f : (Finset V →₀ K) →ₛₗ[algebraMap K Q] (Finset V →₀ Q) :=
    Finsupp.mapRange.linearMap scalarSemi
  exact faceBasis.repr.symm.toLinearMap.comp (f.comp faceBasis.repr.toLinearMap)

theorem faceCoeff_exteriorScalarEmbed (u : E K V) (s : Finset V) :
    faceCoeff (exteriorScalarEmbed (Q := Q) u) s = algebraMap K Q (faceCoeff u s) := by
  change faceBasis.repr (faceBasis.repr.symm _) s = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem exteriorScalarEmbed_basis (s : Finset V) :
    exteriorScalarEmbed (faceBasis (K := K) s) = faceBasis (K := Q) s := by
  classical
  apply (faceBasis (K := Q) (V := V)).repr.injective
  ext t
  change faceCoeff (exteriorScalarEmbed (faceBasis s)) t = faceCoeff (faceBasis s) t
  rw [faceCoeff_exteriorScalarEmbed]
  by_cases h : s = t <;> simp [h,faceCoeff]

private theorem exteriorScalarEmbed_basis_mul (s t : Finset V) :
    exteriorScalarEmbed (faceBasis (K := K) s * faceBasis t) = faceBasis (K := Q) s * faceBasis t := by
  by_cases hd : Disjoint s t
  · let BS : Module.Basis V K (VertexSpace K V) := Finsupp.basisSingleOne
    let BQ : Module.Basis V Q (VertexSpace Q V) := Finsupp.basisSingleOne
    let S : Set.powersetCard V s.card := Set.powersetCard.ofCard (s := s) rfl
    let T : Set.powersetCard V t.card := Set.powersetCard.ofCard (s := t) rfl
    have H := ExteriorAlgebra.basis_mul_of_disjoint BS S T hd
    have G := ExteriorAlgebra.basis_mul_of_disjoint BQ S T hd
    let sign := (Set.powersetCard.permOfDisjoint (s := S) (t := T) hd).sign
    change faceBasis (K := K) s * faceBasis t = sign • faceBasis (s.disjUnion t hd) at H
    change faceBasis (K := Q) s * faceBasis t = sign • faceBasis (s.disjUnion t hd) at G
    rcases Int.units_eq_one_or sign with hs | hs
    · rw [H,G,hs,one_smul,one_smul,exteriorScalarEmbed_basis]
    · rw [H,G,hs,Units.neg_smul,Units.neg_smul,one_smul,one_smul]
      change exteriorScalarEmbed (-(faceBasis (K := K) (s.disjUnion t hd))) = _
      rw [map_neg,exteriorScalarEmbed_basis]
  · rw [basis_mul_eq_zero hd,basis_mul_eq_zero hd]
    exact map_zero (exteriorScalarEmbed (K := K) (V := V))

theorem exteriorScalarEmbed_mul [Fintype V] (u v : E K V) :
    exteriorScalarEmbed (Q := Q) (u*v) = exteriorScalarEmbed u * exteriorScalarEmbed v := by
  rw [wedge_basis_expansion u v,wedge_basis_expansion (exteriorScalarEmbed u) (exteriorScalarEmbed v)]
  change exteriorScalarEmbed _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smulₛₗ,exteriorScalarEmbed_basis_mul,
    faceCoeff_exteriorScalarEmbed,faceCoeff_exteriorScalarEmbed,map_mul]


#print axioms exteriorScalarEmbed_mul

end HTTrees.Exterior
