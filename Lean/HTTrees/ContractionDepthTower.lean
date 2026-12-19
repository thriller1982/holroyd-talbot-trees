module

public import HTTrees.GradedContractionSystem
public import HTTrees.TranscendenceTower

@[expose] public section

namespace HTTrees.ExactCover

open Cardinal Exterior

universe u

variable {F K L V M : Type u} [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
  [DecidableEq V] [AddCommGroup M] [Module L M]

def GradedContractionSystem.HasDepth (F : Type u) [Field F] [Algebra F L]
    (C : GradedContractionSystem L V M) (A : Finset V) (d : ℕ) : Prop :=
  ∀ (b : V → L) (j : ℕ), j < d →
    ((A.card-d+j : ℕ) : Cardinal) < Algebra.trdeg F (IntermediateField.adjoin F (b '' (A : Set V))) →
      C.Exact b j

/-- The contraction-pencil depth loss in a single fixed scalar field,
using successively larger fields for the genericity tests. -/
theorem GradedContractionSystem.kernel_depth_of_independent [IsAlgClosed L] [Module.Finite L M]
    (C : GradedContractionSystem L V M) (A : Finset V) {d : ℕ} (hd : d ≤ A.card)
    (hC : C.HasDepth F A d) (a : V → K)
    (ha : AlgebraicIndependent F (fun i : (A : Set V) => algebraMap K L (a i))) :
    (C.kernel (fun i => algebraMap K L (a i))).HasDepth K A (d-1) := by
  let a' : V → L := fun i => algebraMap K L (a i)
  have he : Set.range (fun i : (A : Set V) => a' i) = a' '' (A : Set V) := by
    ext x
    exact ⟨fun ⟨i,hi⟩ => ⟨i,i.property,hi⟩,fun ⟨i,hi,hx⟩ => ⟨⟨i,hi⟩,hx⟩⟩
  have ha' := trdeg_adjoin_of_independent (F:=F) (fun i : (A : Set V) => a' i) ha
  have hcard : (#(A : Set V) : Cardinal) = (A.card : Cardinal) := by
    classical
    simp
  rw [he,hcard] at ha'
  intro b j hj ht
  have hAExact (i : ℕ) (hi : i < d) : C.Exact a' i := by
    apply hC a' i hi
    rw [ha']
    exact_mod_cast (show A.card-d+i < A.card by omega)
  apply C.kernel_exact_of_pencil a' b j (hAExact j (by omega)) (hAExact (j+1) (by omega))
  intro c
  have hP : ((A.card-d+j : ℕ) : Cardinal) <
      Algebra.trdeg K (IntermediateField.adjoin K ((b+c • a') '' (A : Set V))) := by
    by_contra! h
    have H := covector_pencil_trdeg_le a b (A : Set V) c
    change Algebra.trdeg K (IntermediateField.adjoin K (b '' (A : Set V))) ≤
      Algebra.trdeg K (IntermediateField.adjoin K ((b+c • a') '' (A : Set V))) + 1 at H
    have he : ((A.card-d+j : ℕ) : Cardinal) + 1 = ((A.card-(d-1)+j : ℕ) : Cardinal) := by
      exact_mod_cast (show A.card-d+j+1 = A.card-(d-1)+j by omega)
    exact (not_le_of_gt ht) (H.trans ((add_le_add_left h 1).trans_eq he))
  exact hC _ j (by omega) (hP.trans_le (trdeg_adjoin_le_of_base_tower (F:=F) _))

#print axioms GradedContractionSystem.kernel_depth_of_independent

end HTTrees.ExactCover
