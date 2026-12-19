module

public import HTTrees.ContractionDepthTower

@[expose] public section

namespace HTTrees.ExactCover

open Cardinal Exterior

universe u

variable {F L V M : Type u} [Field F] [Field L] [Algebra F L]
  [DecidableEq V] [AddCommGroup M] [Module L M]

/-- Images of one fixed contraction form a graded system for all other
contractions; anticommutation makes them stable. -/
def GradedContractionSystem.image (C : GradedContractionSystem L V M) (a : V → L) :
    GradedContractionSystem L V M where
  piece j := FirstImage (C.contract a) (C.piece (j+1))
  contract := C.contract
  prev b j x hx := by
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hx
    refine Submodule.mem_map.mpr ⟨-(C.contract b z),
      Submodule.neg_mem _ (C.prev b (j+1) z hz),?_⟩
    rw [map_neg,C.anti,neg_neg]
  zero b x hx := by
    obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hx
    exact C.zero _ _ (C.prev a 0 z hz)
  sq := C.sq
  anti := C.anti

/-- A fixed support contraction loses at most one unit of depth in its
kernel and image if the quotient homology is exact in the two adjacent
grades for the test covector. Unlike the independent-row version, the
fixed covector may itself have homology. -/
theorem GradedContractionSystem.kernel_image_depth_of_relative [IsAlgClosed L] [Module.Finite L M]
    (C : GradedContractionSystem L V M) (A : Finset V) {d : ℕ}
    (hd : d≤A.card) (hC : C.HasDepth F A d) (a : V → F)
    (hrel : ∀ (b : V → L) (j : ℕ), j<d-1 →
      ((A.card-(d-1)+j : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (b '' (A : Set V))) →
      let f := C.contract (fun x => algebraMap F L (a x))
      let g := C.contract b
      ∃ B : Submodule L M,
        QuotientExactAt g (FirstKernel f (C.piece j)) (FirstKernel f (C.piece (j+1)))
          B (FirstImage f (C.piece (j+1))) ∧
        QuotientExactAt g (FirstKernel f (C.piece (j+1))) (FirstKernel f (C.piece (j+2)))
          (FirstImage f (C.piece (j+1))) (FirstImage f (C.piece (j+2)))) :
    (C.kernel (fun x => algebraMap F L (a x))).HasDepth F A (d-1) ∧
    (C.image (fun x => algebraMap F L (a x))).HasDepth F A (d-1) := by
  let a' : V → L := fun x => algebraMap F L (a x)
  have joined (b : V → L) (j : ℕ) (hj : j<d-1)
      (ht : ((A.card-(d-1)+j : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (b '' (A : Set V)))) :
      (C.kernel a').Exact b j ∧ (C.image a').Exact b j := by
    obtain ⟨B,h0,h1⟩ := hrel b j hj ht
    apply exactAt_kernel_image_of_pencil (C.contract a') (C.contract b)
      (C.piece j) (C.piece (j+1)) (C.piece (j+2))
      (C.prev a' j) (C.prev a' (j+1)) (C.prev b j) (C.prev b (j+1))
      (C.sq a') (C.sq b) (C.anti a' b) (B:=B) h0 h1
    intro c
    have H := covector_pencil_trdeg_le a b (A : Set V) c
    change Algebra.trdeg F (IntermediateField.adjoin F (b '' (A : Set V))) ≤
      Algebra.trdeg F (IntermediateField.adjoin F ((b+c • a') '' (A : Set V)))+1 at H
    have hp : ((A.card-d+j : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F ((b+c • a') '' (A : Set V))) := by
      by_contra! h
      have HE : ((A.card-d+j : ℕ) : Cardinal)+1≤((A.card-(d-1)+j : ℕ) : Cardinal) := by
        exact_mod_cast (show A.card-d+j+1≤A.card-(d-1)+j by omega)
      exact (not_le_of_gt ht) (H.trans ((add_le_add_left h 1).trans HE))
    simpa only [GradedContractionSystem.Exact,map_add,map_smul] using hC (b+c • a') j (by omega) hp
  exact ⟨fun b j hj ht => (joined b j hj ht).1,fun b j hj ht => (joined b j hj ht).2⟩

#print axioms GradedContractionSystem.kernel_image_depth_of_relative

end HTTrees.ExactCover
