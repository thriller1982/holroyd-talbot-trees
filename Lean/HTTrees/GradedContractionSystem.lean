module

public import HTTrees.ExteriorPencil
public import HTTrees.ExteriorRank

@[expose] public section

namespace HTTrees.ExactCover

variable {K M V : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- A common ambient module for successive contraction kernels.
The zero piece has no outgoing differential. -/
structure GradedContractionSystem (K V M : Type*) [Field K] [AddCommGroup M] [Module K M] where
  piece : ℕ → Submodule K M
  contract : (V → K) →ₗ[K] (M →ₗ[K] M)
  prev : ∀ a i x, x ∈ piece (i+1) → contract a x ∈ piece i
  zero : ∀ a x, x ∈ piece 0 → contract a x = 0
  sq : ∀ a x, contract a (contract a x) = 0
  anti : ∀ a b x, contract a (contract b x) = -contract b (contract a x)

abbrev GradedContractionSystem.Exact (C : GradedContractionSystem K V M)
    (a : V → K) (j : ℕ) :=
  ExactAt (C.contract a) (C.piece j) (C.piece (j+1))

def GradedContractionSystem.kernel (C : GradedContractionSystem K V M)
    (a : V → K) : GradedContractionSystem K V M where
  piece j := FirstKernel (C.contract a) (C.piece j)
  contract := C.contract
  prev b j x hx := by
    obtain ⟨hp,hq⟩ := mem_cycleSpace.mp hx
    exact mem_cycleSpace.mpr ⟨C.prev b j x hp,by rw [C.anti, hq,map_zero,neg_zero]⟩
  zero b x hx := C.zero b x (mem_cycleSpace.mp hx).1
  sq := C.sq
  anti := C.anti

/-- An adjacent exactness band is enough for one generic kernel step. -/
theorem GradedContractionSystem.kernel_exact_of_pencil [IsAlgClosed K] [Module.Finite K M]
    (C : GradedContractionSystem K V M) (a b : V → K) (j : ℕ)
    (ha : C.Exact a j) (ha' : C.Exact a (j+1))
    (hP : ∀ c : K, C.Exact (b+c • a) j) : (C.kernel a).Exact b j := by
  let A := C.contract a
  let B := C.contract b
  let S := C.piece j
  let T := C.piece (j+1)
  let U := C.piece (j+2)
  have qexact {P Q W : Submodule K M} (h : ExactAt A P Q) :
      QuotientExactAt B (FirstKernel A P) (FirstKernel A Q) W (FirstImage A Q) := by
    intro x hx _
    obtain ⟨y,hy,hyx⟩ := h x hx
    exact ⟨0,Submodule.zero_mem _,by
      rw [map_zero,sub_zero]
      exact Submodule.mem_map.mpr ⟨y,hy,hyx⟩⟩
  have H := exactAt_kernel_image_of_pencil A B S T U
    (C.prev a j) (C.prev a (j+1)) (C.prev b j) (C.prev b (j+1))
    (C.sq a) (C.sq b) (C.anti a b) (B:=⊥)
    (qexact ha) (qexact ha') (fun c => by
      have HP := hP c
      change ExactAt (C.contract (b+c • a)) S T at HP
      simpa only [map_add,map_smul] using HP)
  exact H.1

theorem GradedContractionSystem.kernel_rank_step [Module.Finite K M]
    (C : GradedContractionSystem K V M) (a : V → K) (j : ℕ) (h : C.Exact a j) :
    Module.finrank K (C.piece (j+1)) =
      Module.finrank K ((C.kernel a).piece (j+1)) +
      Module.finrank K ((C.kernel a).piece j) := by
  exact finrank_add_of_exact
    (fun x hx => mem_cycleSpace.mpr ⟨C.prev a j x hx,C.sq a x⟩) h

theorem GradedContractionSystem.kernel_piece_zero (C : GradedContractionSystem K V M)
    (a : V → K) : (C.kernel a).piece 0 = C.piece 0 := by
  ext x
  exact mem_cycleSpace.trans ⟨And.left,fun h => ⟨h,C.zero a x h⟩⟩

#print axioms GradedContractionSystem.kernel_exact_of_pencil
#print axioms GradedContractionSystem.kernel_rank_step

end HTTrees.ExactCover
