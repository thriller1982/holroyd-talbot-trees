module

public import HTTrees.ContractionKernelChain

@[expose] public section

namespace HTTrees.ExactCover

universe u

variable {V M : Type u} [DecidableEq V] [AddCommGroup M] [Module (CovectorField V) M]

/-- At step i the image has already lost i exterior positions, so its
degree-k piece is obtained by mapping the previous degree k+1 piece. -/
noncomputable def GradedContractionSystem.genericImages
    (C : GradedContractionSystem (CovectorField V) V M) : ℕ → ℕ → Submodule (CovectorField V) M
  | 0, k => C.piece k
  | i+1, k => (C.genericImages i (k+1)).map (C.contract (fun v => covectorVariable (i,v)))

theorem GradedContractionSystem.genericKernels_contract
    (C : GradedContractionSystem (CovectorField V) V M) (i : ℕ) :
    (C.genericKernels i).contract = C.contract := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (C.genericKernels i).contract=C.contract
    exact ih

/-- Within the useful degree range, successive images and successive
kernels agree. The inclusive end is needed to lift a face of size d−1. -/
theorem GradedContractionSystem.genericImages_eq_kernels [Module.Finite (CovectorField V) M]
    (C : GradedContractionSystem (CovectorField V) V M) (A : Finset V) {d : ℕ}
    (hd : d≤A.card) (hC : C.HasDepth (covectorGround V 0) A d) :
    ∀ i k, i+k≤d → C.genericImages i k=(C.genericKernels i).piece k := by
  intro i
  induction i with
  | zero => intro k _; rfl
  | succ i ih =>
    intro k hk
    have H := C.genericKernels_exact A hd hC i k (by omega)
    have E := C.genericKernels_contract i
    change (C.genericImages i (k+1)).map (C.contract (fun v => covectorVariable (i,v)))=
      CycleSpace ((C.genericKernels i).contract (fun v => covectorVariable (i,v))) ((C.genericKernels i).piece k)
    rw [ih (k+1) (by omega),← E]
    apply le_antisymm
    · rintro x ⟨y,hy,rfl⟩
      exact mem_cycleSpace.mpr ⟨(C.genericKernels i).prev _ k y hy,(C.genericKernels i).sq _ y⟩
    · intro x hx
      exact Submodule.mem_map.mpr (H x hx)

#print axioms GradedContractionSystem.genericImages_eq_kernels

end HTTrees.ExactCover
