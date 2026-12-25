module

public import HTTrees.ExteriorRank
public import HTTrees.ExteriorPencil
public import HTTrees.PencilTrdeg

@[expose] public section

namespace HTTrees.Exterior

open Cardinal ExactCover

universe u

variable {F L V : Type u} [Field F] [Field L] [Algebra F L]
  [LinearOrder V] [Fintype V] [CharZero L] [IsAlgClosed L]

omit [Fintype V] [CharZero L] [IsAlgClosed L] in
theorem contraction_pencil_eq (a b : V → L) (c : L) :
    contraction (fun v => b v + c * a v) = contraction b + c • contraction a := by
  change contractionLinear (b + c • a) = _
  rw [map_add,map_smul]
  rfl

omit [Fintype V] [IsAlgClosed L] in
theorem forest_pencil_exactAt {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → F) (b : V → L) (D : Finset V) {m j : ℕ} (hm : MinRankOn G D m)
    (htr : ((D.card - m + j + 1 : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (b '' (D : Set V)))) :
    ∀ c : L, ExactAt (contraction b + c • contraction (fun v => algebraMap F L (a v)))
      (degreeSpace G D j) (degreeSpace G D (j+1)) := by
  intro c
  rw [← contraction_pencil_eq]
  intro w hw
  obtain ⟨hw,hz⟩ := mem_cycleSpace.mp hw
  apply forest_exact_of_trdeg (F := F) hG _ D hm _ hw hz
  by_contra! h
  have H := covector_pencil_trdeg_le a b (D : Set V) c
  have H' := H.trans (add_le_add_left h 1)
  exact (not_le_of_gt htr) (by exact_mod_cast H')

/-- If the first covector is exact in two adjacent degrees and the
second has sufficiently many independent coordinates, the induced
second contractions on the first kernel and image are exact. -/
theorem forest_second_exactAt_of_trdeg {G : SimpleGraph V} (hG : G.IsAcyclic)
    (a : V → F) (b : V → L) (D : Finset V) {m j : ℕ} (hm : MinRankOn G D m)
    (htr : ((D.card - m + j + 1 : ℕ) : Cardinal) <
        Algebra.trdeg F (IntermediateField.adjoin F (b '' (D : Set V))))
    (ha₀ : ExactAt (contraction (fun v => algebraMap F L (a v)))
      (degreeSpace G D j) (degreeSpace G D (j+1)))
    (ha₁ : ExactAt (contraction (fun v => algebraMap F L (a v)))
      (degreeSpace G D (j+1)) (degreeSpace G D (j+2))) :
    ExactAt (contraction b)
      (FirstKernel (contraction (fun v => algebraMap F L (a v))) (degreeSpace G D j))
      (FirstKernel (contraction (fun v => algebraMap F L (a v))) (degreeSpace G D (j+1))) ∧
    ExactAt (contraction b)
      (FirstImage (contraction (fun v => algebraMap F L (a v))) (degreeSpace G D (j+1)))
      (FirstImage (contraction (fun v => algebraMap F L (a v))) (degreeSpace G D (j+2))) := by
  let a' : V → L := fun v => algebraMap F L (a v)
  let a₁ := contraction a'
  let b₁ := contraction b
  letI : Module.Finite L (E L V) := Module.Finite.of_basis faceBasis
  let S := degreeSpace (K := L) G D j
  let T := degreeSpace (K := L) G D (j+1)
  let U := degreeSpace (K := L) G D (j+2)
  have antis (w : E L V) : a₁ (b₁ w) = -b₁ (a₁ w) :=
    DFunLike.congr_fun (contraction_anticomm b a') w
  have qexact {P Q W : Submodule L (E L V)} (h : ExactAt a₁ P Q) :
      QuotientExactAt b₁ (FirstKernel a₁ P) (FirstKernel a₁ Q) W (FirstImage a₁ Q) := by
    intro x hx _
    obtain ⟨z,hz,hzy⟩ := h x hx
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [map_zero,sub_zero]
    exact Submodule.mem_map.mpr ⟨z,hz,hzy⟩
  apply exactAt_kernel_image_of_pencil a₁ b₁ S T U
    (fun _ hw => contraction_mem_degreeSpace G D a' j hw) (fun _ hw => contraction_mem_degreeSpace G D a' (j+1) hw)
    (fun _ hw => contraction_mem_degreeSpace G D b j hw) (fun _ hw => contraction_mem_degreeSpace G D b (j+1) hw)
    (contraction_sq_eq_zero a') (contraction_sq_eq_zero b) antis (B := ⊥)
    (qexact ha₀) (qexact ha₁)
  exact forest_pencil_exactAt hG a b D hm htr

#print axioms forest_second_exactAt_of_trdeg

end HTTrees.Exterior
