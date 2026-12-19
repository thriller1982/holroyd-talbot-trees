module

public import HTTrees.TreeSecondStartDepth
public import HTTrees.ExteriorDimensionDefect

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover PowerSeries
open scoped PowerSeries


variable {n : ℕ}
local notation "Lₙ" => CovectorField (Fin n)

theorem ExteriorAmbient.kernelAgain_depth_of_exact {d : ℕ} (K : ExteriorAmbient n)
    (hd : d≤n) (hK : K.HasDepth d) (b : Fin n→ℚ)
    (ex : ∀ j<d, K.extended.Exact (fun x => algebraMap ℚ Lₙ (b x)) j) :
    (K.kernelAgain b).HasDepth (d-1) := by
  let L := CovectorField (Fin n)
  let A := (Finset.univ : Finset (Fin n))
  letI : Module.Finite L (E L (Fin n)) := Module.Finite.of_basis faceBasis
  let b₀ : Fin n→covectorGround (Fin n) 0 := fun x => algebraMap ℚ _ (b x)
  have bd : d≤A.card := by simpa [A] using hd
  have E : (fun x => algebraMap (covectorGround (Fin n) 0) L (b₀ x))=
      (fun x => algebraMap ℚ L (b x)) := by
    funext x
    exact (IsScalarTower.algebraMap_apply ℚ (covectorGround (Fin n) 0) L (b x)).symm
  have ex₀ : ∀ j<d, K.extended.Exact (fun x => algebraMap (covectorGround (Fin n) 0) L (b₀ x)) j := by
    rw [E]
    exact ex
  have H := K.extended.kernel_depth_of_fixed_exact A bd hK b₀ ex₀
  change (K.extended.kernel (fun x => algebraMap ℚ L (b x))).HasDepth
    (covectorGround (Fin n) 0) A (d-1)
  rwa [E] at H

/-- Degree-wise exactness on the first image follows from total
exactness by taking the correct homogeneous projection of a preimage. -/
theorem j7_exact_on_graded_image {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (a b : Fin n→ℚ)
    (ex : ExactOn (contraction (fun x => algebraMap ℚ Lₙ (b x)))
      ((forestSpan G D).map (contraction (fun x => algebraMap ℚ Lₙ (a x))))) (j : ℕ) :
    (ExteriorAmbient.forestImage G D a).extended.Exact (fun x => algebraMap ℚ Lₙ (b x)) j := by
  let a' : Fin n→Lₙ := fun x => algebraMap ℚ Lₙ (a x)
  let b' : Fin n→Lₙ := fun x => algebraMap ℚ Lₙ (b x)
  intro w hw
  change w∈CycleSpace (contraction b') ((degreeSpace G D (j+1)).map (contraction a')) at hw
  obtain ⟨hw,hwb⟩ := mem_cycleSpace.mp hw
  have WF : w∈(forestSpan G D).map (contraction a') :=
    Submodule.map_mono (degreeSpace_le_forestSpan G D (j+1)) hw
  obtain ⟨z,⟨u,hu,rfl⟩,hzw⟩ := ex w WF hwb
  refine ⟨contraction a' (projectDegree Lₙ (j+1+1) u),?_,?_⟩
  · exact Submodule.mem_map.mpr ⟨_,projectDegree_mem G D (j+1+1) hu,rfl⟩
  · change contraction b' (contraction a' (projectDegree Lₙ (j+1+1) u))=w
    rw [← projectDegree_contraction,← projectDegree_contraction,hzw,projectDegree_eq_self G D j]
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hw
    exact contraction_mem_degreeSpace G D a' j hx

theorem j7_exact_on_graded_kernel {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (a b : Fin n→ℚ)
    (ex : ExactOn (contraction (fun x => algebraMap ℚ Lₙ (b x)))
      (CycleSpace (contraction (fun x => algebraMap ℚ Lₙ (a x))) (forestSpan G D))) (j : ℕ) :
    (ExteriorAmbient.forestKernel G D a).extended.Exact (fun x => algebraMap ℚ Lₙ (b x)) j := by
  let a' : Fin n→Lₙ := fun x => algebraMap ℚ Lₙ (a x)
  let b' : Fin n→Lₙ := fun x => algebraMap ℚ Lₙ (b x)
  intro w hw
  change w∈CycleSpace (contraction b') (CycleSpace (contraction a') (degreeSpace G D j)) at hw
  obtain ⟨⟨hw,hwa⟩,hwb⟩ := mem_cycleSpace.mp hw
  obtain ⟨z,hz,hza,hzb⟩ := exact_at_degree_of_exact_second_forestSpan ex hw hwa hwb
  exact ⟨z,mem_cycleSpace.mpr ⟨hz,hza⟩,hzb⟩

#print axioms ExteriorAmbient.kernelAgain_depth_of_exact
#print axioms j7_exact_on_graded_image
#print axioms j7_exact_on_graded_kernel

end HTTrees.Exterior
