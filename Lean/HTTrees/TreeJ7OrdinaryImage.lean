module

public import HTTrees.TreeJ7Normalization
public import HTTrees.TreeJ7SecondAmbient
public import HTTrees.TreeJ2ExactAmbient

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic ExactCover

/-- On an ordinary link the first image agrees with the first kernel.
A second exact direction leaves the ambient with two lost depth units
and the forest numerator at the original depth. -/
theorem j7_ordinary_image_ambient {n d : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {D : Finset (Fin n)} (hd : d≤n) (hm : MinRankOn G D d) (a b : Fin n→ℚ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D))
    (exb : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (b x)))
      (CycleSpace (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D))) :
    let A := (ExteriorAmbient.forestImage G D a).kernelAgain b
    A.HasDepth (d-2) ∧ ∀ m, A.normalization m=forestH G D ((m+2:ℕ):ℤ) := by
  let L := CovectorField (Fin n)
  let a' : Fin n→L := fun x => algebraMap ℚ L (a x)
  let b' : Fin n→L := fun x => algebraMap ℚ L (b x)
  have he : (forestSpan G D).map (contraction a')=CycleSpace (contraction a') (forestSpan G D) := by
    apply le_antisymm
    · exact image_le_kernel (forestSpan_stable G D a') (contraction_sq_eq_zero a')
    · intro w hw
      obtain ⟨hF,h0⟩ := mem_cycleSpace.mp hw
      exact Submodule.mem_map.mpr (exa w hF h0)
  have exb' : ExactOn (contraction b') ((forestSpan G D).map (contraction a')) := by rwa [he]
  have E := j7_exact_on_graded_image a b exb'
  have H := ExteriorAmbient.forestImage_depth_of_exact hG hm hd a exa
  have K := ExteriorAmbient.kernelAgain_depth_of_exact _ (by omega) H b (fun j _=>E j)
  rw [show d-1-1=d-2 by omega] at K
  refine ⟨K,?_⟩
  intro m
  rw [ExteriorAmbient.normalization_kernelAgain_of_exact _ _ E,ExteriorAmbient.forestImage_normalization_of_exact _ _ _ _ exa]

#print axioms j7_ordinary_image_ambient

end HTTrees.Exterior
