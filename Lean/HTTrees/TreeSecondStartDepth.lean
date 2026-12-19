module

public import HTTrees.TreeSecondStartCut
public import HTTrees.ExteriorSupportDepth

@[expose] public section

namespace HTTrees.ExactCover

open Cardinal Exterior

universe u

variable {F L V M : Type u} [Field F] [Field L] [Algebra F L]
  [DecidableEq V] [AddCommGroup M] [Module L M]

/-- Fixed exact directions cost a single depth unit. Independence of
the direction's coefficients is unnecessary: the pencil loses at
most one transcendence degree over the unchanged base field. -/
theorem GradedContractionSystem.kernel_depth_of_fixed_exact
    [IsAlgClosed L] [Module.Finite L M]
    (C : GradedContractionSystem L V M) (A : Finset V) {d : ℕ} (hd : d≤A.card)
    (hC : C.HasDepth F A d) (a : V → F)
    (ha : ∀ i<d, C.Exact (fun v => algebraMap F L (a v)) i) :
    (C.kernel (fun v => algebraMap F L (a v))).HasDepth F A (d-1) := by
  let a' : V → L := fun i => algebraMap F L (a i)
  intro b j hj ht
  change (C.kernel a').Exact b j
  apply C.kernel_exact_of_pencil a' b j (ha j (by omega)) (ha (j+1) (by omega))
  intro c
  apply hC (b+c • a') j (by omega)
  by_contra! h
  have H := covector_pencil_trdeg_le a b (A : Set V) c
  change Algebra.trdeg F (IntermediateField.adjoin F (b '' (A : Set V))) ≤
    Algebra.trdeg F (IntermediateField.adjoin F ((b+c • a') '' (A : Set V))) + 1 at H
  have he : ((A.card-d+j : ℕ) : Cardinal)+1=((A.card-(d-1)+j : ℕ) : Cardinal) := by
    exact_mod_cast (show A.card-d+j+1=A.card-(d-1)+j by omega)
  exact (not_le_of_gt ht) (H.trans ((add_le_add_left h 1).trans_eq he))

end HTTrees.ExactCover

namespace HTTrees.Exterior

open ExactCover

theorem ExteriorAmbient.forestKernel_depth_of_exact {n d : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic) {D : Finset (Fin n)} (hd : d≤n)
    (hm : MinRankOn G D d) (a : Fin n → ℚ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D)) :
    (ExteriorAmbient.forestKernel G D a).HasDepth (d-1) := by
  let L := CovectorField (Fin n)
  let A := (Finset.univ : Finset (Fin n))
  let C := forestGradedSystem (L:=L) G D
  let : Module.Finite L (E L (Fin n)) := Module.Finite.of_basis faceBasis
  change (C.kernel (fun x => algebraMap ℚ L (a x))).HasDepth (covectorGround (Fin n) 0) A (d-1)
  have bd : d≤A.card := by simpa [A] using hd
  have HH := ExteriorAmbient.forestWhole_depth hG hm
  change C.HasDepth (covectorGround (Fin n) 0) A d at HH
  let a₀ : Fin n → covectorGround (Fin n) 0 := fun x => algebraMap ℚ _ (a x)
  have cast (x : Fin n) : algebraMap (covectorGround (Fin n) 0) L (a₀ x)=algebraMap ℚ L (a x) := by
    exact IsScalarTower.algebraMap_apply ℚ (covectorGround (Fin n) 0) L (a x) |>.symm
  have ca : (fun x => algebraMap (covectorGround (Fin n) 0) L (a₀ x))=(fun x => algebraMap ℚ L (a x)) := funext cast
  have E : ∀ j<d, C.Exact (fun x => algebraMap (covectorGround (Fin n) 0) L (a₀ x)) j := by
    rw [ca]
    intro j _ w hw
    obtain ⟨hwD,hwz⟩ := mem_cycleSpace.mp hw
    exact exact_at_degree_of_exact_forestSpan exa hwD hwz
  simpa only [ca] using C.kernel_depth_of_fixed_exact A bd HH a₀ E

theorem ExteriorAmbient.forestBicycle_depth_of_exact {n d : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic) {D : Finset (Fin n)} (hd : d≤n)
    (hm : MinRankOn G D d) (a b : Fin n → ℚ)
    (exa : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D))
    (exb : ExactOn (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (b x)))
      (CycleSpace (contraction (fun x => algebraMap ℚ (CovectorField (Fin n)) (a x))) (forestSpan G D))) :
    ((ExteriorAmbient.forestKernel G D a).kernelAgain b).HasDepth (d-2) := by
  let L := CovectorField (Fin n)
  let A := (Finset.univ : Finset (Fin n))
  let C := covectorForestKernel G D a
  let : Module.Finite L (E L (Fin n)) := Module.Finite.of_basis faceBasis
  rw [← show d-1-1=d-2 by omega]
  change (C.kernel (fun x => algebraMap ℚ L (b x))).HasDepth (covectorGround (Fin n) 0) A (d-1-1)
  have bd : d-1≤A.card := by simp [A]; omega
  have HH := ExteriorAmbient.forestKernel_depth_of_exact hG hd hm a exa
  change C.HasDepth (covectorGround (Fin n) 0) A (d-1) at HH
  let b₀ : Fin n → covectorGround (Fin n) 0 := fun x => algebraMap ℚ _ (b x)
  have cast (x : Fin n) : algebraMap (covectorGround (Fin n) 0) L (b₀ x)=algebraMap ℚ L (b x) := by
    exact IsScalarTower.algebraMap_apply ℚ (covectorGround (Fin n) 0) L (b x) |>.symm
  have cb : (fun x => algebraMap (covectorGround (Fin n) 0) L (b₀ x))=(fun x => algebraMap ℚ L (b x)) := funext cast
  have E : ∀ j<d-1, C.Exact (fun x => algebraMap (covectorGround (Fin n) 0) L (b₀ x)) j := by
    rw [cb]
    intro j _ w hw
    obtain ⟨hwad,hwz⟩ := mem_cycleSpace.mp hw
    obtain ⟨hwD,hwaz⟩ := mem_cycleSpace.mp hwad
    obtain ⟨z,hz,hza,hzb⟩ := exact_at_degree_of_exact_second_forestSpan exb hwD hwaz hwz
    exact ⟨z,mem_cycleSpace.mpr ⟨hz,hza⟩,hzb⟩
  have W := C.kernel_depth_of_fixed_exact A bd HH b₀ E
  change (C.kernel (fun x => algebraMap (covectorGround (Fin n) 0) L (b₀ x))).HasDepth
    (covectorGround (Fin n) 0) A (d-1-1) at W
  rw [cb] at W
  exact W

#print axioms GradedContractionSystem.kernel_depth_of_fixed_exact
#print axioms ExteriorAmbient.forestBicycle_depth_of_exact

end HTTrees.Exterior
