module

public import HTTrees.SpectralGenericHead
public import HTTrees.TreeSecondStartDepth
public import HTTrees.TreeSmallPostorderWeights

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

noncomputable def spectralForestFamily (G : SimpleGraph Vₙ) (a : Vₙ→ℚ) : Finset (Finset ℕ) :=
  covectorGradedFaces (ExteriorAmbient.forestKernel G Finset.univ a).extended

theorem spectralForestFamily_eq_rational (G : SimpleGraph Vₙ) (a : Vₙ→ℚ) :
    spectralForestFamily G a =
      rationalGradedFaces (⨆ i, (rationalForestKernel G Finset.univ a).piece i) := by
  let K := ExteriorAmbient.forestKernel G Finset.univ a
  exact covectorGradedFaces_eq_rational K.rational K.extended K.scalar

theorem spectralForest_deletion_ambient {G : SimpleGraph Vₙ} (hG : G.IsAcyclic)
    {r : ℕ} (hm : MinRankOn G Finset.univ (2*r)) (hn : 2*r  ≤  n) (a : Vₙ→ℚ)
    (exa : ExactOn (contraction (fun x=>algebraMap ℚ Lₙ (a x))) (forestSpan G Finset.univ)) :
    let M := spectralForestFamily G a
    let P := headDeletion M
    DownwardFaces P ∧ ShiftedFaces P ∧ FacesExtendTo P (2*r-2) ∧
      ∀ j, j+1  ≤  2*r-1 →
        coeff j (shiftedNormalized P (2*r-2))=coeff j (forestH G Finset.univ ((2*r:ℕ):ℤ)) := by
  intro M P
  let K := ExteriorAmbient.forestKernel G Finset.univ a
  have E : M=rationalGradedFaces (⨆ i, K.rational.piece i) :=
    covectorGradedFaces_eq_rational K.rational K.extended K.scalar
  have HD : DownwardFaces M := by
    rw [E]
    exact rationalGradedFaces_downward _ (graded_total_stable_contraction _ K.rationalContract)
  have HS : ShiftedFaces M := by rw [E]; exact rationalGradedFaces_shifted _
  have HE : FacesExtendTo M (2*r-1) := covectorGradedFaces_extend _
    K.extendedContract K.extendedGrade (by omega)
    (ExteriorAmbient.forestKernel_depth_of_exact hG hn hm a exa)
  refine ⟨headDeletion_downward HD,headDeletion_shifted HS,?_,?_⟩
  · have H := headDeletion_extends HD HS HE
    simpa only [Nat.sub_sub] using H
  · intro j hj
    have H := headDeletion_normalized_coeff HD HS HE hj
    rw [Nat.sub_sub] at H
    rw [show (1+1:ℕ)=2 by decide] at H
    change coeff j (shiftedNormalized P (2*r-2)) = coeff j (K.normalization (2*r-1)) at H
    rw [H]
    have R := ExteriorAmbient.forestKernel_normalization_coeff_of_exact G Finset.univ a (2*r-1) j
      (fun i _ w hw=>exact_at_degree_of_exact_forestSpan exa (mem_cycleSpace.mp hw).1 (mem_cycleSpace.mp hw).2)
    have hR : 0<r := by omega
    simpa only [K,show 2*r-1+1=2*r by omega] using R

theorem spectralGraph_subspaces {G : SimpleGraph Vₙ} {r : ℕ} (hr : 0<r)
    {B : Finset (Finset Vₙ)} (hB : UniformIndependent G (r+1) B) (hI : Intersecting B) (a : Vₙ→ℚ) :
    let U := faceSpan (K:=ℚ) B
    let X := U.map (contraction a)
    let W := CycleSpace (contraction a) U
    X ≤ (rationalForestKernel G Finset.univ a).piece r ∧
      W ≤ (rationalForestKernel G Finset.univ a).piece (r+1) ∧
      WedgeZero X W := by
  intro U X W
  have hU : U ≤ degreeSpace G Finset.univ (r+1) := by
    apply Submodule.span_le.mpr
    rintro u ⟨b,hb,rfl⟩
    apply Submodule.subset_span
    exact ⟨b,mem_degreeFaces.mpr ⟨Finset.subset_univ _,(hB b hb).2,(hB b hb).1⟩,rfl⟩
  have hX : X ≤ degreeSpace G Finset.univ r := (Submodule.map_mono hU).trans
    (contraction_map_degree_le G Finset.univ a r)
  constructor
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hz
    exact mem_cycleSpace.mpr ⟨hX hz,contraction_sq_eq_zero a u⟩
  constructor
  · intro z hz
    obtain ⟨hzu,hzc⟩ := mem_cycleSpace.mp hz
    exact mem_cycleSpace.mpr ⟨hU hzu,hzc⟩
  · have hw := faceSpan_wedgeZero_of_intersecting (L:=ℚ) B (by omega : 0<r+1)
      (fun b hb=>(hB b hb).1) hI
    exact wedgeZero_contraction_left (homogeneous_mono (degreeSpace_homogeneous G _ _) hU) hw a

theorem finrank_map_cycle_add {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (d : M→ₗ[K] M) (U : Submodule K M) [Module.Finite K U] :
    Module.finrank K (U.map d)+Module.finrank K (CycleSpace d U)=Module.finrank K U := by
  let f := d.domRestrict U
  have E : LinearMap.ker f = (CycleSpace d U).comap U.subtype := by
    ext x
    simp [f,mem_cycleSpace]
  have H := f.finrank_range_add_finrank_ker
  rw [E, (Submodule.comapSubtypeEquivOfLe (p:=CycleSpace d U) (q:=U) inf_le_left).finrank_eq,
    LinearMap.range_domRestrict] at H
  exact H

#print axioms spectralForest_deletion_ambient
#print axioms spectralGraph_subspaces
end HTTrees.Exterior
