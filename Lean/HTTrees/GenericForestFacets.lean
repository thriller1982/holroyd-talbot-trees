module

public import HTTrees.GenericDepthFacet
public import HTTrees.ExteriorTrdeg
public import HTTrees.ForestRelativeDepth

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V L : Type*} [Field L] [CharZero L] [LinearOrder V]

noncomputable def forestGradedSystem (G : SimpleGraph V) (D : Finset V) :
    GradedContractionSystem L V (E L V) where
  piece := degreeSpace G D
  contract := contractionLinear
  prev a k _ h := contraction_mem_degreeSpace G D a k h
  zero a _ h := contraction_degree_zero G D a h
  sq := contraction_sq_eq_zero
  anti a b u := DFunLike.congr_fun (contraction_anticomm b a) u

theorem iSup_degreeSpace_eq_forestSpan (G : SimpleGraph V) (D : Finset V) :
    (⨆ k : ℕ, degreeSpace (K:=L) G D k)=forestSpan G D := by
  apply le_antisymm
  · exact iSup_le (fun _ => degreeSpace_le_forestSpan _ _ _)
  · apply Submodule.span_le.mpr
    rintro u ⟨s,hs,rfl⟩
    exact le_iSup (fun k => degreeSpace (K:=L) G D k) s.card
      (basis_mem_faceSpan (mem_degreeFaces.mpr
        ⟨(mem_independentFaces.mp hs).1,(mem_independentFaces.mp hs).2,rfl⟩))

variable {K : Type*} [Field K] [Algebra K L]

omit [CharZero L] in
theorem scalarGroundSpan_faceSpan (F : Finset (Finset V)) :
    scalarGroundSpan (Q:=L) (faceSpan (K:=K) F)=faceSpan F := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro u ⟨x,hx,rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s,hs,rfl⟩ := hx
      rw [exteriorScalarEmbed_basis]
      exact basis_mem_faceSpan hs
    | zero => simp
    | add z y _ _ hz hy => exact map_add (exteriorScalarEmbed (Q:=L)) z y ▸ Submodule.add_mem _ hz hy
    | smul a z _ hz => exact map_smulₛₗ (exteriorScalarEmbed (Q:=L)) a z ▸ Submodule.smul_mem _ _ hz
  · apply Submodule.span_le.mpr
    rintro u ⟨s,hs,rfl⟩
    exact Submodule.subset_span ⟨faceBasis s,basis_mem_faceSpan hs,exteriorScalarEmbed_basis s⟩

omit [Algebra K L] [CharZero L] in
theorem groundSpan_faceSpan (F : Finset (Finset V)) :
    groundSpan (faceSpan (K:=K) F)=faceSpan F := by
  have E (u : E K V) : embedGroundExterior u = exteriorScalarEmbed (Q:=MatrixFunction K V) u := by
    apply (faceBasis (K:=MatrixFunction K V) (V:=V)).repr.injective
    ext s
    exact (faceCoeff_embedGroundExterior u s).trans (faceCoeff_exteriorScalarEmbed u s).symm
  simpa only [groundSpan,scalarGroundSpan,E] using scalarGroundSpan_faceSpan
    (K:=K) (L:=MatrixFunction K V) F

section ActualForest

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Mₙ" => MatrixFunction ℚ (Fin n)
local notation "Cₙ" => CovectorField (Fin n)

noncomputable local instance : Algebra Mₙ Cₙ :=
  matrixFunctionToCovector.toAlgebra

/-- The generic rational initial family of a finite forest has no
facets below the forest's minimum maximal-independent-set size. -/
theorem generic_forest_pivot_extend {G : SimpleGraph Vₙ} (hG : G.IsAcyclic)
    (D : Finset Vₙ) {d : ℕ} (hm : MinRankOn G D d) {s : Finset Vₙ}
    (hs : s∈pivots (lexWeight Vₙ) ((groundSpan (forestSpan (L:=ℚ) G D)).map (genericExterior (K:=ℚ)).toLinearMap))
    (hr : s.card<d) :
    ∃ x∉s, insert x s∈pivots (lexWeight Vₙ) ((groundSpan (forestSpan (L:=ℚ) G D)).map (genericExterior (K:=ℚ)).toLinearMap) := by
  let C := forestGradedSystem (L:=Cₙ) G D
  have hd : d≤n := by
    obtain ⟨B,hB⟩ := exists_maximalIn G D
    exact (hm B hB).trans ((Finset.card_le_card hB.1).trans (by simpa using Finset.card_le_univ D))
  have Hdep : C.HasDepth (covectorGround Vₙ 0) Finset.univ d := by
    intro b j hj ht
    intro w hw
    obtain ⟨hwD,hwz⟩ := mem_cycleSpace.mp hw
    have H := covector_trdeg_le (F:=covectorGround Vₙ 0) b (Finset.univ : Finset Vₙ)
    have Hn : (Finset.univ : Finset Vₙ).card-d+j <
        (Finset.univ : Finset Vₙ).card-(zeroVertices b Finset.univ).card := by
      exact_mod_cast ht.trans_le H
    have HE := Finset.card_le_card (zeroVertices_mono b (Finset.subset_univ D))
    exact forest_exact_lt_add_zeros hG b D hm (by omega) hwD hwz
  have E : covectorImageTotal C 0 =
      (forestSpan (L:=Cₙ) G D).map (matrixExterior (covectorMatrix n)).toLinearMap := by
    rw [covectorImageTotal,← Submodule.map_iSup]
    exact congrArg (Submodule.map (matrixExterior (covectorMatrix n)).toLinearMap) (iSup_degreeSpace_eq_forestSpan G D)
  have EP : pivots (lexWeight Vₙ) (covectorImageTotal C 0)=
      pivots (lexWeight Vₙ) ((groundSpan (forestSpan (L:=ℚ) G D)).map (genericExterior (K:=ℚ)).toLinearMap) := by
    rw [E,forestSpan,forestSpan,groundSpan_faceSpan]
    rw [← covector_matrix_pivots (faceSpan (K:=Mₙ) (independentFaces G D)),scalarGroundSpan_faceSpan]
  rw [← EP] at hs ⊢
  exact covector_depth_pivot_extend C (fun _ => rfl) (fun k x h => projectDegree_eq_self G D k h)
    hd Hdep hs hr

end ActualForest

#print axioms generic_forest_pivot_extend

end HTTrees.Exterior
