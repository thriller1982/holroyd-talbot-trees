module

public import HTTrees.SpectralForestWeights

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

theorem headDeletion_uniform {P : Finset (Finset ℕ)} {r : ℕ} (hP : ∀ A∈P,A.card=r) :
    ∀ A∈headDeletion P,A.card=r := by
  intro A hA
  simpa only [headLift,Finset.card_map] using hP _ (mem_headDeletion.mp hA)

theorem headLink_uniform {P : Finset (Finset ℕ)} {r : ℕ} (hP : ∀ A∈P,A.card=r+1) :
    ∀ A∈headLink P,A.card=r := by
  intro A hA
  have E := hP _ (mem_headLink.mp hA)
  rw [Finset.card_insert_of_notMem (zero_notMem_headLift A),headLift,Finset.card_map] at E
  omega

theorem headDeletion_mono {P Q : Finset (Finset ℕ)} (h : P⊆Q) :
    headDeletion P⊆headDeletion Q :=
  fun _ hA=>mem_headDeletion.mpr (h (mem_headDeletion.mp hA))

theorem headLink_le_headDeletion {P Q : Finset (Finset ℕ)} (hd : DownwardFaces Q) (h : P⊆Q) :
    headLink P⊆headDeletion Q := by
  intro S hS
  exact mem_headDeletion.mpr (hd _ (h (mem_headLink.mp hS)) (Finset.subset_insert _ _))

/-- The three actual projected families for G2, with exact sizes and
the wedge-induced cross-intersection conditions, prior to finite-slice projection. -/
theorem spectral_graph_families {G : SimpleGraph Vₙ} {s : ℕ} (hs : 0<s) (hn : 0<n)
    {B : Finset (Finset Vₙ)} (hB : UniformIndependent G (s+1) B) (hI : Intersecting B)
    (a : Vₙ→ℚ) (hd : DownwardFaces (spectralForestFamily G a)) :
    let U := faceSpan (K:=ℚ) B
    let X := U.map (contraction a)
    let W := CycleSpace (contraction a) U
    let P := headDeletion (spectralForestFamily G a)
    let A := headDeletion (rationalGradedFaces X)
    let H := headLink (rationalGradedFaces W)
    let J := headDeletion (rationalGradedFaces W)
    let γ : Vₙ→Lₙ := covectorMatrix n ⟨0,hn⟩
    let X' := (faceSpan (K:=Lₙ) B).map (contraction (fun x=>algebraMap ℚ Lₙ (a x)))
    A⊆P ∧ H⊆P ∧ J⊆P ∧ ShiftedFaces A ∧ ShiftedFaces H ∧ ShiftedFaces J ∧
      (∀ C∈A,C.card=s) ∧ (∀ C∈H,C.card=s) ∧ (∀ C∈J,C.card=s+1) ∧
      (∀ C∈A, ∀ T∈H, ¬Disjoint C T) ∧ (∀ C∈A,∀ T∈J,2 ≤ (C∩T).card) ∧
      A.card+Module.finrank Lₙ (X'.map (contraction γ))=Module.finrank ℚ X ∧
      H.card+J.card+Module.finrank ℚ X=B.card := by
  intro U X W P A H J γ X'
  let K := ExteriorAmbient.forestKernel G Finset.univ a
  obtain ⟨hX,hW,hcross⟩ := spectralGraph_subspaces hs hB hI a
  change X ≤ K.rational.piece s at hX
  change W ≤ K.rational.piece (s+1) at hW
  have hx : rationalGradedFaces X⊆spectralForestFamily G a := by
    rw [spectralForestFamily_eq_rational]
    exact rationalGradedFaces_mono (hX.trans (le_iSup K.rational.piece s))
  have hw : rationalGradedFaces W⊆spectralForestFamily G a := by
    rw [spectralForestFamily_eq_rational]
    exact rationalGradedFaces_mono (hW.trans (le_iSup K.rational.piece (s+1)))
  have xx := rationalGradedFaces_uniform s (fun x hx=>K.rationalGrade _ _ (hX hx))
  have ww := rationalGradedFaces_uniform (s+1) (fun x hx=>K.rationalGrade _ _ (hW hx))
  have ssX := rationalGradedFaces_shifted X
  have ssW := rationalGradedFaces_shifted W
  have cr := rationalGradedFaces_cross hcross
  refine ⟨headDeletion_mono hx,headLink_le_headDeletion hd hw,headDeletion_mono hw,
    headDeletion_shifted ssX,headLink_shifted ssW,headDeletion_shifted ssW,
    headDeletion_uniform xx,headLink_uniform ww,headDeletion_uniform ww,
    headDelete_link_cross cr,headDelete_two_cross ssW cr,?_,?_⟩
  · have G := headDeletion_headLink_count (rationalGradedFaces X)
    have E : scalarGroundSpan (Q:=Lₙ) X=X' := by
      change scalarGroundSpan (Q:=Lₙ) ((faceSpan (K:=ℚ) B).map (contraction a))=
        (faceSpan (K:=Lₙ) B).map (contraction (fun x=>algebraMap ℚ Lₙ (a x)))
      rw [← scalarGroundSpan_faceSpan (K:=ℚ) (L:=Lₙ) B]
      exact (scalarGroundSpan_map (L:=Lₙ) (contraction a)
        (contraction (fun x=>algebraMap ℚ Lₙ (a x)))
        (contraction_scalarEmbed (Q:=Lₙ) a) (faceSpan (K:=ℚ) B)).symm
    rw [rationalGradedFaces_head_rank X hn,E,rationalGradedFaces_card] at G
    exact G
  · have G := headDeletion_headLink_count (rationalGradedFaces W)
    rw [rationalGradedFaces_card] at G
    let : Module.Finite ℚ U := Module.Finite.of_basis (faceSpanBasis (L:=ℚ) B)
    have H₀ := finrank_map_cycle_add (contraction a) U
    have EU : Module.finrank ℚ U=B.card := by
      change Module.finrank ℚ (faceSpan (K:=ℚ) B)=B.card
      rw [Module.finrank_eq_card_basis (faceSpanBasis (L:=ℚ) B),Fintype.card_coe]
    change Module.finrank ℚ X+Module.finrank ℚ W=Module.finrank ℚ U at H₀
    change J.card+H.card=Module.finrank ℚ W at G
    omega

#print axioms spectral_graph_families
end HTTrees.Exterior
