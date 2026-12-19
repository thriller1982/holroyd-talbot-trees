module

public import HTTrees.GenericForestIntervals
public import HTTrees.GenericDimension
public import HTTrees.MatrixDegreeTransport
public import HTTrees.ShiftedPrefixSeries
public import HTTrees.ShiftedQuotaWeights

@[expose] public section

namespace HTTrees.Exterior

open PowerSeries ForestAnalytic
open scoped PowerSeries

variable {n : ℕ}

local notation "Qₙ" => MatrixFunction ℚ (Fin n)

private noncomputable def initial (U : Submodule ℚ (E ℚ (Fin n))) : Finset (Finset (Fin n)) :=
  pivots (lexWeight (Fin n)) ((groundSpan U).map (genericExterior (K:=ℚ)).toLinearMap)

private theorem subset_mem_initial {U : Submodule ℚ (E ℚ (Fin n))}
    (hU : ∀ a u, u ∈ U → contraction a u ∈ U)
    {s t : Finset (Fin n)} (hs : s ∈ initial U) (hts : t ⊆ s) : t ∈ initial U := by
  by_cases e : t=s
  · exact e.symm ▸ hs
  · classical
    obtain ⟨x,hx,hxt⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hts,e⟩)
    exact subset_mem_initial hU (generic_pivots_erase_closed hU hs x)
      (fun y hy => Finset.mem_erase.mpr ⟨fun h => hxt (h ▸ hy),hts hy⟩)
termination_by s.card
decreasing_by exact Finset.card_lt_card (Finset.erase_ssubset hx)

theorem genericForestFaceFamily_downward (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :
    DownwardFaces (genericForestFaceFamily G D) := by
  classical
  intro u hu t ht
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
  let z := s.filter (fun x => x.val ∈ t)
  refine Finset.mem_image.mpr ⟨z,subset_mem_initial (fun a _ h =>
    contraction_mem_forest_span G D a h) hs (Finset.filter_subset _ _),?_⟩
  ext i
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hx).2
  · intro hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (ht hi)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hi⟩,rfl⟩

private theorem projectDegree_generic (k : ℕ) (u : E Qₙ (Fin n)) :
    projectDegree Qₙ k (genericExterior (K:=ℚ) u) =
      genericExterior (K:=ℚ) (projectDegree Qₙ k u) :=
  projectDegree_matrixExterior (fun i j => matrixEntry ℚ i j) k u

private theorem initial_degree_eq (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (k : ℕ) :
    (initial (forestSpan (L:=ℚ) G D)).filter (fun s => s.card=k) =
      initial (degreeSpace (K:=ℚ) G D k) := by
  classical
  unfold initial
  have E₁ : groundSpan (forestSpan (L:=ℚ) G D) = forestSpan (L:=Qₙ) G D :=
    groundSpan_faceSpan _
  have E₂ : groundSpan (degreeSpace (K:=ℚ) G D k) = degreeSpace (K:=Qₙ) G D k :=
    groundSpan_faceSpan _
  rw [E₁,E₂]
  ext s
  rw [Finset.mem_filter,mem_pivots,mem_pivots]
  constructor
  · rintro ⟨⟨w,⟨v,hv,rfl⟩,hw⟩,hk⟩
    refine ⟨_,⟨_,projectDegree_mem G D k hv,rfl⟩,?_⟩
    have H := strictLead_projectDegree hw
    change StrictLead _ (projectDegree Qₙ s.card (genericExterior (K:=ℚ) v)) s at H
    rw [hk,projectDegree_generic] at H
    exact H
  · rintro ⟨w,⟨v,hv,rfl⟩,hw⟩
    refine ⟨⟨_,⟨_,degreeSpace_le_forestSpan G D k hv,rfl⟩,hw⟩,?_⟩
    have H := projectDegree_eq_self G D k hv
    have EE : projectDegree Qₙ k (genericExterior (K:=ℚ) v) =
        genericExterior (K:=ℚ) v := by rw [projectDegree_generic,H]
    by_contra hn
    have h := congrArg (fun x => faceCoeff x s) EE
    rw [faceCoeff_projectDegree,ite_eq_right hn] at h
    exact hw.1 h.symm

theorem genericForestFaceFamily_rank_card (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (k : ℕ) : (shiftedRank (genericForestFaceFamily G D) k).card = (degreeFaces G D k).card := by
  classical
  unfold shiftedRank genericForestFaceFamily
  change (((initial (forestSpan (L:=ℚ) G D)).image (fun s => s.image Fin.val)).filter
    (fun s => s.card=k)).card = _
  have E : (((initial (forestSpan (L:=ℚ) G D)).image (fun s => s.image Fin.val)).filter
    (fun s => s.card=k)) =
      (((initial (forestSpan (L:=ℚ) G D)).filter (fun s => s.card=k)).image
        (fun s => s.image Fin.val)) := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,hk⟩
      exact ⟨v,⟨hv,by simpa only [Finset.card_image_of_injective _ Fin.val_injective] using hk⟩,rfl⟩
    · rintro ⟨v,⟨hv,hk⟩,rfl⟩
      exact ⟨⟨v,hv,rfl⟩,by simpa only [Finset.card_image_of_injective _ Fin.val_injective] using hk⟩
  rw [E,Finset.card_image_of_injective _ (Finset.image_injective Fin.val_injective),
    initial_degree_eq,initial,generic_pivot_dimension,finrank_degreeSpace]

theorem genericForestFaceFamily_series (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :
    shiftedFaceSeries (genericForestFaceFamily G D) = independenceSeries G D (X : ℚ⟦X⟧) := by
  ext k
  classical
  rw [coeff_shiftedFaceSeries,genericForestFaceFamily_rank_card]
  unfold independenceSeries
  simp only [map_sum, coeff_X_pow, degreeFaces, Finset.card_filter, eq_comm (a := k)]
  push_cast
  rfl

theorem genericForestFaceFamily_normalized (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (m : ℕ) : shiftedNormalized (genericForestFaceFamily G D) m = forestH G D m := by
  have H : HasSubst ratio := HasSubst.of_constantCoeff_zero' (by simp [ratio])
  let f : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := substAlgHom H
  have E := congrArg f (genericForestFaceFamily_series G D)
  simp only [f,shiftedFaceSeries,independenceSeries,map_sum,map_pow,substAlgHom_X] at E
  rw [shiftedNormalized,forestH,scaleAt_nat,independenceSeries,E]

theorem genericForestFaceFamily_pattern_count {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (D : Finset (Fin n)) {k b q : ℕ} (hm : MinRankOn G D (k+b))
    {S : Finset ℕ} (hS : S ⊆ Finset.range q) (hk : S.card ≤ k) (hb : q-S.card ≤ b) :
    ((shiftedPattern (genericForestFaceFamily G D) q k S).card : ℚ) =
      quotaWeight (forestH G D (↑(k+b) : ℤ)) (k-S.card) (b-(q-S.card)) := by
  rw [← genericForestFaceFamily_normalized]
  exact shiftedPattern_count_quotaWeight (genericForestFaceFamily_downward G D)
    (genericForestFaceFamily_shifted G D) (genericForestFaceFamily_extend hG D hm) hS hk hb

#print axioms genericForestFaceFamily_downward
#print axioms genericForestFaceFamily_rank_card
#print axioms genericForestFaceFamily_series
#print axioms genericForestFaceFamily_pattern_count

end HTTrees.Exterior
