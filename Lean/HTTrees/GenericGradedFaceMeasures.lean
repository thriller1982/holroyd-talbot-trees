module

public import HTTrees.GenericAmbientCounts
public import HTTrees.GenericOrderedTransport

@[expose] public section

namespace HTTrees.Exterior

open ExactCover PowerSeries ForestAnalytic
open scoped BigOperators PowerSeries

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)
local notation "Aₙ" => covectorGround (Fin n) 0

noncomputable def rationalGradedFaces (U : Submodule ℚ (E ℚ Vₙ)) : Finset (Finset ℕ) :=
  (pivots (lexWeight Vₙ) ((groundSpan U).map (genericExterior (K:=ℚ)).toLinearMap)).image
    (fun s => s.image Fin.val)

theorem rationalGradedFaces_shifted (U : Submodule ℚ (E ℚ Vₙ)) :
    ShiftedFaces (rationalGradedFaces U) := by
  classical
  intro t ht x y hy htY hx
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp htY
  let i : Fin n := ⟨x,hy.trans j.isLt⟩
  have hi : i∉s := fun h => hx (Finset.mem_image.mpr ⟨i,h,rfl⟩)
  have HI := generic_lexPivots_shifted U s hs (show i<j from hy) hj hi
  refine Finset.mem_image.mpr ⟨insert i (s.erase j),HI,?_⟩
  rw [Finset.image_insert]
  congr 1
  exact Finset.image_erase Fin.val_injective s j

private theorem generic_pivot_subset {U : Submodule ℚ (E ℚ Vₙ)}
    (hU : ∀ a u, u∈U → contraction a u∈U) {s t : Finset Vₙ}
    (hs : s∈pivots (lexWeight Vₙ) ((groundSpan U).map (genericExterior (K:=ℚ)).toLinearMap))
    (hst : t⊆s) :
    t∈pivots (lexWeight Vₙ) ((groundSpan U).map (genericExterior (K:=ℚ)).toLinearMap) := by
  classical
  by_cases e : t=s
  · exact e.symm ▸ hs
  · obtain ⟨x,hx,hxt⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hst,e⟩)
    exact generic_pivot_subset hU (generic_pivots_erase_closed hU hs x)
      (fun y hy => Finset.mem_erase.mpr ⟨fun h => hxt (h ▸ hy),hst hy⟩)
termination_by s.card
decreasing_by exact Finset.card_lt_card (Finset.erase_ssubset hx)

theorem rationalGradedFaces_downward (U : Submodule ℚ (E ℚ Vₙ))
    (hU : ∀ a u, u∈U → contraction a u∈U) :
    DownwardFaces (rationalGradedFaces U) := by
  classical
  intro u hu t ht
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
  let z := s.filter (fun x => x.val∈t)
  refine Finset.mem_image.mpr ⟨z,generic_pivot_subset hU hs (Finset.filter_subset _ _),?_⟩
  ext i
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hx).2
  · intro hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (ht hi)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hi⟩,rfl⟩

noncomputable def covectorGradedFaces (W : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ)) :
    Finset (Finset ℕ) :=
  (pivots (lexWeight Vₙ) (covectorImageTotal W 0)).image (fun s => s.image Fin.val)

theorem covectorGradedFaces_eq_rational
    (U : GradedContractionSystem ℚ Vₙ (E ℚ Vₙ)) (W : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (H : ∀ i, scalarGroundSpan (Q:=Lₙ) (U.piece i)=W.piece i) :
    covectorGradedFaces W = rationalGradedFaces (⨆ i, U.piece i) := by
  unfold covectorGradedFaces rationalGradedFaces
  rw [covector_rational_total_pivots U W H]

theorem covectorGradedFaces_extend (W : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (hc : ∀ a, W.contract a=contraction a)
    (hg : ∀ k x, x∈W.piece k → projectDegree Lₙ k x=x)
    {d : ℕ} (hd : d≤n) (H : W.HasDepth Aₙ Finset.univ d) : FacesExtendTo (covectorGradedFaces W) d := by
  intro t ht hr
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hr
  obtain ⟨x,hx,hxs⟩ := covector_depth_pivot_extend W hc hg hd H hs hr
  refine ⟨x.val,?_,?_⟩
  · intro hm
    obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp hm
    exact hx (Fin.val_injective hxy ▸ hy)
  · exact Finset.mem_image.mpr ⟨insert x s,hxs,Finset.image_insert _ _ _⟩

theorem covectorGradedFaces_rank_card (W : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (hc : ∀ a, W.contract a=contraction a)
    (hg : ∀ k x, x∈W.piece k → projectDegree Lₙ k x=x) (k : ℕ) :
    (shiftedRank (covectorGradedFaces W) k).card = Module.finrank Lₙ (W.piece k) := by
  classical
  unfold shiftedRank covectorGradedFaces
  let P := pivots (lexWeight Vₙ) (covectorImageTotal W 0)
  have E : ((P.image (fun s => s.image Fin.val)).filter (fun s => s.card=k)) =
      (P.filter (fun s => s.card=k)).image (fun s => s.image Fin.val) := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨v,hv,rfl⟩,hk⟩
      exact ⟨v,⟨hv,by simpa only [Finset.card_image_of_injective _ Fin.val_injective] using hk⟩,rfl⟩
    · rintro ⟨v,⟨hv,hk⟩,rfl⟩
      exact ⟨⟨v,hv,rfl⟩,by simpa only [Finset.card_image_of_injective _ Fin.val_injective] using hk⟩
  rw [E,Finset.card_image_of_injective _ (Finset.image_injective Fin.val_injective)]
  exact covector_total_pivots_degree_card W hc hg k

noncomputable def gradedDimensionSeries (W : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ)) : ℚ⟦X⟧ :=
  PowerSeries.mk fun k => Module.finrank Lₙ (W.piece k)

theorem covectorGradedFaces_series (W : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (hc : ∀ a, W.contract a=contraction a)
    (hg : ∀ k x, x∈W.piece k → projectDegree Lₙ k x=x) :
    shiftedFaceSeries (covectorGradedFaces W) = gradedDimensionSeries W := by
  ext k
  rw [coeff_shiftedFaceSeries,covectorGradedFaces_rank_card W hc hg,
    gradedDimensionSeries,coeff_mk]

theorem covectorGradedFaces_normalized (W : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (hc : ∀ a, W.contract a=contraction a)
    (hg : ∀ k x, x∈W.piece k → projectDegree Lₙ k x=x) (m : ℕ) :
    shiftedNormalized (covectorGradedFaces W) m =
      (1-X)^m * PowerSeries.substAlgHom (R:=ℚ) ((show HasSubst ratio from HasSubst.of_constantCoeff_zero' (by simp [ratio]))) (gradedDimensionSeries W) := by
  rw [← covectorGradedFaces_series W hc hg,shiftedNormalized,shiftedFaceSeries]
  simp only [map_sum,map_pow,substAlgHom_X]

#print axioms covectorGradedFaces_extend
#print axioms covectorGradedFaces_rank_card
#print axioms covectorGradedFaces_normalized

end HTTrees.Exterior
