module

public import HTTrees.ForestNormalizedDeletion
public import Mathlib.Data.Finset.Preimage

@[expose] public section

namespace HTTrees

variable {V W R : Type*} [DecidableEq V] [DecidableEq W] [CommSemiring R]
variable {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)

omit [DecidableEq V] [DecidableEq W] in
theorem independent_map_embedding (D : Finset V) :
    Independent H (D.map f.toEmbedding) ↔ Independent G D := by
  constructor
  · intro h a ha b hb hn he
    exact h (Finset.mem_map.mpr ⟨a,ha,rfl⟩) (Finset.mem_map.mpr ⟨b,hb,rfl⟩)
      (fun he' => hn (f.injective he')) (f.map_rel_iff.mpr he)
  · intro h a ha b hb hn he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp (show a ∈ D.map f.toEmbedding from ha)
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp (show b ∈ D.map f.toEmbedding from hb)
    exact h hu hv (fun e => hn (congrArg f e)) (f.map_rel_iff.mp he)

theorem maximalIn_map_embedding (D U : Finset V) :
    MaximalIn H (D.map f.toEmbedding) (U.map f.toEmbedding) ↔ MaximalIn G D U := by
  constructor
  · intro h
    refine ⟨Finset.map_subset_map.mp h.1,(independent_map_embedding f U).mp h.2.1,?_⟩
    intro x hx hn
    obtain ⟨y,hy,he⟩ := h.2.2 (f x) (Finset.mem_map.mpr ⟨x,hx,rfl⟩)
      (fun hm => hn ((Finset.mem_map' f.toEmbedding).mp hm))
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    exact ⟨z,hz,f.map_rel_iff.mp he⟩
  · intro h
    refine ⟨Finset.map_subset_map.mpr h.1,(independent_map_embedding f U).mpr h.2.1,?_⟩
    intro x hx hn
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨z,hz,he⟩ := h.2.2 y hy (fun hyp => hn (Finset.mem_map.mpr ⟨y,hyp,rfl⟩))
    exact ⟨f z,Finset.mem_map.mpr ⟨z,hz,rfl⟩,f.map_rel_iff.mpr he⟩

theorem independenceSeries_map_embedding (D : Finset V) (z : R) :
    independenceSeries H (D.map f.toEmbedding) z = independenceSeries G D z := by
  classical
  have he : independentFaces H (D.map f.toEmbedding) =
      (independentFaces G D).image (fun s => s.map f.toEmbedding) := by
    ext E
    rw [mem_independentFaces,Finset.mem_image]
    constructor
    · rintro ⟨hsub,hi⟩
      obtain ⟨U,hu,rfl⟩ := Finset.subset_map_iff.mp hsub
      exact ⟨U,mem_independentFaces.mpr ⟨hu,(independent_map_embedding f U).mp hi⟩,rfl⟩
    · rintro ⟨U,hu,rfl⟩
      obtain ⟨hsub,hi⟩ := mem_independentFaces.mp hu
      exact ⟨Finset.map_subset_map.mpr hsub,(independent_map_embedding f U).mpr hi⟩
  rw [independenceSeries,he,Finset.sum_image (fun _ _ _ _ hab => Finset.map_injective f.toEmbedding hab),
    independenceSeries]
  simp only [Finset.card_map]

namespace ForestAnalytic

theorem forestH_map_embedding (D : Finset V) (m : ℤ) :
    forestH H (D.map f.toEmbedding) m = forestH G D m := by
  rw [forestH,forestH,independenceSeries_map_embedding f D]

theorem admissible_map_embedding (D : Finset V) (m : ℤ) :
    IsAdmissible H (D.map f.toEmbedding) m ↔ IsAdmissible G D m := by
  constructor
  · intro h U hU
    have H := h _ ((maximalIn_map_embedding f D U).mpr hU)
    rwa [Finset.card_map] at H
  · intro h U hU
    obtain ⟨T,_,rfl⟩ := Finset.subset_map_iff.mp hU.1
    rw [Finset.card_map]
    exact h _ ((maximalIn_map_embedding f D T).mp hU)

include f in
theorem forestComparison_pullback (h : ForestCoefficientComparison H) :
    ForestCoefficientComparison G := by
  intro J D m hJD hJ hD
  have H' := h _ _ m (Finset.map_subset_map.mpr hJD) ((admissible_map_embedding f J m).mpr hJ)
    ((admissible_map_embedding f D m).mpr hD)
  simpa only [forestH_map_embedding f] using H'

#print axioms forestH_map_embedding
#print axioms admissible_map_embedding
#print axioms forestComparison_pullback

end ForestAnalytic
end HTTrees
