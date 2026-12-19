module

public import HTTrees.ColexRelativeSegment

@[expose] public section

namespace HTTrees

open Finset Finset.Colex

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

def colexFamilyMap (e : α ↪o β) (P : Finset (Finset α)) : Finset (Finset β) :=
  P.map ⟨fun S => S.map e.toEmbedding,Finset.map_injective _⟩

theorem mem_colexFamilyMap {e : α ↪o β} {P : Finset (Finset α)} {s : Finset β} :
    s∈colexFamilyMap e P ↔ ∃ t∈P,t.map e.toEmbedding=s := Finset.mem_map

@[simp] theorem colexFamilyMap_card (e : α ↪o β) (P : Finset (Finset α)) :
    (colexFamilyMap e P).card=P.card := Finset.card_map _

theorem colexFamilyMap_subset {e : α ↪o β} {P Q : Finset (Finset α)} :
    colexFamilyMap e P⊆colexFamilyMap e Q ↔ P⊆Q := Finset.map_subset_map

theorem colexFamilyMap_shadow (e : α ↪o β) (P : Finset (Finset α)) :
    shadow (colexFamilyMap e P)=colexFamilyMap e (shadow P) := by
  ext s
  rw [mem_shadow_iff_exists_mem_card_add_one,mem_colexFamilyMap]
  constructor
  · intro h
    obtain ⟨t,ht,hs,hc⟩ := h
    obtain ⟨u,hu,rfl⟩ := mem_colexFamilyMap.mp ht
    obtain ⟨v,hv,rfl⟩ := Finset.subset_map_iff.mp hs
    simp only [Finset.card_map] at hc
    exact ⟨v,mem_shadow_iff_exists_mem_card_add_one.mpr ⟨u,hu,hv,hc⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨t,ht,hsub,hc⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hx
    exact ⟨t.map e.toEmbedding,mem_colexFamilyMap.mpr ⟨t,ht,rfl⟩,
      Finset.map_subset_map.mpr hsub,by simpa only [Finset.card_map] using hc⟩

theorem colexFamilyMap_powersetCard (e : α ↪o β) (D : Finset α) (r : ℕ) :
    colexFamilyMap e (D.powersetCard r)=(D.map e.toEmbedding).powersetCard r := by
  ext t
  rw [mem_colexFamilyMap,Finset.mem_powersetCard]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hsub,hc⟩ := Finset.mem_powersetCard.mp hx
    exact ⟨Finset.map_subset_map.mpr hsub,by simpa only [Finset.card_map] using hc⟩
  · rintro ⟨hsub,hc⟩
    obtain ⟨x,hx,rfl⟩ := Finset.subset_map_iff.mp hsub
    exact ⟨x,Finset.mem_powersetCard.mpr ⟨hx,by simpa only [Finset.card_map] using hc⟩,rfl⟩

theorem colexFamilyMap_eligibleSets (e : α ↪o β) (D B : Finset α) (r : ℕ) :
    colexFamilyMap e (eligibleSets D B r)=eligibleSets (D.map e.toEmbedding) (B.map e.toEmbedding) r := by
  ext t
  rw [mem_colexFamilyMap]
  conv_rhs => rw [eligibleSets,Finset.mem_filter]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hsub,hB⟩ := Finset.mem_filter.mp hx
    have H : x.map e.toEmbedding ∈ colexFamilyMap e (D.powersetCard r) := mem_colexFamilyMap.mpr ⟨x,hsub,rfl⟩
    rw [colexFamilyMap_powersetCard] at H
    exact ⟨H,by rw [← Finset.map_inter]; exact hB.map⟩
  · rintro ⟨hx,hy⟩
    rw [← colexFamilyMap_powersetCard] at hx
    obtain ⟨x,hx₀,rfl⟩ := mem_colexFamilyMap.mp hx
    rw [← Finset.map_inter] at hy
    exact ⟨x,Finset.mem_filter.mpr ⟨hx₀,Finset.map_nonempty.mp hy⟩,rfl⟩

theorem colex_le_map_iff (e : α ↪o β) (s t : Finset α) :
    toColex (s.map e.toEmbedding)≤toColex (t.map e.toEmbedding) ↔ toColex s≤toColex t := by
  rw [Finset.map_eq_image,Finset.map_eq_image]
  change (toColex (s.image e)≤toColex (t.image e)) ↔ _
  exact Finset.Colex.toColex_image_le_toColex_image e.strictMono

theorem colexFamilyMap_relativeInitial (e : α ↪o β) (D P : Finset (Finset α)) :
    ColexRelativeInitial (colexFamilyMap e D) (colexFamilyMap e P) ↔ ColexRelativeInitial D P := by
  constructor
  · intro ⟨h,h'⟩
    refine ⟨colexFamilyMap_subset.mp h,?_⟩
    intro x hx y hy hxy
    have H := h' _ (mem_colexFamilyMap.mpr ⟨x,hx,rfl⟩) _ (mem_colexFamilyMap.mpr ⟨y,hy,rfl⟩)
      ((colex_le_map_iff e y x).mpr hxy)
    obtain ⟨z,hz,hzy⟩ := mem_colexFamilyMap.mp H
    exact (Finset.map_injective e.toEmbedding hzy) ▸ hz
  · intro ⟨h,h'⟩
    refine ⟨colexFamilyMap_subset.mpr h,?_⟩
    intro x hx y hy hxy
    obtain ⟨x',hx',rfl⟩ := mem_colexFamilyMap.mp hx
    obtain ⟨y',hy',rfl⟩ := mem_colexFamilyMap.mp hy
    exact mem_colexFamilyMap.mpr ⟨y',h' _ hx' _ hy' ((colex_le_map_iff e _ _).mp hxy),rfl⟩

#print axioms colexFamilyMap_relativeInitial
#print axioms colexFamilyMap_shadow

end HTTrees
