module

public import HTTrees.GenericForestFacets
public import HTTrees.GenericContraction
public import HTTrees.IntervalFaces

@[expose] public section

namespace HTTrees.Exterior

variable {n : ℕ}

noncomputable def genericForestFaceFamily (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :
    Finset (Finset ℕ) :=
  (pivots (lexWeight (Fin n)) ((groundSpan (forestSpan (L:=ℚ) G D)).map
    (genericExterior (K:=ℚ)).toLinearMap)).image (fun s => s.image Fin.val)

theorem genericForestFaceFamily_extend {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (D : Finset (Fin n)) {d : ℕ} (hm : MinRankOn G D d) :
    FacesExtendTo (genericForestFaceFamily G D) d := by
  intro t ht hr
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
  rw [Finset.card_image_of_injective _ Fin.val_injective] at hr
  obtain ⟨x,hx,hxs⟩ := generic_forest_pivot_extend hG D hm hs hr
  refine ⟨x.val,?_,?_⟩
  · intro hm
    obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp hm
    exact hx (Fin.val_injective hxy ▸ hy)
  · exact Finset.mem_image.mpr ⟨insert x s,hxs,Finset.image_insert _ _ _⟩

theorem genericForestFaceFamily_shifted (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :
    ShiftedFaces (genericForestFaceFamily G D) := by
  classical
  intro t ht x y hy htY hx
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp htY
  let i : Fin n := ⟨x,hy.trans j.isLt⟩
  have hi : i∉s := fun h => hx (Finset.mem_image.mpr ⟨i,h,rfl⟩)
  have HI := generic_lexPivots_shifted (forestSpan (L:=ℚ) G D) s hs (show i<j from hy) hj hi
  refine Finset.mem_image.mpr ⟨insert i (s.erase j),HI,?_⟩
  rw [Finset.image_insert]
  congr 1
  exact Finset.image_erase Fin.val_injective s j

#print axioms genericForestFaceFamily_extend
#print axioms genericForestFaceFamily_shifted

end HTTrees.Exterior
