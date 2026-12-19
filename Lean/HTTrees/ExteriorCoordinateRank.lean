module

public import HTTrees.ExteriorGradeProjection
public import HTTrees.ExteriorProjection

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [LinearOrder V]

noncomputable def deletedFamily (F : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  (F.filter (v ∈ ·)).image (fun s => s.erase v)

theorem coordinate_map_faceSpan (F : Finset (Finset V)) (v : V) :
    (faceSpan (K := L) F).map (coordinate L v) = faceSpan (deletedFamily F v) := by
  classical
  apply le_antisymm
  · rw [faceSpan, Submodule.map_span, ← Set.image_comp]
    apply Submodule.span_le.mpr
    rintro w ⟨s,hs,rfl⟩
    change coordinate L v (faceBasis s) ∈ faceSpan (deletedFamily F v)
    rw [coordinate_basis]
    split
    · rename_i h
      exact Submodule.smul_mem _ _ (basis_mem_faceSpan (Finset.mem_image.mpr
        ⟨s,Finset.mem_filter.mpr ⟨hs,h⟩,rfl⟩))
    · exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro w ⟨s,hs,rfl⟩
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨htF,htv⟩ := Finset.mem_filter.mp ht
    let c : L := (-1) ^ position t v
    refine Submodule.mem_map.mpr ⟨c • faceBasis t, ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (basis_mem_faceSpan htF)
    · rw [map_smul, coordinate_basis, ite_eq_left htv, smul_smul]
      change (c * c) • faceBasis (t.erase v) = _
      rw [show c*c = 1 by dsimp [c]; rw [← mul_pow]; simp, one_smul]

/-- At the single coordinate v, the contraction rank is exactly the
number of family members containing v. -/
theorem coordinate_rank_faceSpan (F : Finset (Finset V)) (v : V) :
    Module.finrank L ((faceSpan (K := L) F).map (coordinate L v)) =
      (F.filter (v ∈ ·)).card := by
  rw [coordinate_map_faceSpan, Module.finrank_eq_card_basis (faceSpanBasis (L := L) (deletedFamily F v)),
    Fintype.card_coe]
  apply Finset.card_image_of_injOn
  intro s hs t ht h
  have he := congrArg (insert v) h
  simpa only [Finset.insert_erase (Finset.mem_filter.mp hs).2,
    Finset.insert_erase (Finset.mem_filter.mp ht).2] using he

#print axioms coordinate_rank_faceSpan

end HTTrees.Exterior
