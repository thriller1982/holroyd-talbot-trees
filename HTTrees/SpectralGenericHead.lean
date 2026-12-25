module

public import HTTrees.SpectralHeadCross

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

theorem pivotHead_card_eq_coordinate {K : Type*} [Field K]
    (U : Submodule K (E K Vₙ)) (hn : 0<n) :
    (((pivots (lexWeight Vₙ) U).image (fun s=>s.image Fin.val)).filter (0∈·)).card=
      Module.finrank K (U.map (coordinate K ⟨0,hn⟩)) := by
  let v : Vₙ := ⟨0,hn⟩
  let P := pivots (lexWeight Vₙ) U
  have E : ((P.image (fun s=>s.image Fin.val)).filter (0∈·)) =
      (P.filter (v∈·)).image (fun s=>s.image Fin.val) := by
    ext A
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨B,hB,rfl⟩,h0⟩
      obtain ⟨x,hx,hx0⟩ := Finset.mem_image.mp h0
      exact ⟨B,⟨hB,(Fin.ext hx0 : x=v) ▸ hx⟩,rfl⟩
    · rintro ⟨B,⟨hB,hv⟩,rfl⟩
      exact ⟨⟨B,hB,rfl⟩,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
  change ((P.image _).filter (0∈·)).card=_
  rw [E,Finset.card_image_of_injective _ (Finset.image_injective Fin.val_injective)]
  have supp : MonomialSupportOn Finset.univ U := fun _ _ _ _=>Finset.subset_univ _
  have aux {s : Finset Vₙ} := lex_pivot_link_iff supp (x:=v) (fun x _=>Nat.zero_le _) (s:=s)
  have HI : (P.filter (v∈·)).image (fun s=>s.erase v)=
      pivots (lexWeight Vₙ) (U.map (coordinate K v)) := by
    ext s
    rw [Finset.mem_image,aux]
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨ht,hv⟩ := Finset.mem_filter.mp ht
      exact ⟨Finset.notMem_erase _ _,by rwa [Finset.insert_erase hv]⟩
    · rintro ⟨hv,ht⟩
      exact ⟨insert v s,Finset.mem_filter.mpr ⟨ht,Finset.mem_insert_self _ _⟩,Finset.erase_insert hv⟩
  rw [← card_pivots (lexWeight Vₙ) (U.map (coordinate K v)) weight_lex_injective,← HI,
    Finset.card_image_of_injOn]
  intro A hA B hB E'
  have H := congrArg (insert v) E'
  rwa [Finset.insert_erase (Finset.mem_filter.mp hA).2,Finset.insert_erase (Finset.mem_filter.mp hB).2] at H

/-- The head link of the rational generic initial family has exactly
the rank of the contraction by the first row of the generic covector matrix. -/
theorem rationalGradedFaces_head_rank (U : Submodule ℚ (E ℚ Vₙ)) (hn : 0<n) :
    (headLink (rationalGradedFaces U)).card =
      Module.finrank Lₙ ((scalarGroundSpan (Q:=Lₙ) U).map (contraction (covectorMatrix n ⟨0,hn⟩))) := by
  let v : Vₙ := ⟨0,hn⟩
  let L := scalarGroundSpan (Q:=Lₙ) U
  rw [headLink_card,rationalGradedFaces,← covector_rational_shifted_pivots,
    pivotHead_card_eq_coordinate _ hn,matrixExterior_map_contraction]
  let g := (matrixExterior (covectorMatrix n)).toLinearMap
  have hg : Function.Injective g := matrixExterior_injective_of_det_ne_zero _ covectorMatrix_det_ne_zero
  change Module.finrank Lₙ ((L.map (contraction (covectorMatrix n v))).map g)=_
  rw [← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective (g.domRestrict (L.map (contraction (covectorMatrix n v))))
    (hg.comp Subtype.val_injective)).finrank_eq.symm

#print axioms rationalGradedFaces_head_rank
end HTTrees.Exterior
