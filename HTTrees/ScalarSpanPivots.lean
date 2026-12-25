module

public import HTTrees.ExteriorBaseChange
public import HTTrees.ExteriorLexWeights

@[expose] public section

namespace HTTrees.Exterior

open scoped BigOperators

variable {K Q V : Type*} [Field K] [Field Q] [Algebra K Q] [LinearOrder V]

noncomputable def scalarGroundSpan (U : Submodule K (E K V)) : Submodule Q (E Q V) :=
  Submodule.span Q (exteriorScalarEmbed '' (U : Set (E K V)))

theorem strictLead_exteriorScalarEmbed (w : V → ℕ) {u : E K V} {s : Finset V}
    (h : StrictLead w u s) : StrictLead w (exteriorScalarEmbed (Q := Q) u) s := by
  constructor
  · rw [faceCoeff_exteriorScalarEmbed]
    exact fun e => h.1 ((algebraMap K Q).injective (e.trans (map_zero _).symm))
  · intro t hts ht
    exact h.2 t hts (fun e => ht (by rw [faceCoeff_exteriorScalarEmbed,e,map_zero]))

variable [Fintype V]

/-- Scalar extension into the generic coefficient field preserves the
dimension of the original subspace. -/
theorem finrank_scalarGroundSpan (U : Submodule K (E K V)) :
    Module.finrank Q (scalarGroundSpan (Q := Q) U) = Module.finrank K U := by
  classical
  let w := lexWeight V
  let P := pivots w U
  let B := pivotBasis w U weight_lex_injective
  let f : P → E Q V := fun i => exteriorScalarEmbed (Q := Q) (B i : E K V)
  have hf : LinearIndependent Q f :=
    linearIndependent_of_distinct_leads w f Subtype.val Subtype.val_injective
      (fun i => strictLead_exteriorScalarEmbed w (strictLead_pivotBasis w U weight_lex_injective i))
  have he : scalarGroundSpan (Q := Q) U = Submodule.span Q (Set.range f) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro q ⟨u,hu,rfl⟩
      let g : U →ₛₗ[algebraMap K Q] E Q V := LinearMap.comp exteriorScalarEmbed U.subtype
      have H := congrArg g (B.sum_repr ⟨u,hu⟩)
      simp only [map_sum,map_smulₛₗ] at H
      change (∑ i : P, algebraMap K Q (B.repr ⟨u,hu⟩ i) • f i) = exteriorScalarEmbed (Q := Q) u at H
      rw [← H]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i)))
    · apply Submodule.span_le.mpr
      rintro q ⟨i,rfl⟩
      exact Submodule.subset_span ⟨B i,(B i).property,rfl⟩
  rw [he,finrank_span_eq_card hf,Fintype.card_coe]
  exact card_pivots w U weight_lex_injective

/-- Passing to an algebraically closed extension, or any extension field,
does not change the lexicographic initial family. -/
theorem pivots_scalarGroundSpan (U : Submodule K (E K V)) :
    pivots (lexWeight V) (scalarGroundSpan (Q := Q) U) = pivots (lexWeight V) U := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    by_contra hn
    have H : pivots (lexWeight V) U ⊆ pivots (lexWeight V) (scalarGroundSpan (Q := Q) U) := by
      intro t ht
      obtain ⟨u,hu,hu'⟩ := mem_pivots.mp ht
      exact mem_pivots.mpr ⟨exteriorScalarEmbed u, Submodule.subset_span ⟨u,hu,rfl⟩,
        strictLead_exteriorScalarEmbed _ hu'⟩
    have HH : pivots (lexWeight V) U ⊂ pivots (lexWeight V) (scalarGroundSpan (Q := Q) U) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨H,fun e => hn (e.symm ▸ hs)⟩
    have hh := Finset.card_lt_card HH
    rw [card_pivots _ _ weight_lex_injective,card_pivots _ _ weight_lex_injective,
      finrank_scalarGroundSpan] at hh
    exact (lt_irrefl _) hh
  · rw [card_pivots _ _ weight_lex_injective,card_pivots _ _ weight_lex_injective,
      finrank_scalarGroundSpan]

#print axioms pivots_scalarGroundSpan

end HTTrees.Exterior
