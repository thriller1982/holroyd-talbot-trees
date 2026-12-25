module

public import HTTrees.ExteriorAmbientSum
public import HTTrees.GenericForestSeries

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {n : ℕ}

local notation "Vₙ" => Fin n
local notation "Lₙ" => CovectorField (Fin n)

theorem covector_total_pivots_degree (C : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (hcontr : ∀ a, C.contract a=contraction a)
    (hgrade : ∀ k x, x∈C.piece k → projectDegree Lₙ k x=x) (k : ℕ) :
    (pivots (lexWeight Vₙ) (covectorImageTotal C 0)).filter (fun s => s.card=k) =
      pivots (lexWeight Vₙ) ((C.piece k).map (matrixExterior (covectorMatrix n)).toLinearMap) := by
  classical
  ext s
  rw [Finset.mem_filter,mem_pivots,mem_pivots]
  constructor
  · rintro ⟨⟨u,hu,hl⟩,hk⟩
    have H := strictLead_projectDegree hl
    have Hm := covectorImageTotal_projectDegree C hcontr hgrade 0 k (Submodule.mem_map.mpr ⟨u,hu,rfl⟩)
    change projectDegree Lₙ k u ∈ (C.piece k).map (matrixExterior (covectorMatrix n)).toLinearMap at Hm
    rw [hk] at H
    exact ⟨_,Hm,H⟩
  · rintro ⟨u,⟨x,hx,rfl⟩,hl⟩
    refine ⟨⟨_,le_iSup (fun k => (C.piece k).map (matrixExterior (covectorMatrix n)).toLinearMap) k
      (Submodule.mem_map.mpr ⟨_,hx,rfl⟩),hl⟩,?_⟩
    have hp := projectDegree_matrixExterior (covectorMatrix n) k x
    rw [hgrade k x hx] at hp
    by_contra hn
    have h := congrArg (fun t => faceCoeff t s) hp
    rw [faceCoeff_projectDegree,if_neg hn] at h
    exact hl.1 h.symm

theorem covector_total_pivots_degree_card (C : GradedContractionSystem Lₙ Vₙ (E Lₙ Vₙ))
    (hcontr : ∀ a, C.contract a=contraction a)
    (hgrade : ∀ k x, x∈C.piece k → projectDegree Lₙ k x=x) (k : ℕ) :
    ((pivots (lexWeight Vₙ) (covectorImageTotal C 0)).filter (fun s => s.card=k)).card =
      Module.finrank Lₙ (C.piece k) := by
  rw [covector_total_pivots_degree C hcontr hgrade,card_pivots _ _ weight_lex_injective]
  let g := (matrixExterior (covectorMatrix n)).toLinearMap
  have E : Function.Injective (g.domRestrict (C.piece k)) :=
    (matrixExterior_injective_of_det_ne_zero (covectorMatrix n) covectorMatrix_det_ne_zero).comp
      Subtype.val_injective
  change Module.finrank Lₙ ((C.piece k).map g) = _
  rw [← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective _ E).finrank_eq.symm

theorem graded_total_stable_contraction (C : GradedContractionSystem ℚ Vₙ (E ℚ Vₙ))
    (hcontr : ∀ a, C.contract a=contraction a) (a : Vₙ → ℚ) (u : E ℚ Vₙ)
    (hu : u∈⨆ k, C.piece k) : contraction a u∈⨆ k, C.piece k := by
  have H : (⨆ k, C.piece k).map (contraction a) ≤ ⨆ k, C.piece k := by
    rw [Submodule.map_iSup]
    apply iSup_le
    intro k
    rintro w ⟨x,hx,rfl⟩
    rw [← hcontr]
    cases k with
    | zero => rw [C.zero a x hx]; exact Submodule.zero_mem _
    | succ k => exact le_iSup C.piece k (C.prev a k x hx)
  exact H (Submodule.mem_map.mpr ⟨u,hu,rfl⟩)

#print axioms covector_total_pivots_degree_card
#print axioms graded_total_stable_contraction

end HTTrees.Exterior
