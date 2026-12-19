module

public import HTTrees.ExteriorLexWeights
public import HTTrees.ExteriorShear
public import HTTrees.ExteriorConjugacy

@[expose] public section

namespace HTTrees.Exterior

variable {L V : Type*} [Field L] [LinearOrder V] [Fintype V]

def ShiftedFamily (P : Finset (Finset V)) : Prop :=
  ∀ s ∈ P, ∀ {lo hi : V}, lo < hi → hi ∈ s → lo ∉ s → insert lo (s.erase hi) ∈ P

theorem lexWeight_antitone_strict {lo hi : V} (h : lo < hi) :
    lexWeight V hi < lexWeight V lo := by
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (reversePosition_lt.mpr h)

/-- Invariance under the single-unit elementary shears is already
sufficient to obtain a shifted initial family. -/
theorem lexPivots_shifted_of_shears (U : Submodule L (E L V))
    (hU : ∀ lo hi : V, lo < hi →
      pivots (lexWeight V) (U.map (ExteriorAlgebra.map (vertexShear 1 lo hi)).toLinearMap) =
        pivots (lexWeight V) U) :
    ShiftedFamily (pivots (lexWeight V) U) := by
  intro s hs lo hi hlohi hhi hlo
  have he : (ExteriorAlgebra.map (vertexShear (1 : L) lo hi)).toLinearMap =
      shearExterior 1 lo hi := LinearMap.ext (exterior_map_vertexShear 1 lo hi)
  have hu := hU lo hi hlohi
  rw [he] at hu
  exact mem_pivots_replace_of_shear_invariant (lexWeight V) hs hhi hlo
    (lexWeight_antitone_strict hlohi) one_ne_zero hu

/-- It suffices to realize each shear on the subspace by a scalar-field
automorphism; the pivot family is insensitive to such a conjugation. -/
theorem lexPivots_shifted_of_conjugate_shears (U : Submodule L (E L V))
    (hU : ∀ lo hi : V, lo < hi → ∃ σ : L ≃+* L,
      U.map (ExteriorAlgebra.map (vertexShear 1 lo hi)).toLinearMap = conjugateSpace σ U) :
    ShiftedFamily (pivots (lexWeight V) U) := by
  apply lexPivots_shifted_of_shears U
  intro lo hi hlohi
  obtain ⟨σ,hσ⟩ := hU lo hi hlohi
  rw [hσ,pivots_coefficientConj]

#print axioms lexPivots_shifted_of_conjugate_shears

end HTTrees.Exterior
