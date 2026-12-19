module

public import HTTrees.RankThree
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The maximum size of a full vertex-star. -/
noncomputable def maxStar (G : SimpleGraph V) (r : ℕ) : ℕ :=
  (Finset.univ : Finset V).sup (fun x => (star G r x).card)

theorem boundedByStar_iff_le_maxStar [Nonempty V] {G : SimpleGraph V} {r : ℕ}
    {F : Finset (Finset V)} : BoundedByStar G r F ↔ F.card ≤ maxStar G r := by
  constructor
  · rintro ⟨v,hv⟩
    exact hv.trans (Finset.le_sup (f := fun x => (star G r x).card) (Finset.mem_univ v))
  · intro h
    obtain ⟨v, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset V)
      (fun x => (star G r x).card) Finset.univ_nonempty
    refine ⟨v,h.trans ?_⟩
    exact Finset.sup_le hmax

/-- Literal maximum-star statement of the manuscript's claim, currently
represented as a target proposition, not asserted as a theorem. -/
def FiniteTreeMaxStarClaim : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (r : ℕ) (F : Finset (Finset V)),
    G.IsTree → 1 ≤ r → 2 * r ≤ mu G → UniformIndependent G r F → Intersecting F →
    F.card ≤ maxStar G r

theorem finiteTreeClaim_iff : FiniteTreeBound ↔ FiniteTreeMaxStarClaim := by
  constructor
  · intro h V _ _ _ G r F hG h1 h2 hF hi
    exact boundedByStar_iff_le_maxStar.mp
      (h G r F hG (inRange_iff.mpr ⟨h1,h2⟩) hF hi)
  · intro h V _ _ _ G r F hG hr hF hi
    obtain ⟨h1,h2⟩ := inRange_iff.mp hr
    exact boundedByStar_iff_le_maxStar.mpr (h G r F hG h1 h2 hF hi)

theorem rankLEThree_le_maxStar {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ}
    {F : Finset (Finset V)} (h1 : 1 ≤ r) (h2 : 2 * r ≤ mu G) (hr : r ≤ 3)
    (hF : UniformIndependent G r F) (hi : Intersecting F) : F.card ≤ maxStar G r := by
  let inst : Nonempty V := hG.connected.nonempty
  exact boundedByStar_iff_le_maxStar.mp (rankLEThree hG (inRange_iff.mpr ⟨h1,h2⟩) hr hF hi)

#print axioms rankLEThree_le_maxStar

end HTTrees
