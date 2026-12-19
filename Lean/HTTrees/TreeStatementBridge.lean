module

public import HTTrees.Statement

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every full star is an intersecting uniform family of independent sets. -/
theorem star_feasible (G : SimpleGraph V) (r : ℕ) (v : V) :
    UniformIndependent G r (star G r v) ∧ Intersecting (star G r v) := by
  constructor
  · intro s hs
    have H := mem_star.mp hs
    exact ⟨H.1,H.2.1⟩
  · intro s hs t ht _
    exact ⟨v,(mem_star.mp hs).2.2,(mem_star.mp ht).2.2⟩

theorem maxStar_attained [Nonempty V] (G : SimpleGraph V) (r : ℕ) :
    ∃ v : V, (star G r v).card=maxStar G r := by
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun x => (star G r x).card) Finset.univ_nonempty
  exact ⟨v,le_antisymm (Finset.le_sup (f:=fun x=>(star G r x).card) hv) (Finset.sup_le hmax)⟩

/-- Translate an upper bound into the existence of an optimal star.
This does not assert uniqueness of extremal families. -/
theorem optimalStar_of_cardBound [Nonempty V] {G : SimpleGraph V} {r : ℕ}
    (hBound : ∀ F, UniformIndependent G r F → Intersecting F → F.card≤maxStar G r) :
    ∃ v : V, UniformIndependent G r (star G r v) ∧ Intersecting (star G r v) ∧
      ∀ F, UniformIndependent G r F → Intersecting F → F.card≤(star G r v).card := by
  obtain ⟨v,hv⟩ := maxStar_attained G r
  exact ⟨v,(star_feasible G r v).1,(star_feasible G r v).2,fun F hF hI=>hv.symm ▸ hBound F hF hI⟩

#print axioms optimalStar_of_cardBound
end HTTrees
