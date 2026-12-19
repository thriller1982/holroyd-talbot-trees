module

public import HTTrees

@[expose] public section

namespace HTTrees

namespace Palomar

/-- Some full star is optimal among all intersecting families of
independent r-sets, including the boundary where 2r equals the
minimum size of a maximal independent set. -/
theorem optimalStar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : InRange G r) :
    ∃ v : V, UniformIndependent G r (star G r v) ∧ Intersecting (star G r v) ∧
      ∀ F, UniformIndependent G r F → Intersecting F → F.card ≤ (star G r v).card :=
  holroydTalbot_optimalStar hG hr.1 (inRange_iff.mp hr).2

#print axioms optimalStar

end Palomar
end HTTrees
