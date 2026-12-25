module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset

/-! The finite-tree Holroyd–Talbot bound, with independent sets represented
by finsets, and the rank hypothesis stated using all maximal independent sets. -/

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Independent (G : SimpleGraph V) (s : Finset V) : Prop :=
  G.IsIndepSet (s : Set V)

def MaximalIndependent (G : SimpleGraph V) (s : Finset V) : Prop :=
  Independent G s ∧ ∀ t : Finset V, Independent G t → s ⊆ t → t ⊆ s

def InRange (G : SimpleGraph V) (r : ℕ) : Prop :=
  1 ≤ r ∧ ∀ s : Finset V, MaximalIndependent G s → 2 * r ≤ s.card

def UniformIndependent (G : SimpleGraph V) (r : ℕ) (F : Finset (Finset V)) : Prop :=
  ∀ s ∈ F, s.card = r ∧ Independent G s

def Intersecting (F : Finset (Finset V)) : Prop :=
  ∀ s ∈ F, ∀ t ∈ F, s ≠ t → ∃ x ∈ s, x ∈ t

noncomputable def star (G : SimpleGraph V) (r : ℕ) (v : V) : Finset (Finset V) := by
  classical
  exact ((Finset.univ : Finset V).powersetCard r).filter (fun s => Independent G s ∧ v ∈ s)

end HTTrees

namespace HTTrees.Palomar

/-- Some full star is optimal among all intersecting families of
independent r-sets, including the boundary where 2r equals the
minimum size of a maximal independent set. -/
theorem optimalStar.{u} {V : Type u} [finV : Fintype V] [decV : DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ} (hr : InRange G r) :
    ∃ v : V, UniformIndependent G r (star G r v) ∧ Intersecting (star G r v) ∧
      ∀ F, UniformIndependent G r F → Intersecting F → F.card ≤ (star G r v).card :=
  by sorry

end HTTrees.Palomar
