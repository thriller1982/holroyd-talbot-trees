module

public import HTTrees.TreeCrossingEdges

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The componentwise lower bound on crossing edges forces the
aggregate residual independence budget. -/
theorem crossingEdges_residual_budget {G : SimpleGraph V} (hG : G.IsTree)
    {S B : Finset V} (hB : B⊆S) (hmeet : ∀ x∈S, x∈B ∨ ∃ b∈B, G.Adj b x)
    {m : ℕ} (hm : m+Nat.card (G.induce (↑(Sᶜ : Finset V) : Set V)).ConnectedComponent≤
      (crossingEdges G S).card) : m+1≤B.card := by
  have E := crossingEdges_card_add_one_eq_components hG S
  have H := induced_components_le_anchor_card G hB hmeet
  omega

#print axioms crossingEdges_residual_budget

end HTTrees
