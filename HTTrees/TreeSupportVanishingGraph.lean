module

public import HTTrees.TreeComponentPartition
public import HTTrees.GraphFacts

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def closedBy (G : SimpleGraph V) (B : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => x∈B ∨ ∃ b∈B, G.Adj b x)

theorem mem_closedBy {G : SimpleGraph V} {B : Finset V} {x : V} :
    x∈closedBy G B ↔ x∈B ∨ ∃ b∈B, G.Adj b x := by
  classical
  simp [closedBy]

/-- A maximal independent set of the graph outside the closed
neighborhood extends the anchor set to a maximal independent set. -/
theorem maximal_union_closedBy_compl {G : SimpleGraph V} {B R : Finset V} (hB : Independent G B)
    (hR : MaximalIn G (closedBy G B)ᶜ R) :
    MaximalIndependent G (B∪R) := by
  apply maximal_of_dominating
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hB hx hy hxy
    · exact fun H => (Finset.mem_compl.mp (hR.1 hy)) (mem_closedBy.mpr (Or.inr ⟨x,hx,H⟩))
    · exact fun H => (Finset.mem_compl.mp (hR.1 hx)) (mem_closedBy.mpr (Or.inr ⟨y,hy,H.symm⟩))
    · exact hR.2.1 hx hy hxy
  · intro x hx
    by_cases h : x∈closedBy G B
    · rcases mem_closedBy.mp h with h | ⟨b,hb,hbx⟩
      · exact False.elim (hx (Finset.mem_union_left _ h))
      · exact ⟨b,Finset.mem_union_left _ hb,hbx.symm⟩
    · obtain ⟨z,hz,hxz⟩ := hR.2.2 x (Finset.mem_compl.mpr h) (fun e => hx (Finset.mem_union_right _ e))
      exact ⟨z,Finset.mem_union_right _ hz,hxz⟩

/-- Graph contradiction in §5.1, without contracting any components.
The hypotheses describe the possible uncovered part of the fixed
maximal independent set and exclude residual leaves. -/
theorem tree_support_vanishing_witness {G : SimpleGraph V} (hG : G.IsTree)
    {B L : Finset V} (hB : Independent G B) (hL : MaximalIndependent G L)
    {w : V} (hw : w∈closedBy G B)
    (hmiss : ∀ x∈L, x∉closedBy G B → G.Adj w x)
    (hdegree : ∀ x∉closedBy G B, ∃ y z, y≠z ∧ G.Adj x y ∧ G.Adj x z) :
    ∃ M, MaximalIndependent G M ∧ M.card+1≤2*B.card := by
  let W := closedBy G B
  have hsub : B⊆W := fun _ hx => mem_closedBy.mpr (Or.inl hx)
  obtain ⟨R,hR,hcount⟩ := residual_maximal_crossing_budget hG.isAcyclic hw hL hmiss hdegree
  have Hb := crossingEdges_residual_budget hG hsub (fun _ hx => mem_closedBy.mp hx) hcount
  have hdis : Disjoint B R := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact (Finset.mem_compl.mp (hR.1 hy)) (hsub hx)
  refine ⟨B∪R,maximal_union_closedBy_compl hB hR,?_⟩
  rw [Finset.card_union_of_disjoint hdis]
  omega

theorem tree_support_vanishing_impossible {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : InRange G r)
    {B L : Finset V} (hB : Independent G B) (hBr : B.card≤r)
    (hL : MaximalIndependent G L) {w : V} (hw : w∈closedBy G B)
    (hmiss : ∀ x∈L, x∉closedBy G B → G.Adj w x)
    (hdegree : ∀ x∉closedBy G B, ∃ y z, y≠z ∧ G.Adj x y ∧ G.Adj x z) : False := by
  obtain ⟨M,hM,HM⟩ := tree_support_vanishing_witness hG hB hL hw hmiss hdegree
  have Hb := hr.2 M hM
  omega

#print axioms tree_support_vanishing_impossible

end HTTrees
