module

public import HTTrees.IndependenceSeries
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

def MinRankOn (G : SimpleGraph V) (D : Finset V) (m : ℕ) : Prop :=
  ∀ s, MaximalIn G D s → m ≤ s.card

theorem MinRankOn.erase {G : SimpleGraph V} {D : Finset V} {m : ℕ}
    (h : MinRankOn G D m) (x : V) : MinRankOn G (D.erase x) (m - 1) := by
  intro s hs
  obtain ⟨t, ht, _, hc⟩ := extend_maximalIn_erase (x := x) hs
  have hh := h t ht
  omega

theorem MinRankOn.outsideClosed {G : SimpleGraph V} {D : Finset V} {m : ℕ}
    (h : MinRankOn G D m) {x : V} (hx : x ∈ D) :
    MinRankOn G (outsideClosed G D x) (m - 1) := by
  intro s hs
  obtain ⟨ht, hc⟩ := extend_maximalIn_outsideClosed hx hs
  have hh := h _ ht
  omega

/-- After deleting a leaf and its neighbor, adjoin the leaf to lift any
maximal independent set. This loses just one unit of the minimum rank. -/
theorem MinRankOn.erase_leaf_and_neighbor {G : SimpleGraph V} {D : Finset V} {m : ℕ}
    (h : MinRankOn G D m) {x v : V} (hx : x ∈ D) (ha : G.Adj x v)
    (hu : ∀ w ∈ D, G.Adj x w → w = v) :
    MinRankOn G ((D.erase v).erase x) (m - 1) := by
  have hd : HTTrees.outsideClosed G D x = (D.erase v).erase x := by
    ext y
    rw [mem_outsideClosed, Finset.mem_erase, Finset.mem_erase]
    constructor
    · rintro ⟨hy,hne,hno⟩
      exact ⟨hne, fun e => hno (e ▸ ha), hy⟩
    · rintro ⟨hnx,hnv,hy⟩
      exact ⟨hy, hnx, fun he => hnv (hu y hy he)⟩
  rw [← hd]
  exact h.outsideClosed hx

omit [DecidableEq V] in
/-- Every nonempty induced domain of a forest contains an isolated
vertex or a leaf. The proof uses the degree-sum formula. -/
theorem forest_domain_leaf_or_isolated {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} (hD : D.Nonempty) :
    (∃ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y) ∨
      ∃ x ∈ D, ∃ v ∈ D, G.Adj x v ∧ ∀ w ∈ D, G.Adj x w → w = v := by
  classical
  have hne : Nonempty (↑D : Set V) := by
    obtain ⟨v,hv⟩ := hD
    exact ⟨⟨v,hv⟩⟩
  let T := G.induce (↑D : Set V)
  have ht := (hG.induce (D : Set V)).ncard_edgeSet_add_one_le_card
  change T.edgeSet.ncard + 1 ≤ Nat.card (↑D : Set V) at ht
  rw [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card] at ht
  change T.edgeFinset.card + 1 ≤ Fintype.card (↑D : Set V) at ht
  have hd : ∃ v, T.degree v ≤ 1 := by
    by_contra hn
    have hh (v : (↑D : Set V)) : 2 ≤ T.degree v :=
      by by_contra h; exact hn ⟨v, by omega⟩
    have H := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hh v)
    rw [T.sum_degrees_eq_twice_card_edges] at H
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at H
    omega
  obtain ⟨u, hu⟩ := hd
  have h : T.degree u = 0 ∨ T.degree u = 1 := by omega
  rcases h with hz | ho
  · have hh := (SimpleGraph.degree_eq_zero_iff_notMem_support T u).mp hz
    exact Or.inl ⟨u, u.property, fun w hw ha => hh ⟨⟨w, hw⟩, ha⟩⟩
  · obtain ⟨v, hv, hun⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ho
    exact Or.inr ⟨u, u.property, v, v.property, hv, fun w hw he =>
      congrArg Subtype.val (hun ⟨w,hw⟩ he)⟩

#print axioms forest_domain_leaf_or_isolated

end HTTrees
