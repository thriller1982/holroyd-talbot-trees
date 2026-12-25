module

public import HTTrees.ExteriorTreeSupportVanishing

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {K V : Type*} [Field K] [CharZero K] [LinearOrder V] [Fintype V]

/-- §5.1 vanishing in all four domains used by the transition. The fixed
maximal independent set contains every vertex with fewer than two
neighbors, and the added vertex is not a support of a leaf. -/
theorem exterior_transition_exactness {G : SimpleGraph V} (hG : G.IsTree)
    {r : ℕ} (hr : InRange G r) (a : V → K)
    {L : Finset V} (hL : MaximalIndependent G L)
    (hLa : ∀ x∈L, a x≠0)
    (hdegree : ∀ x∉L, ∃ y z, y≠z ∧ G.Adj x y ∧ G.Adj x z)
    {v : V} (hvL : v∉L)
    (hvDeg : ∀ x, G.Adj v x → ∃ y z, y≠z ∧ G.Adj x y ∧ G.Adj x z) :
    (∀ k≤r, ExactAt (contraction a) (degreeSpace G Finset.univ k)
      (degreeSpace G Finset.univ (k+1))) ∧
    (∀ k≤r, ExactAt (contraction a) (degreeSpace G (Finset.univ.erase v) k)
      (degreeSpace G (Finset.univ.erase v) (k+1))) ∧
    (∀ k<r, ExactAt (contraction a) (degreeSpace G (outsideClosed G Finset.univ v) k)
      (degreeSpace G (outsideClosed G Finset.univ v) (k+1))) ∧
    (∀ {u : V}, G.Adj v u → ∀ {E : Finset V}, (∀ x∈E, G.Adj v x) →
      ∀ k<r, ExactAt (contraction a) (degreeSpace G ((outsideClosed G Finset.univ u)\E) k)
      (degreeSpace G ((outsideClosed G Finset.univ u)\E) (k+1))) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k hk
    exact exterior_tree_support_exact_of_contains hG hr hk a hL (Finset.subset_univ _) hLa hdegree
  · intro k hk
    apply exterior_tree_support_exact_of_contains hG hr hk a hL _ hLa hdegree
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hvL (h ▸ hx),Finset.mem_univ _⟩
  · intro k hk
    apply exterior_tree_support_exact_with_anchor hG hr (by omega) a hL (fun x hx _ => hLa x hx)
      (anchor:=v) (hub:=v) (fun _ hx => hx) (Or.inl rfl)
    · intro x hx h
      by_cases E : x=v
      · exact Or.inl E
      · by_cases H : G.Adj v x
        · exact Or.inr (Or.inl H)
        · exact False.elim (h (mem_outsideClosed.mpr ⟨Finset.mem_univ _,E,H⟩))
    · intro x h
      exact h.elim (hdegree x) (hvDeg x)
  · intro u hvu E hE k hk
    apply exterior_tree_support_exact_with_anchor hG hr (by omega) a hL (fun x hx _ => hLa x hx)
      (anchor:=u) (hub:=v) (Finset.sdiff_subset) (Or.inr hvu.symm)
    · intro x hx h
      by_cases E1 : x=u
      · exact Or.inl E1
      · by_cases E2 : G.Adj u x
        · exact Or.inr (Or.inl E2)
        · have hf : x∈E := by
            by_contra hn
            exact h (Finset.mem_sdiff.mpr ⟨mem_outsideClosed.mpr ⟨Finset.mem_univ _,E1,E2⟩,hn⟩)
          exact Or.inr (Or.inr (hE x hf))
    · intro x h
      exact h.elim (hdegree x) (hvDeg x)

#print axioms exterior_transition_exactness

end HTTrees.Exterior
