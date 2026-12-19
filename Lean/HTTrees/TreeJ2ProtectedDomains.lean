module

public import HTTrees.TreeJ2ExactAmbient
public import HTTrees.TreeFirstLargeReduction

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {V : Type*} [LinearOrder V]

theorem protected_pair_restrict {G : SimpleGraph V} {D E : Finset V} {p q x y : V}
    (h : SupportEdge G D p q x y ∨ IsolatedOn G D x ∨ IsolatedOn G D y)
    (hE : E⊆D) (hx : x∈D→x∈E) (hy : y∈D→y∈E) :
    SupportEdge G E p q x y ∨ IsolatedOn G E x ∨ IsolatedOn G E y := by
  rcases h with h | h | h
  · exact Or.inl (h.restrict hE (hx (Finset.mem_of_mem_erase h.isolated₁.1))
      (hy (Finset.mem_of_mem_erase h.isolated₂.1)))
  · exact Or.inr (Or.inl (h.restrict hE (hx h.1)))
  · exact Or.inr (Or.inr (h.restrict hE (hy h.1)))

theorem SupportEdge.leaf_neighbor_eq {G : SimpleGraph V} {D : Finset V} {p q x y u : V}
    (h : SupportEdge G D p q x y) (hu : u∈D) :
    (G.Adj x u → u=p) ∧ (G.Adj y u → u=q) := by
  constructor
  · intro H
    by_contra C
    exact h.isolated₁.2 u (Finset.mem_erase.mpr ⟨C,hu⟩) H
  · intro H
    by_contra C
    exact h.isolated₂.2 u (Finset.mem_erase.mpr ⟨C,hu⟩) H

theorem protected_pair_at_ordered_branch [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) {p q x y v : V} [Fintype (BranchIndex G v)]
    (hpq : SupportEdge G Finset.univ p q x y) (hvp : v≠p) (hvq : v≠q)
    {E : Finset V}
    (hE : E∈branchDeletingDomains G (Finset.univ.erase v) (branchOrderedNeighbors hG v)) :
    SupportEdge G E p q x y ∨ IsolatedOn G E x ∨ IsolatedOn G E y := by
  obtain ⟨u,hvu,P,hP,rfl⟩ := ordered_branch_domain_under_anchor hG v hE
  have H (z : V) (hz : G.Adj v z) : z≠x ∧ z≠y := by
    constructor
    · intro he
      subst z
      exact hvp ((hpq.leaf_neighbor_eq (Finset.mem_univ v)).1 hz.symm)
    · intro he
      subst z
      exact hvq ((hpq.leaf_neighbor_eq (Finset.mem_univ v)).2 hz.symm)
  exact protected_pair_restrict (hpq.outsideClosed (Finset.mem_univ u) (H u hvu).1 (H u hvu).2)
    Finset.sdiff_subset
    (fun hx => Finset.mem_sdiff.mpr ⟨hx,fun h => (H x (hP x h)).1 rfl⟩)
    (fun hy => Finset.mem_sdiff.mpr ⟨hy,fun h => (H y (hP y h)).2 rfl⟩)

theorem protected_pair_deleted_vertex {G : SimpleGraph V} {D : Finset V} {p q x y v : V}
    (hpq : SupportEdge G D p q x y) (hx : v≠x) (hy : v≠y) :
    SupportEdge G (D.erase v) p q x y :=
  hpq.restrict (Finset.erase_subset _ _) (Finset.mem_erase.mpr ⟨hx.symm,Finset.mem_of_mem_erase hpq.isolated₁.1⟩)
    (Finset.mem_erase.mpr ⟨hy.symm,Finset.mem_of_mem_erase hpq.isolated₂.1⟩)

theorem protected_domain_exact_pair {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {p q x y : Fin n} (hpq : SupportEdge G D p q x y ∨ IsolatedOn G D x ∨ IsolatedOn G D y)
    (a : Fin n→ℚ) (hx : a x≠0) (hy : a y≠0) :
    ExactOn (contraction a) (forestSpan G D) ∧
      ExactOn (contraction (fun z => algebraMap ℚ (CovectorField (Fin n)) (a z))) (forestSpan G D) :=
  ⟨exact_first_of_available_pair hpq a hx hy,
    exact_first_of_available_pair hpq _ (by simpa using hx) (by simpa using hy)⟩

#print axioms protected_pair_at_ordered_branch
#print axioms protected_domain_exact_pair

end HTTrees.Exterior
