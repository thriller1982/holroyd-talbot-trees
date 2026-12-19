module

public import HTTrees.RootedTreeLevels
public import HTTrees.Basic

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private theorem path_rises_after_ascent (hG : G.IsTree) (r : V) {u v z : V}
    (p : G.Walk v z) (huv : G.Adj u v) (hp : (SimpleGraph.Walk.cons huv p).IsPath)
    (huv' : G.dist r u + 1 = G.dist r v) : G.dist r v ≤ G.dist r z := by
  induction p generalizing u with
  | nil => exact le_rfl
  | @cons v w z hvw p ih =>
    have hne : w≠u := by
      intro he
      subst w
      exact (List.nodup_cons.mp hp.support_nodup).1 (by simp)
    have h := other_neighbor_level hG huv huv' hvw.symm hne
    exact (by omega : G.dist r v ≤ G.dist r w).trans (ih hvw hp.of_cons (by omega))

private theorem boundary_nearer_along_path (hG : G.IsTree) (r : V) {C : Finset V}
    {x y : V} (hxy : x≠y) (p : G.Walk x y) (hp : p.IsPath)
    (hC : ∀ z∈p.support, z∈C)
    (hx : ∀ z∈C, G.Adj z x → G.dist r z + 1 ≠ G.dist r x) :
    G.dist r x < G.dist r y := by
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons x z y hxz q =>
    have hz : z∈C := hC z (by simp)
    rcases hG.dist_eq_dist_add_one_of_adj r hxz with he | he
    · exact (hx z hz hxz.symm he.symm).elim
    · exact (by omega : G.dist r x < G.dist r z).trans_le
        (path_rises_after_ascent hG r q hxz hp (by omega))

/-- After all of the independent set L, an initial segment taking other
vertices in reverse level order has at most one boundary vertex per component.
The statement also allows arbitrary tie-breaking at the current level. -/
theorem postorder_support_boundary_unique (hG : G.IsTree) (r : V) {S C : Finset V}
    (hS : Independent G S) (_hSC : S⊆C)
    (hpost : ∀ x∈C, x∉S → ∀ y, G.dist r x < G.dist r y → y∈C)
    {x x' y y' : V} (p : G.Walk x x') (hp : p.IsPath)
    (hC : ∀ z∈p.support, z∈C)
    (hy : y∉C) (hy' : y'∉C) (hxy : G.Adj x y) (hxy' : G.Adj x' y') : x=x' := by
  have H (t : V) (ht : t∈C) (w : V) (hw : w∉C) (hw' : G.Adj t w) :
      ∀ z∈C, G.Adj z t → G.dist r z + 1 ≠ G.dist r t := by
    intro z hz hzt he
    have Hlower : G.dist r w + 1 = G.dist r t := by
      rcases hG.dist_eq_dist_add_one_of_adj r hw' with hh | hh
      · omega
      · exfalso
        by_cases htS : t∈S
        · have hzS : z∉S := fun K => hS K htS hzt.ne hzt
          exact hw (hpost z hz hzS w (by omega))
        · exact hw (hpost t ht htS w (by omega))
    have htroot : t≠r := fun e => by simp [e] at he
    obtain ⟨q,_,hq⟩ := existsUnique_lowerNeighbor hG htroot
    have hwz := (hq w ⟨hw'.symm,Hlower⟩).trans (hq z ⟨hzt,he⟩).symm
    exact hw (hwz ▸ hz)
  by_contra hn
  have h₁ := boundary_nearer_along_path hG r hn p hp hC
    (H x (hC x p.start_mem_support) y hy hxy)
  have h₂ := boundary_nearer_along_path hG r (Ne.symm hn) p.reverse hp.reverse
    (fun z hz => hC z (by simpa using hz)) (H x' (hC x' p.end_mem_support) y' hy' hxy')
  exact (not_lt_of_ge h₁.le) h₂

#print axioms postorder_support_boundary_unique

end HTTrees
