module

public import HTTrees.DeepestStarBranches
public import HTTrees.FourVertexArmGraph

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A finite connected branch with a single boundary edge to its parent. -/
structure BranchFootprint (G : SimpleGraph V) (x v : V) (T : Finset V) : Prop where
  parent_notMem : x ∉ T
  root_mem : v ∈ T
  adj : G.Adj x v
  boundary : ∀ u ∈ T, ∀ w ∉ T, G.Adj w u → u = v ∧ w = x
  internal : ∀ u ∈ T, ∃ p : G.Walk u v, ∀ w ∈ p.support, w ∈ T

theorem BranchFootprint.walk_stays {x v u w : V} {T : Finset V}
    (h : BranchFootprint G x v T) (p : G.Walk u w)
    (hu : u ∈ T) (hx : x ∉ p.support) : w ∈ T := by
  induction p with
  | nil => exact hu
  | @cons u b c he q ih =>
    have hq : x ∉ q.support := fun H => hx (by simp [H])
    have hb : b ∈ T := by
      by_contra hb
      have H := (h.boundary u hu b hb he.symm).2
      exact hq (H ▸ q.start_mem_support)
    exact ih hb hq

theorem BranchFootprint.disjoint {x v w : V} {A B : Finset V}
    (ha : BranchFootprint G x v A) (hb : BranchFootprint G x w B) (hne : v ≠ w) :
    Disjoint A B := by
  refine Finset.disjoint_left.mpr ?_
  intro u hua hub
  obtain ⟨p,hp⟩ := hb.internal u hub
  have hw := ha.walk_stays p hua (fun H => hb.parent_notMem (hp x H))
  exact hne ((ha.boundary w hw x ha.parent_notMem hb.adj).1.symm)

theorem BranchFootprint.no_cross {x v w : V} {A B : Finset V}
    (ha : BranchFootprint G x v A) (hb : BranchFootprint G x w B) (hne : v ≠ w)
    {a b : V} (hA : a ∈ A) (hB : b ∈ B) : ¬ G.Adj a b := by
  intro he
  have H := (ha.boundary a hA b
    (fun hbA => Finset.disjoint_left.mp (ha.disjoint hb hne) hbA hB) he.symm).2
  exact hb.parent_notMem (H ▸ hB)

theorem BranchFootprint.star_of_leaf_children [Fintype V] (hG : G.IsTree) {r x v : V}
    (hv : v ∈ upperNeighbors G r x)
    (hl : ∀ u ∈ upperNeighbors G r v, ∀ w, G.Adj w u → w = v) :
    BranchFootprint G x v (insert v (upperNeighbors G r v)) := by
  have h := mem_upperNeighbors.mp hv
  refine ⟨?_,Finset.mem_insert_self _ _,h.1,?_,?_⟩
  · intro H
    rcases Finset.mem_insert.mp H with H | H
    · exact h.1.ne H
    · have H' := (mem_upperNeighbors.mp H).2
      have H'' := h.2
      omega
  · intro u hu w hw he
    rcases Finset.mem_insert.mp hu with H | H
    · subst u
      refine ⟨rfl,?_⟩
      by_contra hn
      have K := other_neighbor_level hG h.1 h.2 he hn
      exact hw (Finset.mem_insert_of_mem (mem_upperNeighbors.mpr ⟨he.symm,K.symm⟩))
    · have H' := hl u H w he
      exact False.elim (hw (H' ▸ Finset.mem_insert_self _ _))
  · intro u hu
    rcases Finset.mem_insert.mp hu with H | H
    · subst u
      exact ⟨SimpleGraph.Walk.nil,fun w hw => Finset.mem_insert.mpr (Or.inl (by simpa using hw))⟩
    · let q : G.Walk u v := SimpleGraph.Walk.cons (mem_upperNeighbors.mp H).1.symm SimpleGraph.Walk.nil
      refine ⟨q,?_⟩
      intro w hw
      have E : w = u ∨ w = v := by simpa [q] using hw
      exact E.elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ Finset.mem_insert_self _ _)

theorem BranchFootprint.star [Fintype V] (hG : G.IsTree) {r x v : V}
    (hv : v ∈ upperNeighbors G r x) (hmax : ∀ w, G.dist r w ≤ G.dist r x + 2) :
    BranchFootprint G x v (insert v (upperNeighbors G r v)) :=
  star_of_leaf_children hG hv (children_are_star_or_leaf hG hv hmax).2

theorem BranchFootprint.path_four {a b c d x : V}
    (h : ForestAnalytic.PathFourLabel G a b c d) (hx : x ∉ ({b,a,c,d} : Finset V))
    (hxb : G.Adj x b)
    (hBoundary : ∀ u ∈ ({b,a,c,d} : Finset V), ∀ w ∉ ({b,a,c,d} : Finset V),
      G.Adj w u → u = b ∧ w = x) :
    BranchFootprint G x b {b,a,c,d} := by
  refine ⟨hx,by simp,hxb,hBoundary,?_⟩
  intro u hu
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with hu | hu | hu | hu <;> subst u
  · exact ⟨SimpleGraph.Walk.nil,fun w hw => by simp at hw; simp [hw]⟩
  · exact ⟨SimpleGraph.Walk.cons h.ab SimpleGraph.Walk.nil,fun w hw => by simp at hw ⊢; tauto⟩
  · exact ⟨SimpleGraph.Walk.cons h.bc.symm SimpleGraph.Walk.nil,fun w hw => by simp at hw ⊢; tauto⟩
  · exact ⟨SimpleGraph.Walk.cons h.cd.symm (SimpleGraph.Walk.cons h.bc.symm SimpleGraph.Walk.nil),
      fun w hw => by simp at hw ⊢; tauto⟩

#print axioms BranchFootprint.disjoint
#print axioms BranchFootprint.star
#print axioms BranchFootprint.path_four

end HTTrees
