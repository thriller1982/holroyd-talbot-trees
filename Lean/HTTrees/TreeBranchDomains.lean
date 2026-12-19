module

public import HTTrees.TreePostorderBoundary
public import HTTrees.TreeComponentPartition
public import HTTrees.ForestReduction
public import HTTrees.ForestComponentRanks

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem componentDomain_has_boundary (hG : G.Connected) {D : Finset V}
    (c : (G.induce (↑D : Set V)).ConnectedComponent) {v : V} (hv : v∉D) :
    ∃ x∈componentDomain G D c, G.Adj v x ∨ ∃ y∉D, G.Adj y x := by
  classical
  have H := componentDomain_connected c
  obtain ⟨p⟩ := H.nonempty
  have hWalk {x y : V} (w : G.Walk x y) :
      x∈componentDomain G D c → y∉D → ∃ z∈componentDomain G D c, ∃ t∉D, G.Adj t z := by
    induction w with
    | nil =>
      intro hx hy
      exact False.elim (hy (mem_componentDomain.mp hx).choose)
    | @cons x u y e w ih =>
      intro hx hy
      by_cases hu : u∈D
      · exact ih (componentDomain_closed hx hu e) hy
      · exact ⟨x,hx,u,hu,e.symm⟩
  obtain ⟨x,hx,t,ht,hxt⟩ := hWalk (hG.preconnected p.val v).some p.property hv
  exact ⟨x,hx,Or.inr ⟨t,ht,hxt⟩⟩

private theorem componentDomain_neighbor_unique (hG : G.IsTree) (v : V)
    (c : (G.induce (↑((Finset.univ : Finset V).erase v) : Set V)).ConnectedComponent)
    {x y : V} (hx : x∈componentDomain G (Finset.univ.erase v) c)
    (hy : y∈componentDomain G (Finset.univ.erase v) c) (hxv : G.Adj v x) (hyv : G.Adj v y) :
    x=y := by
  let D := (Finset.univ : Finset V).erase v
  let A := componentDomain G D c
  let f : G.induce (↑A : Set V) →g G := ⟨Subtype.val, fun h => h⟩
  obtain ⟨p,hp,_⟩ := (componentDomain_connected c).exists_path_of_dist ⟨x,hx⟩ ⟨y,hy⟩
  have hn : v∉D := Finset.notMem_erase v Finset.univ
  have hpost : ∀ x∈D, x∉(∅ : Finset V) → ∀ y, G.dist v x < G.dist v y → y∈D := by
    intro x hx _ y h
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    simp at h
  have he : Independent G (∅ : Finset V) := by
    intro x hx
    simp at hx
  exact postorder_support_boundary_unique hG v he (Finset.empty_subset D) hpost
    (p.map f) (hp.map Subtype.val_injective) (fun z hz => by
      rw [SimpleGraph.Walk.support_map] at hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact (mem_componentDomain.mp w.property).choose)
    hn hn hxv.symm hyv.symm

/-- Each component obtained by removing the centre of a finite tree contains
exactly one neighbor of that centre. -/
theorem componentDomain_has_unique_neighbor (hG : G.IsTree) (v : V)
    (c : (G.induce (↑((Finset.univ : Finset V).erase v) : Set V)).ConnectedComponent) :
    ∃! x, x∈componentDomain G (Finset.univ.erase v) c ∧ G.Adj v x := by
  obtain ⟨x,hx,h⟩ := componentDomain_has_boundary hG.connected c (Finset.notMem_erase v Finset.univ)
  have he : G.Adj v x := by
    rcases h with e | ⟨y,hy,e⟩
    · exact e
    · have hY : y=v := by simpa using hy
      exact hY ▸ e
  exact ⟨x,⟨hx,he⟩,fun y hy => componentDomain_neighbor_unique hG v c hy.1 hx hy.2 he⟩

abbrev BranchIndex (G : SimpleGraph V) (v : V) :=
  (G.induce (↑((Finset.univ : Finset V).erase v) : Set V)).ConnectedComponent

noncomputable def branchCenter (hG : G.IsTree) (v : V) (c : BranchIndex G v) : V :=
  (componentDomain_has_unique_neighbor hG v c).choose

theorem branchCenter_mem (hG : G.IsTree) (v : V) (c : BranchIndex G v) :
    branchCenter hG v c∈componentDomain G (Finset.univ.erase v) c ∧ G.Adj v (branchCenter hG v c) :=
  (componentDomain_has_unique_neighbor hG v c).choose_spec.1

theorem branch_neighbor_eq_center (hG : G.IsTree) (v : V) {c : BranchIndex G v} {x : V}
    (hx : x∈componentDomain G (Finset.univ.erase v) c) (hxa : G.Adj v x) :
    x=branchCenter hG v c :=
  (componentDomain_has_unique_neighbor hG v c).choose_spec.2 x ⟨hx,hxa⟩

theorem outsideClosed_branch_partition (hG : G.IsTree) (v : V) [Fintype (BranchIndex G v)] :
    outsideClosed G Finset.univ v =
      (Finset.univ : Finset (BranchIndex G v)).biUnion
       (fun c => (componentDomain G (Finset.univ.erase v) c).erase (branchCenter hG v c)) := by
  ext x
  rw [mem_outsideClosed,Finset.mem_biUnion]
  constructor
  · rintro ⟨hx,hne,hno⟩
    have hxH : x∈(Finset.univ : Finset V).erase v := Finset.mem_erase.mpr ⟨hne,hx⟩
    let c : BranchIndex G v := (G.induce (↑((Finset.univ : Finset V).erase v) : Set V)).connectedComponentMk ⟨x,hxH⟩
    refine ⟨c,Finset.mem_univ _,Finset.mem_erase.mpr ⟨?_,mem_componentDomain.mpr ⟨hxH,rfl⟩⟩⟩
    intro e
    exact hno (e.symm ▸ (branchCenter_mem hG v c).2)
  · rintro ⟨c,_,hx⟩
    obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
    refine ⟨Finset.mem_univ _,(Finset.mem_erase.mp (mem_componentDomain.mp hx).choose).1,?_⟩
    exact fun h => hne (branch_neighbor_eq_center hG v hx h)

theorem branch_neighbor_subset_erase (hG : G.IsTree) {v w : V} (hvw : G.Adj v w)
    {c : BranchIndex G v} (hw : w∈componentDomain G (Finset.univ.erase v) c)
    {B : Finset V} (hB : ∀ x∈B, G.Adj v x) (hBw : w∉B) :
    Disjoint (componentDomain G (Finset.univ.erase v) c) B := by
  apply Finset.disjoint_left.mpr
  intro x hx hxB
  have E := (branch_neighbor_eq_center hG v hx (hB x hxB)).trans
    (branch_neighbor_eq_center hG v hw hvw).symm
  exact hBw (E ▸ hxB)

#print axioms componentDomain_has_unique_neighbor
#print axioms outsideClosed_branch_partition

end HTTrees
