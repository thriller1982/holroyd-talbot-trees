module

public import HTTrees.TreeComponentBudgetLocal
public import HTTrees.TreeComponentBudgetAggregate

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def componentDomain (G : SimpleGraph V) (D : Finset V)
    (c : (G.induce (↑D : Set V)).ConnectedComponent) : Finset V := by
  classical
  exact D.filter (fun x => ∃ hx : x∈D, (G.induce (↑D : Set V)).connectedComponentMk ⟨x,hx⟩=c)

theorem mem_componentDomain {D : Finset V} {c : (G.induce (↑D : Set V)).ConnectedComponent}
    {x : V} :
    x∈componentDomain G D c ↔ ∃ hx : x∈D, (G.induce (↑D : Set V)).connectedComponentMk ⟨x,hx⟩=c := by
  classical
  unfold componentDomain
  rw [Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨h.choose,h⟩⟩

theorem componentDomain_closed {D : Finset V} {c : (G.induce (↑D : Set V)).ConnectedComponent}
    {x y : V} (hx : x∈componentDomain G D c) (hy : y∈D) (ha : G.Adj x y) :
    y∈componentDomain G D c := by
  obtain ⟨hxD,hxc⟩ := mem_componentDomain.mp hx
  have H : (G.induce (↑D : Set V)).Adj ⟨y,hy⟩ ⟨x,hxD⟩ := ha.symm
  exact mem_componentDomain.mpr ⟨hy,(SimpleGraph.ConnectedComponent.sound H.reachable).trans hxc⟩

theorem componentDomain_connected {D : Finset V}
    (c : (G.induce (↑D : Set V)).ConnectedComponent) :
    (G.induce (↑(componentDomain G D c) : Set V)).Connected := by
  let H := G.induce (↑D : Set V)
  let C := componentDomain G D c
  let f : c.toSimpleGraph →g G.induce (↑C : Set V) :=
    ⟨fun x => ⟨x.val.val, mem_componentDomain.mpr ⟨x.val.property,x.property⟩⟩,fun h => h⟩
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨hx,hxc⟩ := mem_componentDomain.mp x.property
    exact ⟨⟨⟨x.val,hx⟩,hxc⟩,Subtype.ext rfl⟩
  exact c.connected_toSimpleGraph.map f hs

theorem componentDomain_partition {D : Finset V}
    [Fintype (G.induce (↑D : Set V)).ConnectedComponent] :
    Finset.univ.biUnion (componentDomain G D) = D := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact (mem_componentDomain.mp hx).choose
  · intro hx
    exact Finset.mem_biUnion.mpr ⟨(G.induce (↑D : Set V)).connectedComponentMk ⟨x,hx⟩,
      Finset.mem_univ _,mem_componentDomain.mpr ⟨hx,rfl⟩⟩

theorem componentDomain_disjoint {D : Finset V}
    {c c' : (G.induce (↑D : Set V)).ConnectedComponent} (h : c≠c') :
    Disjoint (componentDomain G D c) (componentDomain G D c') := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨hxD,hxc⟩ := mem_componentDomain.mp hx
  obtain ⟨hyD,hyc⟩ := mem_componentDomain.mp hy
  exact h (hxc.symm.trans hyc)

/-- Assemble the local crossing inequalities using the actual connected
components of the residual graph. -/
theorem residual_maximal_crossing_budget (hG : G.IsAcyclic)
    {W L : Finset V} {w : V} (hw : w∈W)
    (hL : MaximalIndependent G L)
    (hmiss : ∀ x∈L, x∉W → G.Adj w x)
    (hdegree : ∀ x∉W, ∃ y z, y≠z ∧ G.Adj x y ∧ G.Adj x z) :
    ∃ B, MaximalIn G Wᶜ B ∧
      B.card+Nat.card (G.induce (↑(Wᶜ : Finset V) : Set V)).ConnectedComponent≤
      (crossingEdges G W).card := by
  classical
  let D := Wᶜ
  let H := G.induce (↑D : Set V)
  letI : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let C := componentDomain G D
  have hW (c : H.ConnectedComponent) : Disjoint (C c) W := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxW
    exact (Finset.mem_compl.mp (mem_componentDomain.mp hx).choose) hxW
  have hdis : ((↑(Finset.univ : Finset H.ConnectedComponent)) : Set H.ConnectedComponent).PairwiseDisjoint C :=
    fun _ _ _ _ h => componentDomain_disjoint h
  have hno (i j : H.ConnectedComponent) (hij : i≠j) (x : V) (hx : x∈C i)
      (y : V) (hy : y∈C j) : ¬ G.Adj x y := by
    intro ha
    exact Finset.disjoint_left.mp (componentDomain_disjoint hij)
      hx (componentDomain_closed hy (mem_componentDomain.mp hx).choose ha.symm)
  have hl (c : H.ConnectedComponent) : ∃ B, MaximalIn G (C c) B ∧
      B.card+1≤(crossingBetween G W (C c)).card :=
    residual_component_crossing_budget hG hw (hW c) (componentDomain_connected c)
      (fun x hx y hy => componentDomain_closed hx (Finset.mem_compl.mpr hy)) hL hmiss
      (fun x hx => hdegree x (Finset.mem_compl.mp (mem_componentDomain.mp hx).choose))
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  exact crossing_partition_residual_maximal (Finset.univ : Finset H.ConnectedComponent) C
    componentDomain_partition hdis (fun i _ => hW i)
    (fun i _ j _ hij => hno i j hij) (fun i _ => hl i)

#print axioms residual_maximal_crossing_budget

end HTTrees
