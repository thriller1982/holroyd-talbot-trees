module

public import HTTrees.TreeCrossingBudget
public import HTTrees.ForestThreeIsolatesBound

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem forest_external_adj_unique_on_path (hG : G.IsAcyclic)
    {w u v : V} {p : G.Walk u v} (hp : p.IsPath) (hw : w∉p.support)
    (hu : G.Adj w u) (hv : G.Adj w v) : u=v := by
  let q := SimpleGraph.Walk.cons hu p
  have Hq : q.IsPath := hp.cons hw
  have HV : v∈q.support := by simp [q]
  have E := hG.eq_snd_of_adj_start Hq hv HV
  simpa [q] using E.symm

/-- A set of interior vertices sharing one hub must have that hub and a
different second neighbor for each of its members. -/
theorem forest_interior_vertices_card (hG : G.IsAcyclic)
    {C I : Finset V} (hIC : I⊆C) {z : V} (hzC : z∈C) (hzI : z∉I)
    (hIz : ∀ x∈I, G.Adj z x)
    (h2 : ∀ x∈I, ∃ y∈C, y≠z ∧ G.Adj x y) :
    2*I.card+1≤C.card := by
  classical
  have H (x : I) := h2 x.val x.property
  choose f hfC hfz hxf using H
  have hfi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have Hzy : G.Adj y.val (f x) := he ▸ hxf y
    exact forest_unique_common_neighbor hG (hfz x).symm
      (hIz x.val x.property) (hxf x) (hIz y.val y.property) Hzy
  let F : Finset V := Finset.univ.image f
  have hF : F.card=I.card := by
    rw [Finset.card_image_of_injective _ hfi,Finset.card_univ,Fintype.card_coe]
  have Hd : Disjoint (insert z I) F := by
    apply Finset.disjoint_left.mpr
    intro y hy hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
    rcases Finset.mem_insert.mp hy with h | h
    · exact hfz x h
    · have hnx : x.val≠f x := (hxf x).ne
      exact ForestAnalytic.forest_distinct_neighbors_not_adj hG (hIz x.val x.property)
        (hIz (f x) h) hnx (hxf x)
  have hsub : insert z I∪F⊆C := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_insert.mp hx).elim (fun h => h.symm ▸ hzC) (fun h => hIC h)
    · obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      exact hfC y
  have Hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint Hd,Finset.card_insert_of_notMem hzI,hF] at Hc
  omega

noncomputable def crossingBetween (G : SimpleGraph V) (W C : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => ∃ x∈C, ∃ y∈W, e=s(x,y))

theorem mem_crossingBetween {W C : Finset V} {x y : V} (hx : x∈C) (hy : y∈W)
    (ha : G.Adj x y) : s(x,y)∈crossingBetween G W C := by
  classical
  exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ha,⟨x,hx,y,hy,rfl⟩⟩

/-- Each vertex with an external neighbor contributes a distinct crossing
edge because the two vertex sides are disjoint. -/
theorem crossingBetween_card_ge_exposed {W C S : Finset V}
    (hCW : Disjoint C W) (hS : S⊆C)
    (h : ∀ x∈S, ∃ y∈W, G.Adj x y) :
    S.card≤(crossingBetween G W C).card := by
  classical
  have H (x : S) := h x.val x.property
  choose f hfW hxf using H
  let M (x : S) : Sym2 V := s(x.val,f x)
  have HM : Function.Injective M := by
    intro x y hh
    change s(x.val,f x)=s(y.val,f y) at hh
    rcases Sym2.eq_iff.mp hh with h | h
    · exact Subtype.ext h.1
    · exact False.elim (Finset.disjoint_left.mp hCW (hS x.property) (h.1.symm ▸ hfW y))
  have hs : Finset.univ.image M⊆crossingBetween G W C := by
    intro e he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    exact mem_crossingBetween (hS x.property) (hfW x) (hxf x)
  have H := Finset.card_le_card hs
  rwa [Finset.card_image_of_injective _ HM,Finset.card_univ,Fintype.card_coe] at H

noncomputable def interiorVertices (G : SimpleGraph V) (W C : Finset V) : Finset V := by
  classical
  exact C.filter (fun x => ¬ ∃ y∈W, G.Adj x y)

theorem mem_interiorVertices {W C : Finset V} {x : V} :
    x∈interiorVertices G W C ↔ x∈C ∧ ¬ ∃ y∈W, G.Adj x y := by
  classical
  exact Finset.mem_filter

/-- Local component estimate in the nontrivial case. The hypotheses on
interior vertices are separated from the connected-component argument. -/
theorem crossingBetween_component_budget (hG : G.IsAcyclic)
    {W C : Finset V} (hCW : Disjoint C W) (hc : 2≤C.card)
    (hinside :
      let I := interiorVertices G W C
      I.Nonempty → ∃ z∈C, z∉I ∧
        (∀ x∈I, G.Adj z x) ∧ (∀ x∈I, ∃ y∈C, y≠z ∧ G.Adj x y)) :
    C.card/2+1≤(crossingBetween G W C).card := by
  classical
  let S := C.filter (fun x => ∃ y∈W, G.Adj x y)
  let I := interiorVertices G W C
  have HE : S.card+I.card=C.card := Finset.card_filter_add_card_filter_not ..
  have H : S.card≤(crossingBetween G W C).card := crossingBetween_card_ge_exposed (G:=G) hCW (S:=S) (Finset.filter_subset _ _)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  by_cases hi : I.Nonempty
  · obtain ⟨z,hz,hzI,hIz,h2⟩ := hinside hi
    have HI : 2*I.card+1≤C.card := forest_interior_vertices_card hG
      (fun _ hx => (mem_interiorVertices.mp hx).1) hz hzI hIz h2
    omega
  · have E : I.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hi)
    omega

#print axioms forest_external_adj_unique_on_path
#print axioms crossingBetween_component_budget

end HTTrees
