module

public import HTTrees.ExteriorMask
public import HTTrees.TreePostorderBoundary
public import HTTrees.TreeComponentPartition

@[expose] public section

namespace HTTrees.Exterior

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

/-- Masking any outside set leaves each inside component unchanged,
or deletes precisely its one possible boundary vertex. -/
theorem mask_component_eq_or_erase {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    {S C D B : Finset V} (hS : Independent G S) (hSC : S⊆C)
    (hpost : ∀ x∈C, x∉S → ∀ y, G.dist r x < G.dist r y → y∈C)
    (hB : B⊆D \ C) (c : (G.induce (↑(D∩C) : Set V)).ConnectedComponent) :
    let A := componentDomain G (D∩C) c
    let A' := A∩maskedDomain G D C B
    A'=A ∨ ∃ x∈A, A'=A.erase x := by
  classical
  dsimp only
  let A := componentDomain G (D∩C) c
  let A' := A∩maskedDomain G D C B
  change A'=A ∨ ∃ x∈A, A'=A.erase x
  have H (x : V) (hx : x∈A) (hn : x∉A') : ∃ y∈B, G.Adj x y := by
    have hDC := Finset.mem_inter.mp (mem_componentDomain.mp hx).choose
    by_contra hb
    exact hn (Finset.mem_inter.mpr ⟨hx,mem_maskedDomain.mpr
      ⟨hDC.1,hDC.2,fun y hy ha => hb ⟨y,hy,ha⟩⟩⟩)
  by_cases he : A'=A
  · exact Or.inl he
  · have hss : A'⊂A := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,he⟩
    obtain ⟨x,hx,hxn⟩ := Finset.exists_of_ssubset hss
    refine Or.inr ⟨x,hx,?_⟩
    obtain ⟨b,hb,hxb⟩ := H x hx hxn
    have hbn := (Finset.mem_sdiff.mp (hB hb)).2
    ext y
    rw [Finset.mem_erase]
    constructor
    · intro hy
      exact ⟨fun e => hxn (e ▸ hy),Finset.inter_subset_left hy⟩
    · rintro ⟨hxy,hy⟩
      by_contra hy'
      obtain ⟨b',hb',hyb⟩ := H y hy hy'
      have hbn' := (Finset.mem_sdiff.mp (hB hb')).2
      let f : G.induce (↑A : Set V) →g G := ⟨Subtype.val, fun h => h⟩
      obtain ⟨p,hp,_⟩ := (componentDomain_connected c).exists_path_of_dist ⟨x,hx⟩ ⟨y,hy⟩
      apply hxy
      symm
      exact postorder_support_boundary_unique hG r hS hSC hpost (p.map f) (hp.map Subtype.val_injective)
        (fun z hz => by
          rw [SimpleGraph.Walk.support_map] at hz
          obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
          exact (Finset.mem_inter.mp (mem_componentDomain.mp w.property).choose).2)
        hbn hbn' hxb hyb

theorem masked_component_two_proper_eq {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    {S C D B B' : Finset V} (hS : Independent G S) (hSC : S⊆C)
    (hpost : ∀ x∈C, x∉S → ∀ y, G.dist r x < G.dist r y → y∈C)
    (hB : B⊆D \ C) (hB' : B'⊆D \ C)
    (c : (G.induce (↑(D∩C) : Set V)).ConnectedComponent)
    {x y : V} (hx : x∈componentDomain G (D∩C) c) (hy : y∈componentDomain G (D∩C) c)
    (hxB : x∉maskedDomain G D C B) (hyB : y∉maskedDomain G D C B') : x=y := by
  classical
  let A := componentDomain G (D∩C) c
  have H (x : V) (hx : x∈A) (F : Finset V) (hn : x∉maskedDomain G D C F) :
      ∃ y∈F, G.Adj x y := by
    have hDC := Finset.mem_inter.mp (mem_componentDomain.mp hx).choose
    by_contra hb
    exact hn (mem_maskedDomain.mpr ⟨hDC.1,hDC.2,fun y hy ha => hb ⟨y,hy,ha⟩⟩)
  obtain ⟨v,hv,hxv⟩ := H x hx B hxB
  obtain ⟨w,hw,hyw⟩ := H y hy B' hyB
  let f : G.induce (↑A : Set V) →g G := ⟨Subtype.val, fun h => h⟩
  obtain ⟨p,hp,_⟩ := (componentDomain_connected c).exists_path_of_dist ⟨x,hx⟩ ⟨y,hy⟩
  exact postorder_support_boundary_unique hG r hS hSC hpost (p.map f) (hp.map Subtype.val_injective)
    (fun z hz => by
      rw [SimpleGraph.Walk.support_map] at hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact (Finset.mem_inter.mp (mem_componentDomain.mp w.property).choose).2)
    (Finset.mem_sdiff.mp (hB hv)).2 (Finset.mem_sdiff.mp (hB' hw)).2 hxv hyw

#print axioms mask_component_eq_or_erase
#print axioms masked_component_two_proper_eq

end HTTrees.Exterior
