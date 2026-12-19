module

public import HTTrees.Statement
public import HTTrees.ForestInducedTransfer

@[expose] public section

namespace HTTrees

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

theorem graphIso_map_univ (f : G ≃g H) :
    (Finset.univ : Finset V).map f.toEquiv.toEmbedding=Finset.univ := by
  ext v
  constructor
  · intro _; exact Finset.mem_univ _
  · intro _
    exact Finset.mem_map.mpr ⟨f.symm v,Finset.mem_univ _,f.apply_symm_apply v⟩

theorem graphIso_maxStar_le (f : G ≃g H) (r : ℕ) : maxStar G r≤maxStar H r := by
  apply Finset.sup_le
  intro v hv
  have E : ((star G r v).image (fun A => A.map f.toEquiv.toEmbedding))⊆star H r (f v) := by
    intro S h
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hC,hI,hV⟩ := mem_star.mp hA
    exact mem_star.mpr ⟨(Finset.card_map _).trans hC,
      (independent_map_embedding f.toEmbedding A).mpr hI,Finset.mem_map.mpr ⟨v,hV,rfl⟩⟩
  have L := Finset.card_le_card E
  rw [Finset.card_image_of_injective _ (Finset.map_injective f.toEquiv.toEmbedding)] at L
  exact L.trans (Finset.le_sup (f:=fun y => (star H r y).card) (Finset.mem_univ _))

theorem graphIso_maxStar (f : G ≃g H) (r : ℕ) : maxStar G r=maxStar H r :=
  le_antisymm (graphIso_maxStar_le f r) (graphIso_maxStar_le f.symm r)

theorem graphIso_inRange (f : G ≃g H) {r : ℕ} (h : InRange G r) : InRange H r := by
  refine ⟨h.1,?_⟩
  intro B hB
  have M := maximalIn_univ_iff.mpr hB
  rw [← graphIso_map_univ f] at M
  obtain ⟨A,_,rfl⟩ := Finset.subset_map_iff.mp M.1
  have hA := (maximalIn_map_embedding f.toEmbedding Finset.univ A).mp M
  rw [Finset.card_map]
  exact h.2 A (maximalIn_univ_iff.mp hA)

theorem graphIso_transport_family (f : G ≃g H) {r : ℕ} {F : Finset (Finset V)}
    (hF : UniformIndependent G r F) (hI : Intersecting F) :
    ∃ B : Finset (Finset W), B.card=F.card ∧ UniformIndependent H r B ∧ Intersecting B := by
  let e := f.toEquiv.toEmbedding
  let B := F.image (fun A => A.map e)
  refine ⟨B,Finset.card_image_of_injective _ (Finset.map_injective e),?_,?_⟩
  · intro A hA
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hA
    exact ⟨(Finset.card_map _).trans (hF T hT).1,(independent_map_embedding f.toEmbedding T).mpr (hF T hT).2⟩
  · intro A hA C hC hne
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨v,hv,hu⟩ := hI T hT U hU (fun e => hne (e ▸ rfl))
    exact ⟨f v,Finset.mem_map.mpr ⟨v,hv,rfl⟩,
      Finset.mem_map.mpr ⟨v,hu,rfl⟩⟩

theorem tree_range_transfer_from_fin (p : ℕ→Prop)
    (h : ∀ {n r : ℕ} {G : SimpleGraph (Fin n)} {F : Finset (Finset (Fin n))},
      G.IsTree → InRange G r → p r → UniformIndependent G r F → Intersecting F → F.card≤maxStar G r)
    {r : ℕ} {F : Finset (Finset V)} (hG : G.IsTree) (hr : InRange G r) (hp : p r)
    (hF : UniformIndependent G r F) (hI : Intersecting F) : F.card≤maxStar G r := by
  let e := Fintype.equivFin V
  let G' := G.comap e.symm
  let f : G' ≃g G := ⟨e.symm,by rfl⟩
  obtain ⟨B,hB,hBF,hBI⟩ := graphIso_transport_family f.symm hF hI
  have E := h (f.isTree_iff.mpr hG) (graphIso_inRange f.symm hr) hp hBF hBI
  rwa [graphIso_maxStar f,hB] at E

#print axioms tree_range_transfer_from_fin

end HTTrees
