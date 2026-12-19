module

public import HTTrees.ForestIndependentCounts
public import HTTrees.TripleStar

@[expose] public section

namespace HTTrees.Exterior


variable {V : Type*} [LinearOrder V] [Fintype V]

omit [Fintype V] in
theorem degreeFaces_one_card (G : SimpleGraph V) (D : Finset V) :
    (degreeFaces G D 1).card=D.card := by
  classical
  have E : degreeFaces G D 1=D.image (fun v => {v}) := by
    ext s
    rw [mem_degreeFaces,Finset.mem_image]
    constructor
    · rintro ⟨hD,_,hc⟩
      obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨v,hD (by simp),rfl⟩
    · rintro ⟨v,hv,rfl⟩
      refine ⟨Finset.singleton_subset_iff.mpr hv,?_,by simp⟩
      change ((↑({v} : Finset V) : Set V)).Pairwise _
      simp
  rw [E,Finset.card_image_of_injective]
  exact fun a b h => Finset.singleton_inj.mp h

theorem toFinset_injective_on_edges (G : SimpleGraph V) [Fintype G.edgeSet] :
    Set.InjOn (Sym2.toFinset : Sym2 V → Finset V) ↑G.edgeFinset := by
  intro u hu v hv h
  induction u using Sym2.ind with
  | mk a b =>
    induction v using Sym2.ind with
    | mk c d =>
      have ab := (SimpleGraph.mem_edgeFinset.mp hu).ne
      have cd := (SimpleGraph.mem_edgeFinset.mp hv).ne
      rw [Sym2.toFinset_mk_eq,Sym2.toFinset_mk_eq] at h
      rw [Sym2.eq_iff]
      have E : a=c ∨ a=d := Finset.mem_insert.mp (h ▸ Finset.mem_insert_self a ({b}:Finset V)) |>.imp_right Finset.mem_singleton.mp
      have F : b=c ∨ b=d := Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) |>.imp_right Finset.mem_singleton.mp
      grind

theorem degreeFaces_two_add_edges (G : SimpleGraph V) [Fintype G.edgeSet] :
    (degreeFaces G Finset.univ 2).card+G.edgeFinset.card=(Fintype.card V).choose 2 := by
  classical
  let S := (Finset.univ : Finset V).powersetCard 2
  have E : degreeFaces G Finset.univ 2=S.filter (Independent G) := by
    ext s
    simp [S,mem_degreeFaces,and_comm]
  have F : (S.filter fun s => ¬ Independent G s)=G.edgeFinset.image Sym2.toFinset := by
    apply Finset.Subset.antisymm
    · intro s hs
      have hn := (Finset.mem_filter.mp hs).2
      change ¬((↑s : Set V).Pairwise (fun a b => ¬ G.Adj a b)) at hn
      unfold Set.Pairwise at hn
      push Not at hn
      obtain ⟨u,hu,v,hv,huv,he⟩ := hn
      have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
      have heq : ({u,v} : Finset V)=s := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩
        · simp [huv,hc]
      exact Finset.mem_image.mpr ⟨s(u,v),SimpleGraph.mem_edgeFinset.mpr he,Sym2.toFinset_mk_eq.trans heq⟩
    · intro s hs
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
      induction e using Sym2.ind with
      | mk a b =>
        have ab := SimpleGraph.mem_edgeFinset.mp he
        rw [Sym2.toFinset_mk_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [ab.ne]⟩,
          fun hi => hi (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ab.ne ab⟩
  have K := Finset.card_filter_add_card_filter_not (s:=S) (p:=Independent G)
  rwa [← E,F,Finset.card_image_of_injOn (toFinset_injective_on_edges G),Finset.card_powersetCard,Finset.card_univ] at K

theorem tree_degreeFaces_two {G : SimpleGraph V} (hG : G.IsTree) :
    (degreeFaces G Finset.univ 2).card=(Fintype.card V).choose 2-(Fintype.card V-1) := by
  classical
  have E := degreeFaces_two_add_edges G
  have K := hG.card_edgeFinset
  omega

#print axioms tree_degreeFaces_two

end HTTrees.Exterior
