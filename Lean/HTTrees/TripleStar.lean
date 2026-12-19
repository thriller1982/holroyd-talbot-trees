module

public import HTTrees.TripleFamilies

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Every bad pair is the underlying two-element set of a graph edge. -/
theorem badPairs_card_le_edges (G : SimpleGraph V) [Fintype G.edgeSet] (D : Finset V) :
    (by classical exact ((D.powersetCard 2).filter (fun s => ¬ Independent G s)).card)
      ≤ G.edgeFinset.card := by
  classical
  have hsub : ((D.powersetCard 2).filter fun s => ¬ Independent G s) ⊆
      G.edgeFinset.image Sym2.toFinset := by
    intro s hs
    have hn := (Finset.mem_filter.mp hs).2
    rw [show Independent G s ↔ (↑s : Set V).Pairwise (fun a b => ¬ G.Adj a b) from Iff.rfl] at hn
    unfold Set.Pairwise at hn
    push Not at hn
    obtain ⟨u, hu, v, hv, huv, he⟩ := hn
    have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
    have heq : ({u, v} : Finset V) = s := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
      · simp [huv, hc]
    exact Finset.mem_image.mpr ⟨s(u,v), SimpleGraph.mem_edgeFinset.mpr he,
      Sym2.toFinset_mk_eq.trans heq⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem card_pairs_nonneighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hv : G.degree v = 1) :
    ((Finset.univ : Finset V).filter fun u => u ≠ v ∧ ¬ G.Adj v u).card =
      Fintype.card V - 2 := by
  have hh : (G.neighborFinset v).card = 1 := hv
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hh
  have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp (by simp [hw])
  have heq : ((Finset.univ : Finset V).filter fun u => u ≠ v ∧ ¬ G.Adj v u) =
      Finset.univ \ {v, w} := by
    ext u
    simp [← SimpleGraph.mem_neighborFinset, hw]
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  simp [hadj.ne]

theorem rankThree_star_lower {G : SimpleGraph V} (hG : G.IsTree)
    (hn : 12 ≤ Fintype.card V) :
    ∃ v, 3 * (Fintype.card V - 2) ≤ (star G 3 v).card := by
  classical
  let inst : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let instAdj : DecidableRel G.Adj := Classical.decRel _
  obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
  refine ⟨v, ?_⟩
  let D := (Finset.univ : Finset V).filter fun u => u ≠ v ∧ ¬ G.Adj v u
  let P := D.powersetCard 2
  let K := P.filter (Independent G)
  have hc : D.card = Fintype.card V - 2 := card_pairs_nonneighbors G v hv
  have hp : P.card = (Fintype.card V - 2).choose 2 := by
    rw [show P = D.powersetCard 2 from rfl, Finset.card_powersetCard, hc]
  have edges := hG.card_edgeFinset
  have hbad := badPairs_card_le_edges G D
  have hsplit := Finset.card_filter_add_card_filter_not (s := P) (p := Independent G)
  have hK : 3 * (Fintype.card V - 2) ≤ K.card := by
    change (P.filter fun s => ¬ Independent G s).card ≤ G.edgeFinset.card at hbad
    change K.card + (P.filter fun s => ¬ Independent G s).card = P.card at hsplit
    let m := Fintype.card V - 2
    have hm : 10 ≤ m := by dsimp [m]; omega
    have hmul := Nat.mul_le_mul_right m (show 9 ≤ m - 1 by omega)
    have hchoose := Nat.two_mul_choose_two m
    rw [Nat.mul_comm m (m - 1)] at hchoose
    change P.card = m.choose 2 at hp
    change 3 * m ≤ K.card
    have hnm : Fintype.card V = m + 2 := by dsimp [m]; omega
    omega
  apply hK.trans
  apply Finset.card_le_card_of_injOn (fun s => insert v s)
  · intro s hs
    obtain ⟨hP, hI⟩ := Finset.mem_filter.mp hs
    obtain ⟨hD, hC⟩ := Finset.mem_powersetCard.mp hP
    have hall (u : V) (hu : u ∈ s) : u ≠ v ∧ ¬ G.Adj v u :=
      (Finset.mem_filter.mp (hD hu)).2
    have hvS : v ∉ s := fun he => (hall v he).1 rfl
    refine mem_star.mpr ⟨by rw [Finset.card_insert_of_notMem hvS, hC], ?_, by simp⟩
    change ((↑(insert v s) : Set V)).Pairwise (fun u w => ¬ G.Adj u w)
    rw [Finset.coe_insert]
    exact hI.insert fun u hu _ => ⟨(hall u hu).2, fun he => (hall u hu).2 he.symm⟩
  · intro a ha b hb he
    have no_v {s : Finset V} (hs : s ∈ K) : v ∉ s := by
      intro hx
      have h := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1 hx
      exact (Finset.mem_filter.mp h).2.1 rfl
    have hh := congrArg (fun s : Finset V => s.erase v) he
    simpa [Finset.erase_insert, no_v ha, no_v hb] using hh

#print axioms rankThree_star_lower

end HTTrees
