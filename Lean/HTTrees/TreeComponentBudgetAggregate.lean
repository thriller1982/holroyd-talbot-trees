module

public import HTTrees.TreeLocalCrossing
public import HTTrees.ForestComponentRanks

@[expose] public section

namespace HTTrees

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}

theorem MaximalIn.biUnion_of_partition (D : Finset I) (C B : I → Finset V)
    (hB : ∀ i∈D, MaximalIn G (C i) (B i))
    (hno : ∀ i∈D, ∀ j∈D, i≠j → ∀ x∈C i, ∀ y∈C j, ¬ G.Adj x y) :
    MaximalIn G (D.biUnion C) (D.biUnion B) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hxB⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨i,hi,(hB i hi).1 hxB⟩
  · intro x hx y hy hxy
    obtain ⟨i,hi,hxB⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,hyB⟩ := Finset.mem_biUnion.mp hy
    by_cases h : i=j
    · subst j
      exact (hB i hi).2.1 hxB hyB hxy
    · exact hno i hi j hj h x ((hB i hi).1 hxB) y ((hB j hj).1 hyB)
  · intro x hx hn
    obtain ⟨i,hi,hxC⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y,hy,hxy⟩ := (hB i hi).2.2 x hxC (fun e => hn (Finset.mem_biUnion.mpr ⟨i,hi,e⟩))
    exact ⟨y,Finset.mem_biUnion.mpr ⟨i,hi,hy⟩,hxy⟩

theorem crossingBetween_le_crossingEdges {W C : Finset V} (h : Disjoint C W) :
    crossingBetween G W C ⊆ crossingEdges G W := by
  classical
  intro e he
  obtain ⟨hedge,x,hx,y,hy,rfl⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨hedge,?_,?_⟩
  · intro hn
    exact Finset.disjoint_left.mp h hx (hn (by simp))
  · intro hn
    exact (Finset.mem_compl.mp (hn (by simp))) hy

theorem crossingBetween_disjoint_of_domains {W C E : Finset V}
    (hC : Disjoint C W) (hCE : Disjoint C E) :
    Disjoint (crossingBetween G W C) (crossingBetween G W E) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e h1 h2
  obtain ⟨_,x,hx,y,hy,rfl⟩ := Finset.mem_filter.mp h1
  obtain ⟨_,u,hu,v,hv,he⟩ := Finset.mem_filter.mp h2
  rcases Sym2.eq_iff.mp he with h | h
  · exact Finset.disjoint_left.mp hCE hx (h.1.symm ▸ hu)
  · exact Finset.disjoint_left.mp hC hx (h.1.symm ▸ hv)

theorem crossing_partition_residual_maximal {W : Finset V} (D : Finset I) (C : I → Finset V)
    (hpart : D.biUnion C = Wᶜ)
    (hdis : (↑D : Set I).PairwiseDisjoint C)
    (hW : ∀ i∈D, Disjoint (C i) W)
    (hno : ∀ i∈D, ∀ j∈D, i≠j → ∀ x∈C i, ∀ y∈C j, ¬ G.Adj x y)
    (hbudget : ∀ i∈D, ∃ B, MaximalIn G (C i) B ∧ B.card+1≤(crossingBetween G W (C i)).card) :
    ∃ B, MaximalIn G Wᶜ B ∧ B.card+D.card≤(crossingEdges G W).card := by
  classical
  have H (i : I) : ∃ B, i∈D → MaximalIn G (C i) B ∧ B.card+1≤(crossingBetween G W (C i)).card := by
    by_cases hi : i∈D
    · obtain ⟨B,hB,hN⟩ := hbudget i hi
      exact ⟨B,fun _ => ⟨hB,hN⟩⟩
    · exact ⟨∅,fun h => False.elim (hi h)⟩
  choose B hB using H
  refine ⟨D.biUnion B,hpart ▸ MaximalIn.biUnion_of_partition D C B (fun i hi => (hB i hi).1) hno,?_⟩
  let K i := crossingBetween G W (C i)
  have HB : (↑D : Set I).PairwiseDisjoint B := by
    intro i hi j hj hn
    exact (hdis hi hj hn).mono (hB i hi).1.1 (hB j hj).1.1
  have HK : (↑D : Set I).PairwiseDisjoint K := by
    intro i hi j hj hn
    exact crossingBetween_disjoint_of_domains (hW i hi) (hdis hi hj hn)
  have hK : D.biUnion K⊆crossingEdges G W := by
    intro e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact crossingBetween_le_crossingEdges (hW i hi) he
  have HS : (∑ i∈D, ((B i).card+1))≤∑ i∈D, (K i).card :=
    Finset.sum_le_sum (fun i hi => (hB i hi).2)
  have E : (∑ _i ∈ D, (1 : ℕ))=D.card := by simp
  rw [Finset.sum_add_distrib,E,← Finset.card_biUnion HB,
    ← Finset.card_biUnion HK] at HS
  exact HS.trans (Finset.card_le_card hK)

#print axioms crossing_partition_residual_maximal

end HTTrees
