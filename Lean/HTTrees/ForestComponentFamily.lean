module

public import HTTrees.ForestComponentRanks
public import HTTrees.ForestStarGraph

@[expose] public section

namespace HTTrees.ForestAnalytic

open scoped BigOperators

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- Iterated factorization for a finite collection of disjoint induced
components having no cross edges. The normalization is additive. -/
theorem forestH_disconnected_family (G : SimpleGraph V) (s : Finset I)
    (B : I → Finset V) (m : I → ℤ)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (ha : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, ¬ G.Adj u v) :
    forestH G (s.biUnion B) (∑ i ∈ s,m i) = ∏ i ∈ s,forestH G (B i) (m i) := by
  induction s using Finset.induction_on with
  | empty => simp [forestH,scaleAt,independenceSeries_empty]
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi,Finset.prod_insert hi]
    have hdis : Disjoint (B i) (s.biUnion B) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx'
      exact (Finset.disjoint_left.mp (hd i (Finset.mem_insert_self _ _)
        j (Finset.mem_insert_of_mem hj) (fun e => hi (e.symm ▸ hj)))) hx hxj
    have hno : ∀ u ∈ B i, ∀ v ∈ s.biUnion B, ¬ G.Adj u v := by
      intro u hu v hv
      obtain ⟨j,hj,hv'⟩ := Finset.mem_biUnion.mp hv
      exact ha i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun e => hi (e.symm ▸ hj)) u hu v hv'
    rw [forestH_disjoint_union G hdis hno,ih]
    · exact fun a h₁ b h₂ => hd a (Finset.mem_insert_of_mem h₁) b (Finset.mem_insert_of_mem h₂)
    · exact fun a h₁ b h₂ => ha a (Finset.mem_insert_of_mem h₁) b (Finset.mem_insert_of_mem h₂)

#print axioms forestH_disconnected_family

end HTTrees.ForestAnalytic
