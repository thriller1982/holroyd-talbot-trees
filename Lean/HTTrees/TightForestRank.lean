module

public import HTTrees.ForestComponentRanks

@[expose] public section

namespace HTTrees

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

noncomputable def tightForestRank (G : SimpleGraph V) (D : Finset V) : ℕ :=
  (exists_tight_rank G D).choose

theorem tightForestRank_isMin (G : SimpleGraph V) (D : Finset V) :
    MinRankOn G D (tightForestRank G D) := (exists_tight_rank G D).choose_spec.1

theorem tightForestRank_witness (G : SimpleGraph V) (D : Finset V) :
    ∃ B, MaximalIn G D B ∧ B.card=tightForestRank G D := (exists_tight_rank G D).choose_spec.2

theorem le_tightForestRank {G : SimpleGraph V} {D : Finset V} {k : ℕ}
    (h : MinRankOn G D k) : k≤tightForestRank G D := by
  obtain ⟨B,hB,e⟩ := tightForestRank_witness G D
  exact (h B hB).trans_eq e

theorem tightForestRank_empty (G : SimpleGraph V) : tightForestRank G ∅=0 := by
  obtain ⟨B,hB,h⟩ := tightForestRank_witness G ∅
  have E := Finset.subset_empty.mp hB.1
  simpa [E] using h.symm

theorem tightForestRank_erase_le_loss (G : SimpleGraph V) (D : Finset V) (x : V) :
    tightForestRank G D ≤ tightForestRank G (D.erase x)+1 :=
  by have h := le_tightForestRank ((tightForestRank_isMin G D).erase x); omega

theorem tightForestRank_closed_le_loss (G : SimpleGraph V) (D : Finset V) {x : V} (hx : x∈D) :
    tightForestRank G D ≤ tightForestRank G (outsideClosed G D x)+1 :=
  by have h := le_tightForestRank ((tightForestRank_isMin G D).outsideClosed hx); omega

theorem tightForestRank_disjoint_union (G : SimpleGraph V) {D E : Finset V}
    (hd : Disjoint D E) (hn : ∀ x∈D, ∀ y∈E, ¬ G.Adj x y) :
    tightForestRank G (D∪E) = tightForestRank G D + tightForestRank G E := by
  apply le_antisymm
  · obtain ⟨B,hB,hBk⟩ := tightForestRank_witness G D
    obtain ⟨C,hC,hCk⟩ := tightForestRank_witness G E
    have H := tightForestRank_isMin G (D∪E) _ (hB.union_of_disconnected hC hn)
    rwa [Finset.card_union_of_disjoint (hd.mono hB.1 hC.1),hBk,hCk] at H
  · apply le_tightForestRank
    intro B hB
    obtain ⟨h₁,h₂⟩ := hB.inter_of_disconnected hn
    have E₁ : B∩D ∪ B∩E = B := by rw [← Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr hB.1]
    have H := Finset.card_union_of_disjoint (hd.mono Finset.inter_subset_right Finset.inter_subset_right :
      Disjoint (B∩D) (B∩E))
    rw [E₁] at H
    exact (Nat.add_le_add (tightForestRank_isMin G D _ h₁) (tightForestRank_isMin G E _ h₂)).trans_eq H.symm

theorem tightForestRank_biUnion (G : SimpleGraph V) {I : Type*} (S : Finset I) (D : I → Finset V)
    (hd : ∀ i∈S, ∀ j∈S, i≠j → Disjoint (D i) (D j))
    (hn : ∀ i∈S, ∀ j∈S, i≠j → ∀ x∈D i, ∀ y∈D j, ¬ G.Adj x y) :
    tightForestRank G (S.biUnion D) = ∑ i∈S,tightForestRank G (D i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tightForestRank_empty]
  | @insert i S hi ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert hi,tightForestRank_disjoint_union,ih]
    · exact fun p hp q hq => hd p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq)
    · exact fun p hp q hq => hn p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq)
    · apply Finset.disjoint_left.mpr
      intro x hx h'
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp h'
      exact Finset.disjoint_left.mp (hd i (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))) hx hxj
    · intro x hx y hy
      obtain ⟨j,hj,hyj⟩ := Finset.mem_biUnion.mp hy
      exact hn i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj)) x hx y hyj

#print axioms tightForestRank_biUnion

end HTTrees
