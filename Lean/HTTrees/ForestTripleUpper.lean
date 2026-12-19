module

public import HTTrees.ForestLowEdgeCoefficients

@[expose] public section

namespace HTTrees.Exterior

open Finset

/-- Two-term inclusion-exclusion bound for a uniform indexed collection
whose distinct members overlap in at most one element. -/
theorem card_mul_le_biUnion_add_choose_two {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (S : Finset ι) (f : ι→Finset α) (m : ℕ)
    (hcard : ∀ i∈S,(f i).card=m)
    (hpair : ∀ i∈S,∀ j∈S,i≠j → ((f i)∩(f j)).card≤1) :
    S.card*m≤(S.biUnion f).card+S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have H := ih (fun j hj => hcard j (mem_insert_of_mem hj))
      (fun a ha b hb => hpair a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    have R : f i∩S.biUnion f=S.biUnion (fun j => f i∩f j) := by
      ext a
      simp only [mem_inter,mem_biUnion]
      tauto
    have B : (f i∩S.biUnion f).card≤S.card := by
      rw [R]
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ j∈S,(1:ℕ) := sum_le_sum (fun j hj => hpair i (mem_insert_self _ _) j
          (mem_insert_of_mem hj) (fun e => hi (e ▸ hj)))
        _ = S.card := by simp
    have E := card_union_add_card_inter (f i) (S.biUnion f)
    rw [hcard i (mem_insert_self _ _)] at E
    rw [card_insert_of_notMem hi,biUnion_insert,Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_mul,one_mul]
    change S.card*m+m≤(f i∪S.biUnion f).card+(S.card+S.card.choose 2)
    omega

variable {V : Type*} [LinearOrder V] [Fintype V]

noncomputable def edgeTriples (D : Finset V) (e : Sym2 V) : Finset (Finset V) :=
  (D.powersetCard 3).filter (fun T => e.toFinset⊆T)

theorem edgeTriples_card {G : SimpleGraph V} {D : Finset V} {e : Sym2 V}
    (he : e∈domainEdges G D) : (edgeTriples D e).card=D.card-2 := by
  classical
  have E := mem_domainEdges.mp he
  have h2 := Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet E.1)
  -- Pair an edge-containing triple with its unique third vertex.
  have hc : #(D\e.toFinset)=D.card-2 := by rw [card_sdiff_of_subset E.2,h2]
  rw [← hc]
  symm
  apply Finset.card_bij (fun v _ => insert v e.toFinset)
  · intro v hv
    obtain ⟨hvD,hvE⟩ := mem_sdiff.mp hv
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hvD,E.2⟩,
      by rw [card_insert_of_notMem hvE,h2]⟩,subset_insert _ _⟩
  · intro v hv w hw H
    rcases mem_insert.mp (H ▸ mem_insert_self v e.toFinset) with h | h
    · exact h
    · exact False.elim ((mem_sdiff.mp hv).2 h)
  · intro T hT
    obtain ⟨hDT,hE⟩ := mem_filter.mp hT
    obtain ⟨hD,h3⟩ := mem_powersetCard.mp hDT
    have h1 : (T\e.toFinset).card=1 := by rw [card_sdiff_of_subset hE,h3,h2]
    obtain ⟨v,hv⟩ := card_eq_one.mp h1
    have hvt : v∈T\e.toFinset := by rw [hv]; exact mem_singleton_self _
    refine ⟨v,mem_sdiff.mpr ⟨hD (mem_sdiff.mp hvt).1,(mem_sdiff.mp hvt).2⟩,?_⟩
    rw [← singleton_union,hv.symm,sdiff_union_of_subset hE]

theorem edgeTriples_inter_le_one {G : SimpleGraph V} {D : Finset V}
    {e f : Sym2 V} (he : e∈domainEdges G D) (hf : f∈domainEdges G D) (hne : e≠f) :
    ((edgeTriples D e)∩(edgeTriples D f)).card≤1 := by
  classical
  have h2e := Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet (mem_domainEdges.mp he).1)
  have h2f := Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet (mem_domainEdges.mp hf).1)
  have ne : e.toFinset≠f.toFinset := fun h => hne
    (toFinset_injective_on_edges G (SimpleGraph.mem_edgeFinset.mpr (mem_domainEdges.mp he).1)
      (SimpleGraph.mem_edgeFinset.mpr (mem_domainEdges.mp hf).1) h)
  have h3 : 3≤(e.toFinset∪f.toFinset).card := by
    by_contra! h
    have E : e.toFinset∪f.toFinset=e.toFinset :=
      (eq_of_subset_of_card_le subset_union_left (by omega)).symm
    rw [← eq_of_subset_of_card_le (show f.toFinset⊆e.toFinset by rw [← E]; exact subset_union_right)
      (by omega)] at ne
    exact ne rfl
  apply card_le_one.mpr
  intro T hT U hU
  have H (A : Finset V) (hA : A∈edgeTriples D e∩edgeTriples D f) : e.toFinset∪f.toFinset=A := by
    obtain ⟨a,b⟩ := mem_inter.mp hA
    have hC := (mem_powersetCard.mp (mem_filter.mp a).1).2
    exact eq_of_subset_of_card_le (union_subset (mem_filter.mp a).2 (mem_filter.mp b).2) (by omega)
  exact (H T hT).symm.trans (H U hU)

theorem degreeFaces_three_upper_with_edge_pairs (G : SimpleGraph V) (D : Finset V) :
    (degreeFaces G D 3).card+(domainEdges G D).card*(D.card-2)≤
      D.card.choose 3+(domainEdges G D).card.choose 2 := by
  classical
  have H := card_mul_le_biUnion_add_choose_two (domainEdges G D) (edgeTriples D) (D.card-2)
    (fun e he => edgeTriples_card he) (fun e he f hf hne => edgeTriples_inter_le_one he hf hne)
  have S : (domainEdges G D).biUnion (edgeTriples D)⊆(D.powersetCard 3).filter (fun s => ¬Independent G s) := by
    intro T hT
    obtain ⟨e,he,hE⟩ := mem_biUnion.mp hT
    obtain ⟨hgood,hsub⟩ := mem_filter.mp hE
    refine mem_filter.mpr ⟨hgood,?_⟩
    induction e using Sym2.ind with
    | mk a b =>
      have A : G.Adj a b := (mem_domainEdges.mp he).1
      rw [Sym2.toFinset_mk_eq] at hsub
      exact fun ha => ha (hsub (mem_insert_self _ _)) (hsub (mem_insert_of_mem (mem_singleton_self _))) A.ne A
  have B := card_le_card S
  have E := degreeFaces_plus_bad (G:=G) D 3
  omega

#print axioms degreeFaces_three_upper_with_edge_pairs

end HTTrees.Exterior
