module

public import HTTrees.SmallRank

@[expose] public section

namespace HTTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def maximalCards (G : SimpleGraph V) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset V)).filter (MaximalIndependent G)).image Finset.card

omit [DecidableEq V] in
@[simp] theorem mem_maximalCards {G : SimpleGraph V} {n : ℕ} :
    n ∈ maximalCards G ↔ ∃ s : Finset V, MaximalIndependent G s ∧ s.card = n := by
  classical
  simp [maximalCards]

theorem maximalCards_nonempty (G : SimpleGraph V) : (maximalCards G).Nonempty := by
  have he : Independent G (∅ : Finset V) := by
    intro x hx
    simp at hx
  obtain ⟨s, hs, _⟩ := exists_maximal_extending he
  exact ⟨s.card, mem_maximalCards.mpr ⟨s, hs, rfl⟩⟩

/-- Minimum cardinality of an inclusion-maximal independent set. -/
noncomputable def mu (G : SimpleGraph V) : ℕ :=
  (maximalCards G).min' (maximalCards_nonempty G)

theorem inRange_iff {G : SimpleGraph V} {r : ℕ} :
    InRange G r ↔ 1 ≤ r ∧ 2 * r ≤ mu G := by
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩⟩
  · obtain ⟨s, hs, hs'⟩ := mem_maximalCards.mp
      ((maximalCards G).min'_mem (maximalCards_nonempty G))
    change 2 * r ≤ (maximalCards G).min' (maximalCards_nonempty G)
    rw [← hs']
    exact h₂ s hs
  · intro s hs
    exact h₂.trans ((maximalCards G).min'_le _ (mem_maximalCards.mpr ⟨s, hs, rfl⟩))

theorem inRange_two_mul_le_card {G : SimpleGraph V} {r : ℕ} (hr : InRange G r) :
    2 * r ≤ Fintype.card V := by
  have h := (inRange_iff.mp hr).2
  obtain ⟨s, _, hs⟩ := mem_maximalCards.mp
    ((maximalCards G).min'_mem (maximalCards_nonempty G))
  exact (h.trans_eq hs.symm).trans (Finset.card_le_univ s)

omit [Fintype V] in
/-- An independent dominating set is inclusion-maximal. -/
theorem maximal_of_dominating {G : SimpleGraph V} {s : Finset V} (hs : Independent G s)
    (dom : ∀ v ∉ s, ∃ w ∈ s, G.Adj v w) : MaximalIndependent G s := by
  refine ⟨hs, fun t ht hst v hv => ?_⟩
  by_contra hv'
  obtain ⟨w, hw, hadj⟩ := dom v hv'
  exact ht hv (hst hw) hadj.ne hadj

theorem maximalIndependent_colorClass_two {G : SimpleGraph V} [Nontrivial V]
    (hconn : G.Connected) (c : G.Coloring (Fin 2)) (i : Fin 2) :
    MaximalIndependent G ((Finset.univ : Finset V).filter fun v => c v = i) := by
  have hm (v : V) :
      v ∈ ((Finset.univ : Finset V).filter fun v => c v = i) ↔ c v = i := by simp
  apply maximal_of_dominating
  · intro u hu v hv _ ha
    exact c.valid ha ((hm u).mp hu |>.trans ((hm v).mp hv).symm)
  · intro u hu
    obtain ⟨v, hv⟩ := hconn.preconnected.exists_adj_of_nontrivial u
    have hu' : c u ≠ i := fun h => hu ((hm u).mpr h)
    have huv := c.valid hv
    have hvi : c v = i := by
      by_contra hvi
      have h₁ : (c u).val ≠ i.val := fun e => hu' (Fin.ext e)
      have h₂ : (c v).val ≠ i.val := fun e => hvi (Fin.ext e)
      have h₃ : (c u).val ≠ (c v).val := fun e => huv (Fin.ext e)
      have := (c u).isLt
      have := (c v).isLt
      have := i.isLt
      omega
    exact ⟨v, (hm v).mpr hvi, hv⟩

/-- The order inequality at the beginning of the manuscript. -/
theorem IsTree_four_mul_le_card {G : SimpleGraph V} (hG : G.IsTree) {r : ℕ}
    (hr : InRange G r) : 4 * r ≤ Fintype.card V := by
  have hn := inRange_two_mul_le_card hr
  have hp := hr.1
  let inst : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let c := hG.coloringTwo
  have h₀ := hr.2 _ (maximalIndependent_colorClass_two hG.connected c 0)
  have h₁ := hr.2 _ (maximalIndependent_colorClass_two hG.connected c 1)
  have hc : ∀ v, c v ≠ 0 ↔ c v = 1 := by
    intro v
    have ht := (c v).isLt
    have ha : c v = 0 ∨ c v = 1 := by
      by_cases h : (c v).val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    rcases ha with e | e <;> simp [e]
  have sum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := fun v => c v = 0)
  simp only [hc, Finset.card_univ] at sum
  omega

#print axioms IsTree_four_mul_le_card

end HTTrees
