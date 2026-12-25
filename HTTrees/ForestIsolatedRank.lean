module

public import HTTrees.ForestReduction
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace HTTrees

variable {V : Type*} [DecidableEq V]

noncomputable def isolatedOn (G : SimpleGraph V) (D : Finset V) : Finset V := by
  classical
  exact D.filter (fun x => ∀ y∈D, ¬ G.Adj x y)

theorem mem_isolatedOn {G : SimpleGraph V} {D : Finset V} {x : V} :
    x∈isolatedOn G D ↔ x∈D ∧ ∀ y∈D, ¬ G.Adj x y := by
  classical
  exact Finset.mem_filter

/-- Adjoin all isolated vertices to either bipartition class. The
resulting pair of maximal independent sets covers the forest and
counts only its isolated vertices twice. -/
theorem forest_card_add_isolated_ge {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {m : ℕ} (hm : MinRankOn G D m) :
    2*m≤D.card+(isolatedOn G D).card := by
  classical
  let c := hG.coloringTwo
  let A (i : Fin 2) := D.filter (fun v => c v=i ∨ v∈isolatedOn G D)
  have HI (i : Fin 2) : MaximalIn G D (A i) := by
    refine ⟨Finset.filter_subset _ _,?_,?_⟩
    · intro u hu v hv hne h
      obtain ⟨huD,hu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hvD,hv⟩ := Finset.mem_filter.mp hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact c.valid h (hu.trans hv.symm)
      · exact (mem_isolatedOn.mp hv).2 u huD h.symm
      · exact (mem_isolatedOn.mp hu).2 v hvD h
      · exact (mem_isolatedOn.mp hu).2 v hvD h
    · intro x hx hxn
      have H1 : c x≠i := fun h => hxn (Finset.mem_filter.mpr ⟨hx,Or.inl h⟩)
      have H2 : x∉isolatedOn G D := fun h => hxn (Finset.mem_filter.mpr ⟨hx,Or.inr h⟩)
      have H : ¬ (∀ y∈D, ¬ G.Adj x y) := fun h => H2 (mem_isolatedOn.mpr ⟨hx,h⟩)
      push_neg at H
      obtain ⟨y,hy,hxy⟩ := H
      have hcy : c y=i := by
        have hxy' := c.valid hxy
        have Hx := (c x).isLt
        have Hy := (c y).isLt
        have Hi := i.isLt
        by_contra hn
        have HX : (c x).val≠i.val := fun h => H1 (Fin.ext h)
        have HY : (c y).val≠i.val := fun h => hn (Fin.ext h)
        have HXY : (c x).val≠(c y).val := fun h => hxy' (Fin.ext h)
        omega
      exact ⟨y,Finset.mem_filter.mpr ⟨hy,Or.inl hcy⟩,hxy⟩
  have H0 := hm _ (HI 0)
  have H1 := hm _ (HI 1)
  have Hunion : A 0∪A 1=D := by
    ext x
    have Hc : c x=0 ∨ c x=1 := by
      have hh := (c x).isLt
      rcases (show (c x).val=0 ∨ (c x).val=1 by omega) with hz | ho
      · exact Or.inl (Fin.ext hz)
      · exact Or.inr (Fin.ext ho)
    simp only [A,Finset.mem_union,Finset.mem_filter]
    tauto
  have Hinter : A 0∩A 1=isolatedOn G D := by
    ext x
    simp only [A,Finset.mem_inter,Finset.mem_filter]
    constructor
    · rintro ⟨⟨_,h0 | h⟩,⟨_,h1 | h'⟩⟩
      · exact False.elim ((by decide : (0 : Fin 2)≠1) (h0.symm.trans h1))
      · exact h'
      · exact h
      · exact h
    · intro h
      exact ⟨⟨(mem_isolatedOn.mp h).1,Or.inr h⟩,⟨(mem_isolatedOn.mp h).1,Or.inr h⟩⟩
  have H := Finset.card_union_add_card_inter (A 0) (A 1)
  rw [Hunion,Hinter] at H
  omega

#print axioms forest_card_add_isolated_ge

end HTTrees
