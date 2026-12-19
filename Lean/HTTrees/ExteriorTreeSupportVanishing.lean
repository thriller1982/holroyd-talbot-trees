module

public import HTTrees.ExteriorSupportWitness
public import HTTrees.TreeSupportVanishingGraph

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {K V : Type*} [Field K] [CharZero K] [LinearOrder V] [Fintype V]

theorem closedBy_mono {G : SimpleGraph V} {A B : Finset V} (h : A⊆B) :
    closedBy G A⊆closedBy G B := by
  intro x hx
  rcases mem_closedBy.mp hx with hx | ⟨y,hy,hyx⟩
  · exact mem_closedBy.mpr (Or.inl (h hx))
  · exact mem_closedBy.mpr (Or.inr ⟨y,h hy,hyx⟩)

/-- Vanishing when the support contains the designated maximal independent
set (the T and T−v instances of §5.1). -/
theorem exterior_tree_support_exact_of_contains {G : SimpleGraph V} (hG : G.IsTree)
    {r k : ℕ} (hr : InRange G r) (hk : k≤r) (a : V → K)
    {D L : Finset V} (hL : MaximalIndependent G L) (hLD : L⊆D)
    (hLa : ∀ x∈L, a x≠0)
    (hdegree : ∀ x∉L, ∃ y z, y≠z ∧ G.Adj x y ∧ G.Adj x z) :
    ExactAt (contraction a) (degreeSpace G D k) (degreeSpace G D (k+1)) := by
  intro u hu
  obtain ⟨hU,hz⟩ := mem_cycleSpace.mp hu
  by_contra hb
  obtain ⟨B,hBD,hBI,hBc,hDom⟩ := forest_nonboundary_has_support_dominator hG.isAcyclic a D hU hz hb
  have HC : L⊆closedBy G B := fun x hx => mem_closedBy.mpr (hDom x (hLD hx) (hLa x hx))
  have HE : B.Nonempty := by
    by_contra h
    have H := Finset.not_nonempty_iff_eq_empty.mp h
    rw [H] at HC
    obtain ⟨x⟩ := hG.connected.nonempty
    by_cases hx : x∈L
    · simpa only [mem_closedBy,Finset.notMem_empty,false_and,exists_false,or_false] using HC hx
    · have hMax := hL.2 (insert x L) (independent_insert_iff.mpr ⟨hL.1,by
        intro z hz h
        have E := HC hz
        simpa only [mem_closedBy,Finset.notMem_empty,false_and,exists_false,or_false] using E⟩)
        (Finset.subset_insert ..)
      exact hx (hMax (Finset.mem_insert_self _ _))
  obtain ⟨w,hw⟩ := HE
  exact tree_support_vanishing_impossible hG hr hBI (hBc.trans_le hk) hL
    (mem_closedBy.mpr (Or.inl hw)) (fun x hx hn => False.elim (hn (HC hx)))
    (fun x hx => hdegree x (fun h => hx (HC h)))

/-- Vanishing after an anchor is adjoined to the support dominator. In
the J case the anchor is v; in the branch case it is the chosen neighbor. -/
theorem exterior_tree_support_exact_with_anchor {G : SimpleGraph V} (hG : G.IsTree)
    {r k : ℕ} (hr : InRange G r) (hk : k+1≤r) (a : V → K)
    {D L : Finset V} {anchor hub : V} (hL : MaximalIndependent G L)
    (hLa : ∀ x∈L, x∈D → a x≠0)
    (hanchor : D⊆outsideClosed G Finset.univ anchor)
    (hhub : hub=anchor ∨ G.Adj anchor hub)
    (hmiss : ∀ x∈L, x∉D → x=anchor ∨ G.Adj anchor x ∨ G.Adj hub x)
    (hdegree : ∀ x, (x∉L ∨ G.Adj hub x) → ∃ y z, y≠z ∧ G.Adj x y ∧ G.Adj x z) :
    ExactAt (contraction a) (degreeSpace G D k) (degreeSpace G D (k+1)) := by
  intro u hu
  obtain ⟨hU,hz⟩ := mem_cycleSpace.mp hu
  by_contra hb
  obtain ⟨B,hBD,hBI,hBc,hDom⟩ := forest_nonboundary_has_support_dominator hG.isAcyclic a D hU hz hb
  let A := insert anchor B
  have hAn : anchor∉B := fun h => (mem_outsideClosed.mp (hanchor (hBD h))).2.1 rfl
  have hAI : Independent G A :=
    independent_insert_iff.mpr ⟨hBI,fun y hy => (mem_outsideClosed.mp (hanchor (hBD hy))).2.2⟩
  have hAc : A.card≤r := by
    rw [Finset.card_insert_of_notMem hAn,hBc]
    exact hk
  have hHub : hub∈closedBy G A := by
    rcases hhub with rfl | h
    · exact mem_closedBy.mpr (Or.inl (Finset.mem_insert_self _ _))
    · exact mem_closedBy.mpr (Or.inr ⟨anchor,Finset.mem_insert_self _ _,h⟩)
  have HM : ∀ x∈L, x∉closedBy G A → G.Adj hub x := by
    intro x hx hxA
    have hd : x∉D := fun h => hxA (closedBy_mono (Finset.subset_insert anchor B)
      (mem_closedBy.mpr (hDom x h (hLa x hx h))))
    rcases hmiss x hx hd with rfl | h | h
    · exact False.elim (hxA (mem_closedBy.mpr (Or.inl (Finset.mem_insert_self _ _))))
    · exact False.elim (hxA (mem_closedBy.mpr (Or.inr ⟨anchor,Finset.mem_insert_self _ _,h⟩)))
    · exact h
  exact tree_support_vanishing_impossible hG hr hAI hAc hL hHub HM
    (fun x hx => hdegree x (by by_cases h : x∈L; exact Or.inr (HM x h hx); exact Or.inl h))

#print axioms exterior_tree_support_exact_of_contains
#print axioms exterior_tree_support_exact_with_anchor

end HTTrees.Exterior
