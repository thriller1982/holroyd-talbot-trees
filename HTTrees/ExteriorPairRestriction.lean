module

public import HTTrees.ExteriorPairCover

@[expose] public section

namespace HTTrees.Exterior

variable {V : Type*} [LinearOrder V]

/-- If a support edge remains relevant after a closed-neighborhood
deletion, either both designated leaves survive, or the opposite leaf
is now isolated. The deletion center may not be a designated leaf. -/
theorem SupportEdge.outsideClosed {G : SimpleGraph V} {D : Finset V} {p q x y w : V}
    (h : SupportEdge G D p q x y) (hw : w ∈ D) (hwx : w ≠ x) (hwy : w ≠ y) :
    SupportEdge G (HTTrees.outsideClosed G D w) p q x y ∨
      IsolatedOn G (HTTrees.outsideClosed G D w) x ∨ IsolatedOn G (HTTrees.outsideClosed G D w) y := by
  let C := HTTrees.outsideClosed G D w
  have hc : C ⊆ D := fun z hz => (mem_outsideClosed.mp hz).1
  have hxD := Finset.mem_of_mem_erase h.isolated₁.1
  have hyD := Finset.mem_of_mem_erase h.isolated₂.1
  have ux {u : V} (hu : u ∈ D) (hax : G.Adj x u) : u = p := by
    by_contra hn
    exact h.isolated₁.2 u (Finset.mem_erase.mpr ⟨hn,hu⟩) hax
  have uy {u : V} (hu : u ∈ D) (hay : G.Adj y u) : u = q := by
    by_contra hn
    exact h.isolated₂.2 u (Finset.mem_erase.mpr ⟨hn,hu⟩) hay
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ C
    · exact Or.inl (h.restrict hc hx hy)
    · have hwy' : G.Adj w y := by
        by_contra hno
        exact hy (mem_outsideClosed.mpr ⟨hyD,Ne.symm hwy,hno⟩)
      have e : w = q := uy hw hwy'.symm
      have hp : p ∉ C := fun hp => (mem_outsideClosed.mp hp).2.2 (e ▸ h.adj.symm)
      exact Or.inr (Or.inl ⟨hx,fun u hu ha => hp ((ux (hc hu) ha) ▸ hu)⟩)
  · have hwx' : G.Adj w x := by
      by_contra hno
      exact hx (mem_outsideClosed.mpr ⟨hxD,Ne.symm hwx,hno⟩)
    have e : w = p := ux hw hwx'.symm
    have hqy : ¬ G.Adj w y := fun ha => h.adj.ne (e.symm.trans (uy hw ha.symm))
    have hy : y ∈ C := mem_outsideClosed.mpr ⟨hyD,Ne.symm hwy,hqy⟩
    have hq : q ∉ C := fun hq => (mem_outsideClosed.mp hq).2.2 (e ▸ h.adj)
    exact Or.inr (Or.inr ⟨hy, fun u hu ha => hq ((uy (hc hu) ha) ▸ hu)⟩)

open ExactCover

/-- If the first leaf is already isolated, glue the second exactness over
the two deletions corresponding to the second support edge. -/
theorem exact_second_of_isolated_and_supportEdge
    {L : Type*} [Field L] [CharZero L] {G : SimpleGraph V} {D : Finset V}
    {z p q x y : V} (hz : IsolatedOn G D z) (h : SupportEdge G D p q x y)
    (hzp : z ≠ p) (hzq : z ≠ q) (a b : V → L) (haz : a z ≠ 0)
    (hmx : minor a b z x ≠ 0) (hmy : minor a b z y ≠ 0) :
    ExactOn (contraction b) (CycleSpace (contraction a) (forestSpan G D)) := by
  rw [← forestSpan_sup_erase_of_adj G D h.adj]
  have hzi : IsolatedOn G (D.erase p ∩ D.erase q) z := hz.restrict
    (Finset.inter_subset_left.trans (Finset.erase_subset _ _))
    (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hzp,hz.1⟩, Finset.mem_erase.mpr ⟨hzq,hz.1⟩⟩)
  apply exact_second_on_sup_cycles (contraction_sq_eq_zero a) (contraction_sq_eq_zero b)
    (fun w => DFunLike.congr_fun (contraction_anticomm b a) w)
    (forestSpan_stable G _ a) (forestSpan_stable G _ a)
    (forestSpan_stable G _ b) (forestSpan_stable G _ b)
  · rw [forestSpan_inf]
    exact forestSpan_exact_of_isolatedOn G _ hzi a haz
  · exact exact_second_of_isolatedOn (hz.erase hzp) h.isolated₁ a b hmx
  · exact exact_second_of_isolatedOn (hz.erase hzq) h.isolated₂ a b hmy
  · rw [forestSpan_inf]
    have hxi : IsolatedOn G (D.erase p ∩ D.erase q) x := h.isolated₁.restrict
      Finset.inter_subset_left (Finset.mem_inter.mpr ⟨h.isolated₁.1,
        Finset.mem_erase.mpr ⟨h.x_ne_q,Finset.mem_of_mem_erase h.isolated₁.1⟩⟩)
    exact exact_second_of_isolatedOn hzi hxi a b hmx

/-- The two-contraction exactness test also permits either pair to be
replaced by one already-isolated leaf. This accommodates the induced
deletions that occur in the manuscript. -/
theorem exact_second_of_available_pairs
    {L : Type*} [Field L] [CharZero L] {G : SimpleGraph V} {D : Finset V}
    {p₁ q₁ x₁ y₁ p₂ q₂ x₂ y₂ : V}
    (h₁ : SupportEdge G D p₁ q₁ x₁ y₁ ∨ IsolatedOn G D x₁ ∨ IsolatedOn G D y₁)
    (h₂ : SupportEdge G D p₂ q₂ x₂ y₂ ∨ IsolatedOn G D x₂ ∨ IsolatedOn G D y₂)
    (hxp : x₁ ≠ p₂) (hxq : x₁ ≠ q₂) (hyp : y₁ ≠ p₂) (hyq : y₁ ≠ q₂)
    (hxp' : x₂ ≠ p₁) (hxq' : x₂ ≠ q₁) (hyp' : y₂ ≠ p₁) (hyq' : y₂ ≠ q₁)
    (a b : V → L) (hax : a x₁ ≠ 0) (hay : a y₁ ≠ 0)
    (hxx : minor a b x₁ x₂ ≠ 0) (hyx : minor a b y₁ x₂ ≠ 0)
    (hxy : minor a b x₁ y₂ ≠ 0) (hyy : minor a b y₁ y₂ ≠ 0) :
    ExactOn (contraction b) (CycleSpace (contraction a) (forestSpan G D)) := by
  have isolated_first {z : V} (hz : IsolatedOn G D z) (hp : z ≠ p₂) (hq : z ≠ q₂)
      (ha : a z ≠ 0) (hmx : minor a b z x₂ ≠ 0) (hmy : minor a b z y₂ ≠ 0) :
      ExactOn (contraction b) (CycleSpace (contraction a) (forestSpan G D)) := by
    rcases h₂ with he | hx | hy
    · exact exact_second_of_isolated_and_supportEdge hz he hp hq a b ha hmx hmy
    · exact exact_second_of_isolatedOn hz hx a b hmx
    · exact exact_second_of_isolatedOn hz hy a b hmy
  rcases h₁ with he₁ | hx | hy
  · rcases h₂ with he₂ | hx₂ | hy₂
    · exact exact_second_of_two_supportEdges he₁ he₂ hxp hxq hyp hyq hxp' hxq' hyp' hyq'
        a b hax hay hxx hyx hxy hyy
    · exact exact_second_of_supportEdge_and_isolated he₁ hx₂ hxp' hxq' a b hax hxx hyx
    · exact exact_second_of_supportEdge_and_isolated he₁ hy₂ hyp' hyq' a b hax hxy hyy
  · exact isolated_first hx hxp hxq hax hxx hxy
  · exact isolated_first hy hyp hyq hay hyx hyy

theorem exact_first_of_available_pair
    {L : Type*} [Field L] [CharZero L] {G : SimpleGraph V} {D : Finset V}
    {p q x y : V} (h : SupportEdge G D p q x y ∨ IsolatedOn G D x ∨ IsolatedOn G D y)
    (a : V → L) (hx : a x ≠ 0) (hy : a y ≠ 0) :
    ExactOn (contraction a) (forestSpan G D) := by
  rcases h with he | hix | hiy
  · exact he.exact a hx hy
  · exact forestSpan_exact_of_isolatedOn G D hix a hx
  · exact forestSpan_exact_of_isolatedOn G D hiy a hy

#print axioms SupportEdge.outsideClosed
#print axioms exact_second_of_isolated_and_supportEdge

end HTTrees.Exterior
