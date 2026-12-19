module

public import HTTrees.ExteriorCover

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

omit [LinearOrder V] in
theorem IsolatedOn.restrict {G : SimpleGraph V} {D C : Finset V} {z : V}
    (h : IsolatedOn G D z) (hc : C ⊆ D) (hz : z ∈ C) : IsolatedOn G C z :=
  ⟨hz, fun y hy => h.2 y (hc hy)⟩

theorem IsolatedOn.erase {G : SimpleGraph V} {D : Finset V} {z w : V}
    (h : IsolatedOn G D z) (hne : z ≠ w) : IsolatedOn G (D.erase w) z :=
  h.restrict (Finset.erase_subset _ _) (Finset.mem_erase.mpr ⟨hne,h.1⟩)

structure SupportEdge (G : SimpleGraph V) (D : Finset V) (p q x y : V) : Prop where
  adj : G.Adj p q
  isolated₁ : IsolatedOn G (D.erase p) x
  isolated₂ : IsolatedOn G (D.erase q) y
  x_ne_q : x ≠ q
  y_ne_p : y ≠ p

theorem SupportEdge.restrict {G : SimpleGraph V} {D C : Finset V} {p q x y : V}
    (h : SupportEdge G D p q x y) (hc : C ⊆ D) (hx : x ∈ C) (hy : y ∈ C) :
    SupportEdge G C p q x y :=
  ⟨h.adj,
    h.isolated₁.restrict (Finset.erase_subset_erase p hc)
      (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h.isolated₁.1,hx⟩),
    h.isolated₂.restrict (Finset.erase_subset_erase q hc)
      (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase h.isolated₂.1,hy⟩),
    h.x_ne_q, h.y_ne_p⟩

theorem SupportEdge.erase {G : SimpleGraph V} {D : Finset V} {p q x y z : V}
    (h : SupportEdge G D p q x y) (hx : x ≠ z) (hy : y ≠ z) :
    SupportEdge G (D.erase z) p q x y :=
  h.restrict (Finset.erase_subset _ _)
    (Finset.mem_erase.mpr ⟨hx, Finset.mem_of_mem_erase h.isolated₁.1⟩)
    (Finset.mem_erase.mpr ⟨hy, Finset.mem_of_mem_erase h.isolated₂.1⟩)

abbrev minor (a b : V → L) (x y : V) : L := a x * b y - a y * b x

theorem SupportEdge.exact {G : SimpleGraph V} {D : Finset V} {p q x y : V}
    (h : SupportEdge G D p q x y) (a : V → L) (hax : a x ≠ 0) (hay : a y ≠ 0) :
    ExactOn (contraction a) (forestSpan G D) :=
  forestSpan_exact_of_support_edge G D h.adj h.isolated₁ h.isolated₂ h.x_ne_q a hax hay

omit [CharZero L] in
theorem exact_second_of_isolatedOn {G : SimpleGraph V} {D : Finset V}
    {x y : V} (hx : IsolatedOn G D x) (hy : IsolatedOn G D y)
    (a b : V → L) (hminor : minor a b x y ≠ 0) :
    ExactOn (contraction b) (CycleSpace (contraction a) (forestSpan G D)) := by
  intro w hw hbw
  obtain ⟨hFw,haw⟩ := mem_cycleSpace.mp hw
  obtain ⟨z,hz,haz,hbz⟩ := second_contraction_exact_on_first_kernel_of_isolated_pair G D
    hx.1 hy.1 hx.2 hy.2 a b hminor hFw haw hbw
  exact ⟨z,mem_cycleSpace.mpr ⟨hz,haz⟩,hbz⟩

/-- An isolated second vertex is enough in the presence of the first
support edge, with the minor condition at both possible first leaves. -/
theorem exact_second_of_supportEdge_and_isolated {G : SimpleGraph V} {D : Finset V}
    {p q x y z : V} (h : SupportEdge G D p q x y) (hz : IsolatedOn G D z) (hzp : z ≠ p)
    (hzq : z ≠ q) (a b : V → L) (hax : a x ≠ 0) (hmx : minor a b x z ≠ 0)
    (hmy : minor a b y z ≠ 0) :
    ExactOn (contraction b) (CycleSpace (contraction a) (forestSpan G D)) := by
  rw [← forestSpan_sup_erase_of_adj G D h.adj]
  apply exact_second_on_sup_cycles (contraction_sq_eq_zero a) (contraction_sq_eq_zero b)
    (fun w => DFunLike.congr_fun (contraction_anticomm b a) w)
    (forestSpan_stable G _ a) (forestSpan_stable G _ a)
    (forestSpan_stable G _ b) (forestSpan_stable G _ b)
  · rw [forestSpan_inf]
    exact forestSpan_exact_of_isolatedOn G _ (h.isolated₁.restrict
      Finset.inter_subset_left (Finset.mem_inter.mpr ⟨h.isolated₁.1,
        Finset.mem_erase.mpr ⟨h.x_ne_q,Finset.mem_of_mem_erase h.isolated₁.1⟩⟩)) a hax
  · exact exact_second_of_isolatedOn h.isolated₁ (hz.erase hzp) a b hmx
  · exact exact_second_of_isolatedOn h.isolated₂ (hz.erase hzq) a b hmy
  · rw [forestSpan_inf]
    have hx : IsolatedOn G (D.erase p ∩ D.erase q) x :=
      h.isolated₁.restrict Finset.inter_subset_left (Finset.mem_inter.mpr ⟨h.isolated₁.1,
        Finset.mem_erase.mpr ⟨h.x_ne_q,Finset.mem_of_mem_erase h.isolated₁.1⟩⟩)
    exact exact_second_of_isolatedOn hx (hz.restrict
      (Finset.inter_subset_left.trans (Finset.erase_subset _ _)) (Finset.mem_inter.mpr
        ⟨Finset.mem_erase.mpr ⟨hzp,hz.1⟩,Finset.mem_erase.mpr ⟨hzq,hz.1⟩⟩)) a b hmx

/-- Two support edges with their leaves intact give exactness of b on the
a-kernel, by two successive gluing arguments. -/
theorem exact_second_of_two_supportEdges {G : SimpleGraph V} {D : Finset V}
    {p₁ q₁ x₁ y₁ p₂ q₂ x₂ y₂ : V}
    (h₁ : SupportEdge G D p₁ q₁ x₁ y₁) (h₂ : SupportEdge G D p₂ q₂ x₂ y₂)
    (hxp : x₁ ≠ p₂) (hxq : x₁ ≠ q₂) (hyp : y₁ ≠ p₂) (hyq : y₁ ≠ q₂)
    (hxp' : x₂ ≠ p₁) (hxq' : x₂ ≠ q₁) (hyp' : y₂ ≠ p₁) (hyq' : y₂ ≠ q₁)
    (a b : V → L) (hax : a x₁ ≠ 0) (hay : a y₁ ≠ 0)
    (hxx : minor a b x₁ x₂ ≠ 0) (hyx : minor a b y₁ x₂ ≠ 0)
    (hxy : minor a b x₁ y₂ ≠ 0) (hyy : minor a b y₁ y₂ ≠ 0) :
    ExactOn (contraction b) (CycleSpace (contraction a) (forestSpan G D)) := by
  have H : SupportEdge G (D.erase p₂ ∩ D.erase q₂) p₁ q₁ x₁ y₁ := by
    refine h₁.restrict (Finset.inter_subset_left.trans (Finset.erase_subset _ _)) ?_ ?_
    · have hx : x₁ ∈ D := Finset.mem_of_mem_erase h₁.isolated₁.1
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxp,hx⟩,Finset.mem_erase.mpr ⟨hxq,hx⟩⟩
    · have hy : y₁ ∈ D := Finset.mem_of_mem_erase h₁.isolated₂.1
      exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyp,hy⟩,Finset.mem_erase.mpr ⟨hyq,hy⟩⟩
  rw [← forestSpan_sup_erase_of_adj G D h₂.adj]
  apply exact_second_on_sup_cycles (contraction_sq_eq_zero a) (contraction_sq_eq_zero b)
    (fun w => DFunLike.congr_fun (contraction_anticomm b a) w)
    (forestSpan_stable G _ a) (forestSpan_stable G _ a)
    (forestSpan_stable G _ b) (forestSpan_stable G _ b)
  · rw [forestSpan_inf]
    exact H.exact a hax hay
  · exact exact_second_of_supportEdge_and_isolated (h₁.erase hxp hyp)
      h₂.isolated₁ hxp' hxq' a b hax hxx hyx
  · exact exact_second_of_supportEdge_and_isolated (h₁.erase hxq hyq)
      h₂.isolated₂ hyp' hyq' a b hax hxy hyy
  · rw [forestSpan_inf]
    have hx : x₂ ∈ D := Finset.mem_of_mem_erase h₂.isolated₁.1
    have hz := h₂.isolated₁.restrict Finset.inter_subset_left
      (Finset.mem_inter.mpr ⟨h₂.isolated₁.1, Finset.mem_erase.mpr ⟨h₂.x_ne_q,hx⟩⟩)
    exact exact_second_of_supportEdge_and_isolated H hz hxp' hxq' a b hax hxx hyx

#print axioms exact_second_of_two_supportEdges

end HTTrees.Exterior
