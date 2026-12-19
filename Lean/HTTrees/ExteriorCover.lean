module

public import HTTrees.ExactCover
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [CharZero L] [LinearOrder V]

noncomputable def forestSpan (G : SimpleGraph V) (D : Finset V) : Submodule L (E L V) :=
  faceSpan (independentFaces G D)

omit [CharZero L] in
theorem forestSpan_stable (G : SimpleGraph V) (D : Finset V) (a : V → L) :
    Stable (contraction a) (forestSpan G D) := by
  intro w hw
  exact contraction_mem_forest_span G D a hw

omit [CharZero L] in
theorem forestSpan_inf (G : SimpleGraph V) (D C : Finset V) :
    (forestSpan G D : Submodule L (E L V)) ⊓ forestSpan G C = forestSpan G (D ∩ C) := by
  have H (s : Finset V) : s ∈ independentFaces G (D ∩ C) ↔
      s ∈ independentFaces G D ∧ s ∈ independentFaces G C := by
    simp [Finset.subset_inter_iff, and_assoc, and_left_comm]
  ext w
  simp only [Submodule.mem_inf, forestSpan, faceSpan, Module.Basis.mem_span_image]
  constructor
  · intro ⟨hl,hr⟩ s hs
    exact (H s).mpr ⟨hl hs,hr hs⟩
  · intro hh
    exact ⟨fun _ hs => ((H _).mp (hh hs)).1, fun _ hs => ((H _).mp (hh hs)).2⟩

omit [CharZero L] in
theorem forestSpan_sup_erase_of_adj (G : SimpleGraph V) (D : Finset V)
    {p q : V} (he : G.Adj p q) :
    (forestSpan G (D.erase p) : Submodule L (E L V)) ⊔ forestSpan G (D.erase q) =
      forestSpan G D := by
  have h : independentFaces G (D.erase p) ∪ independentFaces G (D.erase q) =
      independentFaces G D := by
    ext s
    simp only [Finset.mem_union, mem_independentFaces, Finset.subset_erase]
    constructor
    · rintro (⟨⟨hs,_⟩,hi⟩ | ⟨⟨hs,_⟩,hi⟩) <;> exact ⟨hs,hi⟩
    · rintro ⟨hs,hi⟩
      by_cases hp : p ∈ s
      · exact Or.inr ⟨⟨hs,fun hq => hi hp hq he.ne he⟩,hi⟩
      · exact Or.inl ⟨⟨hs,hp⟩,hi⟩
  simp only [forestSpan, faceSpan, ← Submodule.span_union, ← Set.image_union, ← Finset.coe_union, h]

def IsolatedOn (G : SimpleGraph V) (D : Finset V) (z : V) : Prop :=
  z ∈ D ∧ ∀ u ∈ D, ¬ G.Adj z u

omit [CharZero L] in
theorem forestSpan_exact_of_isolatedOn (G : SimpleGraph V) (D : Finset V)
    {x : V} (hx : IsolatedOn G D x) (a : V → L) (ha : a x ≠ 0) :
    ExactOn (contraction a) (forestSpan G D) := by
  intro w hw hzw
  exact contraction_exact_of_isolated G D hx.1 hx.2 a ha hw hzw

theorem forestSpan_exact_of_support_edge (G : SimpleGraph V) (D : Finset V)
    {p q x y : V} (he : G.Adj p q) (hix : IsolatedOn G (D.erase p) x)
    (hiy : IsolatedOn G (D.erase q) y) (hxq : x ≠ q) (a : V → L)
    (hax : a x ≠ 0) (hay : a y ≠ 0) :
    ExactOn (contraction a) (forestSpan G D) := by
  rw [← forestSpan_sup_erase_of_adj G D he]
  apply exact_sup (contraction_sq_eq_zero a) (forestSpan_stable G _ a) (forestSpan_stable G _ a)
    (forestSpan_exact_of_isolatedOn G _ hix a hax) (forestSpan_exact_of_isolatedOn G _ hiy a hay)
  rw [forestSpan_inf]
  apply forestSpan_exact_of_isolatedOn G _ (x := x) _ a hax
  exact ⟨Finset.mem_inter.mpr ⟨hix.1, Finset.mem_erase.mpr ⟨hxq,Finset.mem_of_mem_erase hix.1⟩⟩,
    fun z hz => hix.2 z (Finset.mem_inter.mp hz).1⟩

#print axioms forestSpan_exact_of_support_edge

end HTTrees.Exterior
