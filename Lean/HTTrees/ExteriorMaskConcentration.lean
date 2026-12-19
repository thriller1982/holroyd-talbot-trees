module

public import HTTrees.ExteriorMaskBoundary
public import HTTrees.ExteriorComponentDegree

@[expose] public section

namespace HTTrees.Exterior
open scoped BigOperators

variable {L V : Type*} [Field L] [CharZero L] [Fintype V] [LinearOrder V]

private theorem same_degree_of_full_support {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {a : V → L} (ha : ∀ x∈D, a x≠0) {j k : ℕ}
    (hj : HasDegreeHomology G D a j) (hk : HasDegreeHomology G D a k) : j=k := by
  obtain ⟨i,g,_,_,R⟩ := forest_full_support_single_generator hG a D ha
  have E (l : ℕ) (H : HasDegreeHomology G D a l) : l=i := by
    obtain ⟨u,hu,huc,hn⟩ := H
    by_contra hl
    obtain ⟨c,p,hp,hc,he⟩ := R l u hu huc
    exact hn ⟨p,hp,by simpa [hc hl] using he.symm⟩
  exact (E j hj).trans (E k hk).symm

/-- All nonzero inside homology has a common degree across outside masks. -/
theorem postorder_masks_same_homology_degree {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    {S C D B B' : Finset V} (hS : Independent G S) (hSC : S⊆C)
    (hpost : ∀ x∈C, x∉S → ∀ y, G.dist r x < G.dist r y → y∈C)
    (hB : B⊆D \ C) (hB' : B'⊆D \ C) {a : V → L}
    (ha : ∀ x∈D∩C, a x≠0) {j k : ℕ}
    (hj : HasDegreeHomology G (maskedDomain G D C B) a j)
    (hk : HasDegreeHomology G (maskedDomain G D C B') a k) : j=k := by
  classical
  let W := D∩C
  let I := (G.induce (↑W : Set V)).ConnectedComponent
  letI : Fintype I := Fintype.ofFinite I
  let A (i : I) := componentDomain G W i
  let P (F : Finset V) (i : I) := A i ∩ maskedDomain G D C F
  have hA (i : I) : A i⊆W := fun x hx => (mem_componentDomain.mp hx).choose
  have hf (F : Finset V) : (Finset.univ : Finset I).biUnion (P F) = maskedDomain G D C F := by
    ext x; constructor
    · intro hx
      obtain ⟨c,_,hx⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hx).2
    · intro hx
      have u := mem_maskedDomain.mp hx
      have hW : x∈W := Finset.mem_inter.mpr ⟨u.1,u.2.1⟩
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,
        Finset.mem_inter.mpr ⟨mem_componentDomain.mpr ⟨hW,rfl⟩,hx⟩⟩
  have H (F : Finset V) (l : ℕ) (h : HasDegreeHomology G (maskedDomain G D C F) a l) :
      ∃ deg : I → ℕ, (∑ i, deg i)=l ∧ ∀ i, HasDegreeHomology G (P F i) a (deg i) := by
    rw [← hf F] at h
    obtain ⟨d,hd,hd'⟩ := (hasDegreeHomology_biUnion_iff hG.isAcyclic a Finset.univ (P F)
      (fun i _ j _ e => (componentDomain_disjoint e).mono Finset.inter_subset_left Finset.inter_subset_left)
      (fun i _ j _ e x hx y hy hadj => Finset.disjoint_left.mp (componentDomain_disjoint e)
        (Finset.mem_inter.mp hx).1
        (componentDomain_closed (Finset.mem_inter.mp hy).1
          (hA i (Finset.mem_inter.mp hx).1) hadj.symm))
      (fun i _ x hx => ha x (hA i (Finset.mem_inter.mp hx).1)) l).mp h
    exact ⟨d,hd,fun i => hd' i (Finset.mem_univ i)⟩
  obtain ⟨d,hd,dH⟩ := H B j hj
  obtain ⟨e,he,eH⟩ := H B' k hk
  rw [← hd,← he]
  apply Finset.sum_congr rfl
  intro i _
  have full : ∀ x∈A i, a x≠0 := fun x hx => ha x (hA i hx)
  have Dm := dH i
  have Em := eH i
  rcases mask_component_eq_or_erase hG r hS hSC hpost hB i with eq₁ | ⟨x,hx,eq₁⟩ <;>
    rcases mask_component_eq_or_erase hG r hS hSC hpost hB' i with eq₂ | ⟨y,hy,eq₂⟩
  · rw [show P B i = A i from eq₁] at Dm
    rw [show P B' i = A i from eq₂] at Em
    exact same_degree_of_full_support hG.isAcyclic full Dm Em
  · rw [show P B i = A i from eq₁] at Dm
    rw [show P B' i = (A i).erase y from eq₂] at Em
    exact (forest_deletion_same_homology_degree hG.isAcyclic hy full Em Dm).symm
  · rw [show P B i = (A i).erase x from eq₁] at Dm
    rw [show P B' i = A i from eq₂] at Em
    exact forest_deletion_same_homology_degree hG.isAcyclic hx full Dm Em
  · have hx' : x∉maskedDomain G D C B := fun h =>
      Finset.notMem_erase x (A i) (eq₁ ▸ Finset.mem_inter.mpr ⟨hx,h⟩)
    have hy' : y∉maskedDomain G D C B' := fun h =>
      Finset.notMem_erase y (A i) (eq₂ ▸ Finset.mem_inter.mpr ⟨hy,h⟩)
    have E := masked_component_two_proper_eq hG r hS hSC hpost hB hB' i hx hy hx' hy'
    rw [show P B i = (A i).erase x from eq₁] at Dm
    rw [show P B' i = (A i).erase y from eq₂,← E] at Em
    exact same_degree_of_full_support hG.isAcyclic (fun z hz => full z (Finset.mem_of_mem_erase hz)) Dm Em

/-- Before completing the initial independent set, any nonzero mask
homology lies in degree zero: a nonempty inside set has an isolated vertex. -/
theorem independent_support_homology_degree_zero {G : SimpleGraph V} {D C B : Finset V}
    (hC : Independent G C) {a : V → L} (ha : ∀ x∈D∩C, a x≠0) {k : ℕ}
    (hk : HasDegreeHomology G (maskedDomain G D C B) a k) : k=0 := by
  let W := maskedDomain G D C B
  by_cases hn : W.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hxD,hxC,_⟩ := mem_maskedDomain.mp hx
    have H (y : V) (hy : y∈W) : ¬ G.Adj x y := fun e =>
      hC hxC (mem_maskedDomain.mp hy).2.1 e.ne e
    obtain ⟨u,hu,huc,hn'⟩ := hk
    exact (hn' (contraction_exact_degree_of_isolated G W hx H a
      (ha x (Finset.mem_inter.mpr ⟨hxD,hxC⟩)) hu huc)).elim
  · have E : W=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    exact (hasDegreeHomology_empty_iff G a k).mp (E ▸ hk)

#print axioms postorder_masks_same_homology_degree
#print axioms independent_support_homology_degree_zero

end HTTrees.Exterior
