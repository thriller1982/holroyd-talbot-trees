module

public import HTTrees.ExteriorLexWeights
public import HTTrees.ExactCover

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

variable {L V : Type*} [Field L] [LinearOrder V]

theorem strictLead_unique {w : V → ℕ} {u : E L V} {s t : Finset V}
    (hs : StrictLead w u s) (ht : StrictLead w u t) : s = t := by
  by_contra h
  exact (not_lt_of_ge ((ht.2 _ h hs.1).le)) (hs.2 _ (Ne.symm h) ht.1)

def MonomialSupportOn (D : Finset V) (U : Submodule L (E L V)) : Prop :=
  ∀ u ∈ U, ∀ s : Finset V, faceCoeff u s ≠ 0 → s ⊆ D

variable [Fintype V]

private theorem lex_priority_of_least {D s t : Finset V} {x : V}
    (hmin : ∀ v ∈ D, x ≤ v) (hs : s ⊆ D) (hsx : x ∉ s) (htx : x ∈ t) :
    weight (lexWeight V) s < weight (lexWeight V) t := by
  apply (weight_lex_compare t s).mpr
  exact ⟨x,htx,hsx,fun y hy _ => lt_of_le_of_ne (hmin y (hs hy))
    (fun e => hsx (e.symm ▸ hy))⟩

private theorem coordinate_zero_of_no_faces {x : V} {u : E L V}
    (h : ∀ s : Finset V, x ∈ s → faceCoeff u s = 0) : coordinate L x u = 0 := by
  apply (faceBasis (K := L) (V := V)).repr.injective
  ext t
  simp only [map_zero, zero_apply]
  change faceCoeff (coordinate L x u) t = 0
  by_cases ht : x ∈ t
  · exact faceCoeff_coordinate_of_mem x u ht
  · rw [faceCoeff_coordinate_of_notMem x u ht,h _ (Finset.mem_insert_self _ _),zero_mul]

theorem no_faces_of_coordinate_zero {x : V} {u : E L V}
    (h : coordinate L x u = 0) {s : Finset V} (hs : x ∈ s) : faceCoeff u s = 0 := by
  have H := faceCoeff_coordinate_of_notMem x u (Finset.notMem_erase x s)
  rw [h,Finset.insert_erase hs] at H
  have hz : faceCoeff (0 : E L V) (s.erase x) = 0 := by simp [faceCoeff]
  rw [hz] at H
  exact (mul_eq_zero.mp H.symm).resolve_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- The deletion of the least active vertex in an initial family is the
initial family of the contraction kernel. -/
theorem lex_pivot_delete_iff {D : Finset V} {U : Submodule L (E L V)}
    (hU : MonomialSupportOn D U) {x : V} (hmin : ∀ v ∈ D, x ≤ v)
    {s : Finset V} :
    s ∈ pivots (lexWeight V) (CycleSpace (coordinate L x) U) ↔
      s ∈ pivots (lexWeight V) U ∧ x ∉ s := by
  constructor
  · intro hs
    obtain ⟨u,hu,hlead⟩ := mem_pivots.mp hs
    obtain ⟨hu,hz⟩ := mem_cycleSpace.mp hu
    exact ⟨mem_pivots.mpr ⟨u,hu,hlead⟩,fun h => hlead.1 (no_faces_of_coordinate_zero hz h)⟩
  · rintro ⟨hs,hx⟩
    obtain ⟨u,hu,hlead⟩ := mem_pivots.mp hs
    have hzero : coordinate L x u = 0 := by
      apply coordinate_zero_of_no_faces
      intro t ht
      by_contra htz
      have hpriority := lex_priority_of_least hmin (hU u hu s hlead.1) hx ht
      exact (not_lt_of_ge hpriority.le)
        (hlead.2 t (fun e => hx (e ▸ ht)) htz)
    exact mem_pivots.mpr ⟨u,mem_cycleSpace.mpr ⟨hu,hzero⟩,hlead⟩

/-- The link of the least active vertex in an initial family is the
initial family of the contraction image. -/
theorem lex_pivot_link_iff {D : Finset V} {U : Submodule L (E L V)}
    (hU : MonomialSupportOn D U) {x : V} (hmin : ∀ v ∈ D, x ≤ v)
    {s : Finset V} :
    s ∈ pivots (lexWeight V) (U.map (coordinate L x)) ↔
      x ∉ s ∧ insert x s ∈ pivots (lexWeight V) U := by
  constructor
  · intro hs
    obtain ⟨v,hv,hlead⟩ := mem_pivots.mp hs
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hv
    have hsx : x ∉ s := fun h => hlead.1 (faceCoeff_coordinate_of_mem x u h)
    have hnonzero : u ≠ 0 := by
      intro h
      rw [h,map_zero] at hlead
      exact hlead.1 (by simp [faceCoeff])
    obtain ⟨t,ht⟩ := exists_strictLead (lexWeight V) weight_lex_injective hnonzero
    have hxt : x ∈ t := by
      by_contra hn
      have hZ : coordinate L x u = 0 := by
        apply coordinate_zero_of_no_faces
        intro q hq
        by_contra hq0
        have hpriority := lex_priority_of_least hmin (hU u hu t ht.1) hn hq
        exact (not_lt_of_ge hpriority.le) (ht.2 q (fun e => hn (e ▸ hq)) hq0)
      rw [hZ] at hlead
      exact hlead.1 (by simp [faceCoeff])
    have he := strictLead_unique hlead (strictLead_coordinate _ ht hxt)
    refine ⟨hsx,mem_pivots.mpr ⟨u,hu,?_⟩⟩
    simpa [he,Finset.insert_erase hxt] using ht
  · rintro ⟨hsx,ht⟩
    obtain ⟨u,hu,hlead⟩ := mem_pivots.mp ht
    refine mem_pivots.mpr ⟨coordinate L x u,Submodule.mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
    have H := strictLead_coordinate (lexWeight V) hlead (Finset.mem_insert_self x s)
    simpa only [Finset.erase_insert hsx] using H

#print axioms lex_pivot_link_iff

end HTTrees.Exterior
