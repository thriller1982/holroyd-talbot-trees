module

public import HTTrees.TreeJ2TripleChoice
public import HTTrees.TreeJ7PathCoordinates

@[expose] public section

namespace HTTrees.Exterior

open ExactCover

/-- If the first path has not yet included the second leaf pair,
it is contained in the three independent leaves x,y,x'. Removing
x leaves an independent support entirely in its link. -/
theorem j7_short_support_geometry {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    (hn : 3≤n) {p q x y p' x' : Fin n}
    (e : SupportEdge G Finset.univ p q x y)
    (lx : LeafAt G x p) (ly : LeafAt G y q) (lx' : LeafAt G x' p')
    {C : Finset (Fin n)} (hC : ({x,y}:Finset (Fin n))⊆C) (hShort : C⊆{x,y,x'}) :
    C.erase x ⊆ outsideClosed G Finset.univ x ∧ y∈C.erase x ∧
    Independent G (C.erase x) ∧ ∀ z, z≠x → z∉C.erase x → supportCovector (L:=ℚ) C z=0 := by
  have hn3 : 3≤Fintype.card (Fin n) := by simpa using hn
  have xy : x≠y := (leaf_pairs_disjoint hG.connected hn3 e.adj.ne lx ly).2.2.2
  have indep : Independent G C := by
    apply (lowDegreeSet_independent hG.connected hn3).mono
    intro z hz
    have H := hShort hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at H
    rcases H with rfl|rfl|rfl
    · exact mem_lowDegreeSet.mpr (leafAt_lowDegree lx)
    · exact mem_lowDegreeSet.mpr (leafAt_lowDegree ly)
    · exact mem_lowDegreeSet.mpr (leafAt_lowDegree lx')
  have hx : x∈C := hC (by simp)
  have hy : y∈C := hC (by simp)
  refine ⟨?_,Finset.mem_erase.mpr ⟨xy.symm,hy⟩,indep.mono (Finset.erase_subset _ _),?_⟩
  · intro z hz
    obtain ⟨hne,hzC⟩ := Finset.mem_erase.mp hz
    exact mem_outsideClosed.mpr ⟨Finset.mem_univ _,hne,indep hx hzC hne.symm⟩
  · intro z hz hzn
    have H : z∉C := fun hc=>hzn (Finset.mem_erase.mpr ⟨hz,hc⟩)
    simp [supportCovector,H]

#print axioms j7_short_support_geometry

end HTTrees.Exterior
