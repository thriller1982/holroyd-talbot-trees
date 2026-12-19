module

public import HTTrees.ForestLeafLinkMoment

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

/-- At every series test the leaf moment and one shifted support
moment partition the normalization with one reserved success. -/
theorem forest_leaf_moment_split {G : SimpleGraph V} {D : Finset V} {w u : V}
    (hw : w∈leavesAt G D u) (hu : u∈D) (r : ℕ) (f : ℚ⟦X⟧) :
    momentL G D r (X*f)=vertexMomentL G D w r f+vertexMomentL G D u r (X*f) := by
  obtain ⟨hwD,hwu,huniq⟩ := mem_leavesAt.mp hw
  have E := independenceSeries_leaf_neighbor G D hwD hu hwu huniq (X : ℚ⟦X⟧)
  rw [← outsideClosed_of_leaf hw] at E
  change coeff r (independenceSeries G D (X : ℚ⟦X⟧)*momentSubst (X*f)) = _
  rw [vertexMomentL,vertexMomentL,map_mul momentSubst,momentSubst_X,E,add_mul,map_add]
  have C : (1+X)*independenceSeries G (outsideClosed G D w) (X : ℚ⟦X⟧)*(toZ*momentSubst f)=
      X*independenceSeries G (outsideClosed G D w) (X : ℚ⟦X⟧)*momentSubst f := by
    calc
      _ = ((1+X)*toZ)*independenceSeries G (outsideClosed G D w) (X : ℚ⟦X⟧)*momentSubst f := by ring
      _ = _ := by rw [toZ_cancel]
  rw [C]

theorem forest_support_moment_le_leaf {G : SimpleGraph V} (hG : G.IsAcyclic)
    {D : Finset V} {w u : V} (hw : w∈leavesAt G D u) (hu : u∈D) {r : ℕ}
    (hr : 0<r) (hm : IsAdmissible G D (2*(r : ℤ))) {f : ℚ⟦X⟧} (hf : CoeffNN f) :
    vertexMomentL G D u r f≤vertexMomentL G D w r f := by
  obtain ⟨hwD,hwU,_⟩ := mem_leavesAt.mp hw
  have E : outsideClosed G D u⊆outsideClosed G D w := by
    rw [outsideClosed_of_leaf hw]
    intro x hx
    obtain ⟨hxD,hxu,hn⟩ := mem_outsideClosed.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hwU.symm),Finset.mem_erase.mpr ⟨hxu,hxD⟩⟩
  have C := forestCoefficientComparison_of_acyclic hG _ _ (2*(r : ℤ)-1) E
    (hm.outsideClosed hu) (hm.outsideClosed hwD)
  have L := phi_nonneg (r-1) (2*r-1) (hf.mul C)
  rw [mul_sub,phi_sub] at L
  rw [vertexMomentL_eq_phi G D u hr,vertexMomentL_eq_phi G D w hr,
    show ((2*r-1 : ℕ) : ℤ)=2*(r : ℤ)-1 by omega]
  exact sub_nonneg.mp L

#print axioms forest_support_moment_le_leaf
#print axioms forest_leaf_moment_split

end HTTrees.ForestAnalytic
