module

public import HTTrees.ForestDoubleSupport
public import HTTrees.TreeBranchMomentBounds

@[expose] public section

namespace HTTrees.ForestAnalytic

open PowerSeries ExactCover Exterior
open scoped PowerSeries

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem double_link_moment_le_second {D : Finset V} {u w : V}
    (hG : G.IsAcyclic) (hu : u∈D) (hw : w∈D) (huw : w≠u) (hno : ¬ G.Adj u w)
    {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G D (2*r)) :
    doubleLinkMoment G D r u w≤vertexMomentL G D u r (X*X) := by
  let J := outsideClosed G D u
  let R := outsideClosed G J w
  have hwJ : w∈J := mem_outsideClosed.mpr ⟨hw,huw,hno⟩
  have hs : R⊆J.erase w := fun x hx =>
    Finset.mem_erase.mpr ⟨(mem_outsideClosed.mp hx).2.1,(mem_outsideClosed.mp hx).1⟩
  have hJ : IsAdmissible G J (2*r-1) := hm.outsideClosed hu
  have HH : (((2*r-2 : ℕ) : ℤ))=(2*r-1-1 : ℤ) := by omega
  have Hp := forest_coeff_geom_pow_compare hG hs (k:=r-3) (m:=2*r-2) (s:=2)
    (by omega) (by rw [HH]; exact hJ.erase w) (by rw [HH]; exact hJ.outsideClosed hwJ)
  let Z := independenceSeries G J (X : ℚ⟦X⟧)
  let ZR := independenceSeries G R (X : ℚ⟦X⟧)
  have he : Z*(geom (-1)) - ZR =
      (independenceSeries G (J.erase w) X-ZR)*geom (-1) := by
    have E := independenceSeries_delete G J hwJ (X : ℚ⟦X⟧)
    have E' := one_add_X_mul_geom_neg
    rw [add_mul,one_mul] at E'
    change independenceSeries G J X=independenceSeries G (J.erase w) X+X*ZR at E
    rw [show Z=independenceSeries G J X from rfl, E]
    linear_combination ZR*E'
  have Hbound : doubleLinkMoment G D r u w≤coeff (r-2) (Z*toZ*geom (-1)) := by
    have E : doubleLinkMoment G D r u w=coeff (r-2) (ZR*toZ) := by
      unfold doubleLinkMoment
      rw [show toZ*(X^2*independenceSeries G (outsideClosed G (outsideClosed G D u) w) X)=
        X*(X*(ZR*toZ)) by change toZ*(X^2*ZR)=_; ring,
        ← show r-2+1+1=r by omega,coeff_succ_X_mul,coeff_succ_X_mul]
      rw [show r-2+1+1-2=r-2 by omega]
    rw [E,← sub_nonneg]
    rw [← map_sub,show Z*toZ*geom (-1)-ZR*toZ = (Z*geom (-1)-ZR)*toZ by ring,
      he,toZ,show (independenceSeries G (J.erase w) X-ZR)*geom (-1)*(X*geom (-1))=
        X*((independenceSeries G (J.erase w) X-ZR)*(geom (-1))^2) by ring,
      ← show r-3+1=r-2 by omega,coeff_succ_X_mul,sub_mul,map_sub]
    exact sub_nonneg.mpr Hp
  have Hres : vertexMomentL G D u r (X*X)=coeff (r-2) (Z*toZ*geom (-1)) := by
    rw [vertexMomentL,map_mul momentSubst,momentSubst_X]
    change coeff r (X*Z*(toZ*toZ)) = _
    rw [show X*Z*(toZ*toZ)=X*(X*(Z*toZ*geom (-1))) by rw [toZ]; ring,
      ← show r-2+1+1=r by omega,coeff_succ_X_mul,coeff_succ_X_mul,
      show r-2+1+1-2=r-2 by omega]
  exact Hbound.trans_eq Hres.symm

theorem tree_two_neighbor_moment_budget [Fintype V] {v u w : V}
    (hG : G.IsTree) (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u≠w)
    {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G Finset.univ (2*r)) :
    vertexMomentL G Finset.univ u r X+vertexMomentL G Finset.univ w r X-
      min (vertexMomentL G Finset.univ u r (X*X)) (vertexMomentL G Finset.univ w r (X*X)) ≤
      momentL G Finset.univ r X-vertexMomentL G Finset.univ v r 1 := by
  have hno : ¬ G.Adj u w := by
    intro haw
    rcases hG.dist_eq_dist_add_one_of_adj v haw with E|E
    · simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hvu,SimpleGraph.dist_eq_one_iff_adj.mpr hvw] using E
    · simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hvu,SimpleGraph.dist_eq_one_iff_adj.mpr hvw] using E
  have U := double_support_loss_le hG.isAcyclic (Finset.mem_univ v) (Finset.mem_univ u) (Finset.mem_univ w)
    hvu hvw huw hno hr hm
  have L := double_link_moment_le_second hG.isAcyclic (Finset.mem_univ u) (Finset.mem_univ w) huw.symm hno hr hm
  have R := double_link_moment_le_second hG.isAcyclic (Finset.mem_univ w) (Finset.mem_univ u) huw
    (fun h => hno h.symm) hr hm
  rw [doubleLinkMoment,outsideClosed_twice_commute] at R
  change doubleLinkMoment G Finset.univ r u w ≤ _ at R
  exact (sub_le_sub_left (le_min L R) _).trans U

#print axioms double_link_moment_le_second
#print axioms tree_two_neighbor_moment_budget

end HTTrees.ForestAnalytic
