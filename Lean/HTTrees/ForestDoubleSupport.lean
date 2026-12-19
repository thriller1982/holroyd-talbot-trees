module

public import HTTrees.ForestShiftedCoefficientCompare
public import HTTrees.ForestLeafLinkMoment

@[expose] public section

namespace HTTrees

variable {V R : Type*} [DecidableEq V] [CommRing R] {G : SimpleGraph V}

theorem outsideClosed_erase_commute (G : SimpleGraph V) (D : Finset V) (u v : V) :
    outsideClosed G (D.erase u) v=(outsideClosed G D v).erase u := by
  ext x
  simp only [mem_outsideClosed,Finset.mem_erase]
  tauto

theorem outsideClosed_twice_commute (G : SimpleGraph V) (D : Finset V) (u v : V) :
    outsideClosed G (outsideClosed G D u) v=outsideClosed G (outsideClosed G D v) u := by
  ext x
  simp only [mem_outsideClosed]
  tauto

theorem outsideClosed_erase_of_adj (G : SimpleGraph V) (D : Finset V) {u v : V} (h : G.Adj u v) :
    outsideClosed G (D.erase v) u=outsideClosed G D u := by
  rw [outsideClosed_erase_commute]
  exact Finset.erase_eq_of_notMem (fun hv => (mem_outsideClosed.mp hv).2.2 h)

theorem independenceSeries_two_supports {D : Finset V} {v u w : V}
    (hu : u∈D) (hw : w∈D) (hvu : G.Adj v u) (hvw : G.Adj v w)
    (huw : u≠w) (hno : ¬ G.Adj u w) (z : R) :
    independenceSeries G (D.erase v) z =
      independenceSeries G (((D.erase v).erase u).erase w) z+
      z*independenceSeries G (outsideClosed G D u) z+
      z*independenceSeries G (outsideClosed G D w) z-
      z^2*independenceSeries G (outsideClosed G (outsideClosed G D u) w) z := by
  have H1 := independenceSeries_delete G (D.erase v) (Finset.mem_erase.mpr ⟨hvu.ne.symm,hu⟩) z
  have H2 := independenceSeries_delete G ((D.erase v).erase u)
    (Finset.mem_erase.mpr ⟨huw.symm,Finset.mem_erase.mpr ⟨hvw.ne.symm,hw⟩⟩) z
  have Hj : u∈outsideClosed G D w := mem_outsideClosed.mpr ⟨hu,huw,fun h => hno h.symm⟩
  have H3 := independenceSeries_delete G (outsideClosed G D w) Hj z
  rw [outsideClosed_erase_of_adj G D hvu.symm] at H1
  rw [outsideClosed_erase_commute,outsideClosed_erase_of_adj G D hvw.symm] at H2
  rw [outsideClosed_twice_commute G D w u] at H3
  rw [H1,H2,H3]
  ring

end HTTrees

namespace HTTrees.ForestAnalytic

open PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

noncomputable def doubleLinkMoment (G : SimpleGraph V) (D : Finset V) (r : ℕ) (u w : V) : ℚ :=
  coeff r (toZ*(X^2*independenceSeries G (outsideClosed G (outsideClosed G D u) w) (X : ℚ⟦X⟧)))

theorem momentL_sub_vertex_eq {D : Finset V} {v : V} (hv : v∈D) (r : ℕ) :
    momentL G D r X-vertexMomentL G D v r 1 =
      coeff r (toZ*(independenceSeries G (D.erase v) (X : ℚ⟦X⟧)-
        independenceSeries G (outsideClosed G D v) X)) := by
  have E : (X : ℚ⟦X⟧)*toZ=X-toZ := by
    have H := toZ_cancel
    rw [add_mul,one_mul] at H
    linear_combination H
  have H : momentL G D r X=coeff r (independenceSeries G D (X : ℚ⟦X⟧)*toZ) := by
    change coeff r (_*momentSubst X)=_
    rw [momentSubst_X]
  rw [H,vertexMomentL,map_one,mul_one,independenceSeries_delete G D hv,
    add_mul,mul_assoc,mul_comm (independenceSeries G (outsideClosed G D v) X) toZ,
    ← mul_assoc,E,sub_mul,mul_sub,map_sub,map_add,map_sub]
  rw [mul_comm (independenceSeries G (D.erase v) X) toZ]
  ring

theorem double_support_loss_le {D : Finset V} {v u w : V}
    (hG : G.IsAcyclic) (hv : v∈D) (hu : u∈D) (hw : w∈D)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u≠w) (hno : ¬ G.Adj u w)
    {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G D (2*r)) :
    vertexMomentL G D u r X+vertexMomentL G D w r X-doubleLinkMoment G D r u w ≤
      momentL G D r X-vertexMomentL G D v r 1 := by
  let J := outsideClosed G D v
  let R := ((D.erase v).erase u).erase w
  have Hs : J⊆R := by
    intro x hx
    obtain ⟨hD,hv,hna⟩ := mem_outsideClosed.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => hna (h.symm ▸ hvw),
      Finset.mem_erase.mpr ⟨fun h => hna (h.symm ▸ hvu),Finset.mem_erase.mpr ⟨hv,hD⟩⟩⟩
  have HJ : IsAdmissible G J (2*r-3) := by
    simpa only [show (2*(r : ℤ)-1)-1-1=2*r-3 by ring] using (hm.outsideClosed hv).lower.lower
  have HR : IsAdmissible G R (2*r-3) := by
    simpa only [show (2*(r : ℤ)-1)-1-1=2*r-3 by ring] using ((hm.erase v).erase u).erase w
  have Hm : (((2*r-3 : ℕ) : ℤ))=(2*r-3 : ℤ) := by omega
  have Hp := forest_coeff_geom_pow_compare hG Hs (k:=r-1) (m:=2*r-3) (s:=1)
    (by omega) (by rwa [Hm]) (by rwa [Hm])
  simp only [pow_one] at Hp
  rw [momentL_sub_vertex_eq hv,independenceSeries_two_supports hu hw hvu hvw huw hno,
    vertexMomentL,vertexMomentL,momentSubst_X,doubleLinkMoment]
  have HE (a b c d e : ℚ⟦X⟧) : toZ*(a+b+c-d-e)=
      (X*(a*geom (-1)))-(X*(e*geom (-1)))+(b*toZ+c*toZ-toZ*d) := by rw [toZ]; ring
  rw [HE,map_add,map_sub,← show r-1+1=r by omega,coeff_succ_X_mul,coeff_succ_X_mul,
    map_sub,map_add]
  rw [show r-1+1=r by omega]
  exact le_add_of_nonneg_left (sub_nonneg.mpr Hp)

theorem double_link_moment_le_half {D : Finset V} {u w : V}
    (hG : G.IsAcyclic) (hu : u∈D) (hw : w∈D) (huw : w≠u) (hno : ¬ G.Adj u w)
    {r : ℕ} (hr : 3≤r) (hm : IsAdmissible G D (2*r)) :
    2*doubleLinkMoment G D r u w≤vertexMomentL G D u r X := by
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
  let S := forestH G J (2*r-1 : ℤ)
  have hS : CoeffNN S := coeffNN_forestH hG hJ
  have Hhalf := phi_mix_X_le_half (k:=r-2) (B:=r) hS (by omega) (by omega)
  rw [show r-2+r=2*r-2 by omega] at Hhalf
  have hsN : (((2*r-1 : ℕ) : ℤ))=(2*r-1 : ℤ) := by omega
  have Hleft : coeff (r-2) (Z*toZ*geom (-1))=phi (r-2) (2*r-2) (X*S) := by
    rw [← momentSubst_one_sub_X,← momentSubst_X,mul_assoc,← map_mul,
      ← forest_phi_actual_coeff G J (hKM:=show r-2≤2*r-1 by omega),hsN,
      show forestH G J (2*r-1)*(X*(1-X))=(1-X)*(X*S) by change S*(X*(1-X))=_; ring,
      ← show 2*r-2+1=2*r-1 by omega,phi_pascal (by omega : r-2≤2*r-2)]
  have Hright : vertexMomentL G D u r X=phi (r-2) (2*r-2) S := by
    rw [vertexMomentL,momentSubst_X,toZ]
    change coeff r (X*Z*(X*geom (-1)))=_
    rw [show X*Z*(X*geom (-1))=X*(X*(Z*geom (-1))) by ring,
      ← show r-2+1+1=r by omega,coeff_succ_X_mul,coeff_succ_X_mul,
      ← momentSubst_one_sub_X,← forest_phi_actual_coeff G J (hKM:=show r-2≤2*r-1 by omega),
      hsN,show forestH G J (2*r-1)*(1-X)=(1-X)*S by change S*(1-X)=_; ring,
      ← show 2*r-2+1=2*r-1 by omega,phi_pascal (by omega : r-2≤2*r-2)]
    rw [show r-2+1+1-2=r-2 by omega,show 2*(r-2+1+1)-2=2*r-2 by omega]
  rw [Hleft] at Hbound
  rw [Hright]
  linarith only [Hhalf,Hbound]

#print axioms double_support_loss_le
#print axioms double_link_moment_le_half

end HTTrees.ForestAnalytic
