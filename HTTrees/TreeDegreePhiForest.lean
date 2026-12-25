module

public import HTTrees.TreeDegreePhiCuts
public import HTTrees.TreeDegreeGeometric
public import HTTrees.ForestVertexMoments

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries
open scoped PowerSeries

variable {V : Type*} [DecidableEq V]

/-- At the off-vertex dyadic cut, the missing vertex's link appears after
one extra failure; the residual series appears at depth 2r−2. -/
theorem degree_phi_off_split (G : SimpleGraph V) (D : Finset V) (v : V)
    (r : ℕ) (hr : 0<r) (g : ℚ⟦X⟧) :
    phi r (2*r-1) (forestH G (D.erase v) (2*(r:ℤ)-1)*(X*g))=
      phi (r-1) (2*r-2) (vertexDifference G D v (2*(r:ℤ)-1)*g)+
      vertexMomentL G D v r ((1-X)*g) := by
  let J := forestH G (outsideClosed G D v) (2*(r:ℤ)-1)
  let H := forestH G (D.erase v) (2*(r:ℤ)-1)
  let E := vertexDifference G D v (2*(r:ℤ)-1)
  have he : H=E+J := by dsimp [E,vertexDifference,H,J]; ring
  change phi r (2*r-1) (H*(X*g))=_
  rw [show H*(X*g)=X*(H*g) by ring]
  have F := phi_X_mul (r-1) (2*r-2) (H*g)
  rw [show r-1+1=r by omega,show 2*r-2+1=2*r-1 by omega] at F
  rw [F,he,add_mul,phi_add,vertexMomentL_eq_phi G D v hr]
  rw [show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]
  change phi (r-1) (2*r-2) (E*g)+phi (r-1) (2*r-2) (J*g)=
    phi (r-1) (2*r-2) (E*g)+phi (r-1) (2*r-1) (((1-X)*g)*J)
  rw [show ((1-X)*g)*J=(1-X)*(J*g) by ring,← show 2*r-2+1=2*r-1 by omega,phi_pascal (by omega)]

theorem degree_phi_off_dyadic {G : SimpleGraph V} (hG : G.IsAcyclic) {D : Finset V}
    {v : V} (hv : v∈D) {r : ℕ} (hr : 62≤r) (hm : IsAdmissible G D (2*(r:ℤ))) :
    atomicQuotaMass (forestH G (D.erase v) (2*(r:ℤ)-1)) r (r-1) (91/256)≤
      (147/100)*(momentL G D r (X*X)-vertexMomentL G D v r (X*X)) := by
  let H := forestH G (D.erase v) (2*(r:ℤ)-1)
  let J := forestH G (outsideClosed G D v) (2*(r:ℤ)-1)
  let E := vertexDifference G D v (2*(r:ℤ)-1)
  change atomicQuotaMass H r (r-1) (91/256)≤_
  rw [single_dyadic_91 _ (by omega) (by omega),show r+(r-1)=2*r-1 by omega]
  change phi r (2*r-1) (forestH G (D.erase v) (2*(r:ℤ)-1)*(X*singleCutG))≤_
  rw [degree_phi_off_split _ _ _ _ (by omega)]
  have he : CoeffNN E := vertexDifference_coeffNN hG hv hm
  have hj : CoeffNN J := coeffNN_forestH hG (hm.outsideClosed hv)
  have A := degree_phi_cutG_mixture (K:=r-1) (B:=r-1) (by omega) (by omega) he
  rw [show r-1+(r-1)=2*r-2 by omega] at A
  have B := degree_phi_cutG_failure_mixture (K:=r-1) (B:=r) (by omega) (by omega) hj
  rw [show r-1+r=2*r-1 by omega] at B
  have T (f : ℚ⟦X⟧) : vertexMomentL G D v r f=phi (r-1) (2*r-1) (J*f) := by
    rw [vertexMomentL_eq_phi G D v (by omega),show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega,mul_comm f J]
  rw [← T,← T] at B
  have M := momentL_vertex_decompose (G:=G) hv (by omega : 0<r) (X : ℚ⟦X⟧)
  have M' : momentL G D r (X*X)=phi (r-1) (2*r-2) (E*X)+vertexMomentL G D v r X := by
    rw [M,mul_comm X]
  rw [M']
  have U : vertexMomentL G D v r momentX=vertexMomentL G D v r X-vertexMomentL G D v r (X*X) := by
    rw [T,T,T,← phi_sub,← mul_sub]
    congr 1
    rw [momentX]
    ring
  rw [U] at B
  change phi (r-1) (2*r-2) (E*singleCutG)+_≤_
  linarith only [A,B]

#print axioms degree_phi_off_split
#print axioms degree_phi_off_dyadic

end HTTrees.Exterior
