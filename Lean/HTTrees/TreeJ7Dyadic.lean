module

public import HTTrees.TreeJ7GroupMixture
public import HTTrees.TreeJ7Normalization
public import HTTrees.TreeJ2Dyadic
public import HTTrees.ForestShiftedCoefficientCompare

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 PowerSeries
open scoped BigOperators PowerSeries

variable {V : Type*} [LinearOrder V]

/-- Pull two leading powers of t or q through the common quota
functional. This includes each link capacity at a J7 cut. -/
theorem j7_phi_prefix_shift (P L : ℚ⟦X⟧) (p q a b : ℕ) :
    phi (p+a) ((p+q)+(a+b)) (X^a*(1-X)^b*L*P) = phi p (p+q) (P*L) := by
  rw [show (p+q)+(a+b)=((p+q)+b)+a by omega,
    show X^a*(1-X)^b*L*P=X^a*((1-X)^b*(P*L)) by ring,
    phi_X_pow_mul,phi_qpow_cancel _ _ _ (by omega)]

theorem j7_link_measure (G : SimpleGraph V) (D : Finset V) (v : V) {r : ℕ} (hr : 0<r)
    (R f : ℚ⟦X⟧) :
    j7Measure G D v r R 1 f=phi (r-1) (2*r-1) (f*(forestH G (outsideClosed G D v) (2*r-1:ℤ)-R)) := by
  rw [mul_sub,phi_sub]
  simp only [j7Measure,show (1:Fin 2)≠0 by decide,ite_false,j2Measure_one G D v hr]
  rw [vertexMomentL_eq_phi G D v hr,show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]

/-- The factor form of all J7 link-side dyadic capacities. -/
theorem j7_link_capacity (G : SimpleGraph V) (D : Finset V) (v : V)
    {r p q a b d i : ℕ} (hr : 62≤r) (dh : d≤12) (hi : i≤2^d)
    (hpq : p+q=2*r-3) (ha : p+a=r-1) (hb : a+b=2) (R : ℚ⟦X⟧) :
    atomicQuotaMass (forestH G (outsideClosed G D v) (2*r-1:ℤ)-R) p q ((i:ℚ)/2^d) =
      j7Measure G D v r R 1 (X^a*(1-X)^b*initialGridPoly d i) := by
  rw [initial_grid_mass_eq_phi _ _ _ hi (by omega) (by omega),j7_link_measure G D v (by omega)]
  have E := j7_phi_prefix_shift (forestH G (outsideClosed G D v) (2*r-1:ℤ)-R)
    (initialGridPoly d i) p q a b
  rw [ha,show p+q+(a+b)=2*r-1 by omega] at E
  exact E.symm

/-- Deletion capacity is the sum of the two corrected group measures,
with one additional failure in group one. The correction Q can be zero. -/
theorem j7_delete_measure (G : SimpleGraph V) (D : Finset V) (v : V) {r : ℕ} (hr : 2≤r)
    (Q : ℤ⟦X⟧) (f : ℚ⟦X⟧) :
    let R := dimensionNormalize (2*r-1) Q
    let H := forestH G (D.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q)
    j7Measure G D v r R 0 f+j7Measure G D v r R 1 ((1-X)*f)=
      phi (r-1) (2*r-2) (f*H) := by
  let R := dimensionNormalize (2*r-1) Q
  let T := dimensionNormalize (2*r-2) Q
  let H := forestH G (D.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q)
  have E : R=(1-X)*T := by
    change dimensionNormalize (2*r-1) Q=_
    rw [show 2*r-1=(2*r-2)+1 by omega,dimensionNormalize_more_depth,pow_one]
  have F : dimensionNormalize (2*r-1) (X*Q)=X*T := by
    rw [show 2*r-1=(2*r-2)+1 by omega,dimensionNormalize_X_mul]
  have cancel (W : ℚ⟦X⟧) :
      phi (r-1) (2*r-1) ((1-X)*W)=phi (r-1) (2*r-2) W := by
    rw [show 2*r-1=2*r-2+1 by omega,phi_pascal (by omega)]
  have E1 (W : ℚ⟦X⟧) : phi (r-1) (2*r-1) (((1-X)*f)*W)=phi (r-1) (2*r-2) (f*W) := by
    rw [mul_assoc,cancel]
  have E2 : phi (r-1) (2*r-1) (f*R)=phi (r-1) (2*r-2) (f*T) := by
    rw [E,mul_left_comm,cancel]
  change j7Measure G D v r R 0 f+j7Measure G D v r R 1 ((1-X)*f)=_
  rw [j7_link_measure G D v (by omega),E1,mul_sub,phi_sub]
  simp only [j7Measure,ite_true,E2]
  rw [E]
  -- Express all of the functionals at the smaller failure quota.
  simp only [F,mul_add,phi_add]
  have M : f*((1-X)*T)=f*T-f*(X*T) := by ring
  rw [M,phi_sub]
  rw [j2Measure_zero G D v (by omega),vertexDifference,mul_sub,phi_sub]
  ring

/-- The deletion-side capacities with nonnegative t and q powers.
The only remaining case is the full-rank deletion bracket, which uses
the existing Laurent/full-cut correction. -/
theorem j7_delete_capacity (G : SimpleGraph V) (D : Finset V) (v : V)
    {r p q a b d i : ℕ} (hr : 62≤r) (dh : d≤12) (hi : i≤2^d)
    (hpq : p+q=2*r-3) (ha : p+a=r-1) (hb : a+b=1) (Q : ℤ⟦X⟧) :
    let R := dimensionNormalize (2*r-1) Q
    let H := forestH G (D.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q)
    let f := X^a*(1-X)^b*initialGridPoly d i
    atomicQuotaMass H p q ((i:ℚ)/2^d)=j7Measure G D v r R 0 f+j7Measure G D v r R 1 ((1-X)*f) := by
  let R := dimensionNormalize (2*r-1) Q
  let H := forestH G (D.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q)
  let f := X^a*(1-X)^b*initialGridPoly d i
  change atomicQuotaMass H p q ((i:ℚ)/2^d)=_
  rw [initial_grid_mass_eq_phi _ _ _ hi (by omega) (by omega)]
  have E := j7_delete_measure G D v (by omega : 2≤r) Q f
  change _=phi (r-1) (2*r-2) (f*H) at E
  rw [E]
  have F := j7_phi_prefix_shift H (initialGridPoly d i) p q a b
  rw [ha,show p+q+(a+b)=2*r-2 by omega] at F
  exact F.symm

#print axioms j7_delete_capacity

#print axioms j7_link_capacity
#print axioms j7_delete_measure

end HTTrees.Exterior
