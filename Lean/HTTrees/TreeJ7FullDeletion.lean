module

public import HTTrees.TreeJ7Dyadic

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic Section8 PowerSeries
open scoped BigOperators PowerSeries

variable {V : Type*} [LinearOrder V]

/-- At the full-rank deletion section, avoid explicit Laurent
coefficients: the t⁻¹ factor cancels against the initial global t. -/
theorem j7_full_deletion_phi {G : SimpleGraph V} {D : Finset V} {v : V}
    (hv : v∈D) {r : ℕ} (hr : 62≤r) (Q : ℤ⟦X⟧) (f : ℚ⟦X⟧) :
    let R := dimensionNormalize (2*r-1) Q
    let H := forestH G (D.erase v) (2*r-1:ℤ)+dimensionNormalize (2*r-1) (X*Q)
    phi r (2*r-3) (H*f)=momentL G D r ((1-X)^2*f)-
      j7Measure G D v r R 1 ((1-X)^2*f) := by
  let R := dimensionNormalize (2*r-1) Q
  let T := dimensionNormalize (2*r-2) Q
  let H := forestH G (D.erase v) (2*r-1:ℤ)
  let J := forestH G (outsideClosed G D v) (2*r-1:ℤ)
  let g := (1-X)^2*f
  have E : R=(1-X)*T := by
    change dimensionNormalize (2*r-1) Q=_
    rw [show 2*r-1=2*r-2+1 by omega,dimensionNormalize_more_depth,pow_one]
  have F : dimensionNormalize (2*r-1) (X*Q)=X*T := by
    rw [show 2*r-1=2*r-2+1 by omega,dimensionNormalize_X_mul]
  change phi r (2*r-3) ((H+dimensionNormalize (2*r-1) (X*Q))*f)=
    momentL G D r g-j7Measure G D v r R 1 g
  rw [F,add_mul,phi_add,j7_link_measure G D v (by omega),mul_sub,phi_sub,momentL_eq_phi,
    forestH_delete G D hv,forestH_above G (D.erase v) (2*r:ℤ)]
  change _=phi r (2*r) (g*((1-X)*H+X*J))-
    (phi (r-1) (2*r-1) (g*J)-phi (r-1) (2*r-1) (g*R))
  have Jx : phi r (2*r) (g*(X*J))=phi (r-1) (2*r-1) (g*J) := by
    have H := phi_X_mul (r-1) (2*r-1) (g*J)
    rw [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at H
    simpa only [mul_left_comm g X] using H
  have Hq : phi r (2*r) (g*((1-X)*H))=phi r (2*r-3) (H*f) := by
    have hg : g*((1-X)*H)=(1-X)^3*(H*f) := by dsimp [g]; ring
    have C := phi_qpow_cancel r (2*r-3) 3 (by omega) (H*f)
    rw [show 2*r-3+3=2*r by omega] at C
    rw [hg]
    exact C
  have Tx : phi r (2*r-3) ((X*T)*f)=phi (r-1) (2*r-4) (T*f) := by
    have C := phi_X_mul (r-1) (2*r-4) (T*f)
    rw [show r-1+1=r by omega,show 2*r-4+1=2*r-3 by omega] at C
    rw [mul_assoc]
    exact C
  have Tq : phi (r-1) (2*r-1) (g*R)=phi (r-1) (2*r-4) (T*f) := by
    have hq : g*R=(1-X)^3*(T*f) := by rw [E]; dsimp [g]; ring
    have C := phi_qpow_cancel (r-1) (2*r-4) 3 (by omega) (T*f)
    rw [show 2*r-4+3=2*r-1 by omega] at C
    rw [hq]
    exact C
  rw [mul_add,phi_add,Jx,Hq,Tx,Tq]
  ring

/-- The full-tree bicycle ambient controlling the new image has
dyadic weight t under the normalized moment functional. -/
theorem j7_new_image_capacity (G : SimpleGraph V) (D : Finset V)
    {r d i : ℕ} (hr : 62≤r) (dh : d≤12) (hi : i≤2^d) :
    atomicQuotaMass (forestH G D (2*r-1:ℤ)) (r-2) (r-1) ((i:ℚ)/2^d) =
      momentL G D r (X^2*initialGridPoly d i) := by
  let L := initialGridPoly d i
  let H := forestH G D (2*r-1:ℤ)
  rw [initial_grid_mass_eq_phi _ _ _ hi (by omega) (by omega),momentL_eq_phi,forestH_above G D (2*r:ℤ)]
  change phi (r-2) (r-2+(r-1)) (H*L)=phi r (2*r) (X^2*L*((1-X)*H))
  rw [show (X^2*L*((1-X)*H))=X^2*((1-X)*(H*L)) by ring]
  have C := phi_X_pow_mul (r-2) (2*r-2) 2 ((1-X)*(H*L))
  rw [show r-2+2=r by omega,show 2*r-2+2=2*r by omega] at C
  rw [C,show 2*r-2=(r-2+(r-1))+1 by omega,phi_pascal (by omega)]

#print axioms j7_new_image_capacity

#print axioms j7_full_deletion_phi

end HTTrees.Exterior
