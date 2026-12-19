module

public import HTTrees.TreeJ2Measures
public import HTTrees.TreeJ2ExactAmbient

@[expose] public section

namespace HTTrees.Exterior

open ForestAnalytic PowerSeries ExactCover
open scoped PowerSeries

variable {V : Type*} [LinearOrder V]

theorem j2_link_dyadic (G : SimpleGraph V) (D : Finset V) (v : V)
    {r d i : ℕ} (hr : 62≤r) (dh : d≤12) (hi : i≤2^d) :
    let J := forestH G (outsideClosed G D v) (2*r-1:ℤ)
    let L := initialGridPoly d i
    let s := (i:ℚ)/2^d
    atomicQuotaMass J (r-2) r s=j2Measure G D v r 1 (X*L) ∧
    atomicQuotaMass J (r-1) (r-1) s=j2Measure G D v r 1 ((1-X)*L) := by
  let J := forestH G (outsideClosed G D v) (2*r-1:ℤ)
  let L := initialGridPoly d i
  let s := (i:ℚ)/2^d
  have E (f : ℚ⟦X⟧) : j2Measure G D v r 1 f=phi (r-1) (2*r-1) (f*J) := by
    rw [j2Measure_one G D v (by omega),vertexMomentL_eq_phi G D v (by omega),
      show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]
  change atomicQuotaMass J (r-2) r s=j2Measure G D v r 1 (X*L) ∧
    atomicQuotaMass J (r-1) (r-1) s=j2Measure G D v r 1 ((1-X)*L)
  constructor
  · rw [initial_grid_mass_eq_phi _ _ _ hi (by omega) (by omega),E,mul_assoc,mul_comm L J,
      show 2*r-1=r-2+r+1 by omega,show r-1=(r-2)+1 by omega,phi_X_mul]
  · rw [initial_grid_mass_eq_phi _ _ _ hi (by omega) (by omega),E,mul_assoc,mul_comm L J,
      show 2*r-1=r-1+(r-1)+1 by omega,phi_pascal (by omega)]

theorem j2_delete_one_dyadic (G : SimpleGraph V) (D : Finset V) (v : V)
    {r d i : ℕ} (hr : 62≤r) (dh : d≤12) (hi : i≤2^d) :
    let H := forestH G (D.erase v) (2*r-1:ℤ)
    let L := initialGridPoly d i
    let s := (i:ℚ)/2^d
    atomicQuotaMass H (r-1) (r-1) s =
      j2Measure G D v r 0 L + j2Measure G D v r 1 ((1-X)*L) := by
  let L := initialGridPoly d i
  let S := forestH G (D.erase v) (2*r-1:ℤ)
  let t := (i:ℚ)/2^d
  change atomicQuotaMass S (r-1) (r-1) t = _
  rw [initial_grid_mass_eq_phi _ _ _ hi (by omega) (by omega),j2Measure_zero G D v (by omega)]
  have C := (j2_link_dyadic G D v hr dh hi).2
  rw [initial_grid_mass_eq_phi _ _ _ hi (by omega) (by omega)] at C
  have E : S=vertexDifference G D v (2*r-1:ℤ)+forestH G (outsideClosed G D v) (2*r-1:ℤ) := by
    dsimp [S,vertexDifference]
    ring
  rw [← C,E,add_mul,phi_add,show r-1+(r-1)=2*r-2 by omega,mul_comm _ L]

theorem j2_delete_two_dyadic {G : SimpleGraph V} {D : Finset V} {v : V}
    (hv : v∈D) {r d i : ℕ} (hr : 62≤r) (dh : d≤12) (hi : i≤2^d) :
    let H := forestH G (D.erase v) (2*r-1:ℤ)
    let L := initialGridPoly d i
    let s := (i:ℚ)/2^d
    atomicQuotaMass H r (r-2) s =
      momentL G D r ((1-X)*L)-j2Measure G D v r 1 ((1-X)*L) := by
  let H := forestH G (D.erase v) (2*r-1:ℤ)
  let J := forestH G (outsideClosed G D v) (2*r-1:ℤ)
  let L := initialGridPoly d i
  change atomicQuotaMass H r (r-2) _=_
  rw [initial_grid_mass_eq_phi _ _ _ hi (by omega) (by omega),momentL_eq_phi,
    forestH_delete G D hv,forestH_above G (D.erase v) (2*r:ℤ),
    j2Measure_one G D v (by omega),vertexMomentL_eq_phi G D v (by omega),
    show ((2*r-1:ℕ):ℤ)=2*(r:ℤ)-1 by omega]
  change phi r (r+(r-2)) (H*L) =
    phi r (2*r) (((1-X)*L)*((1-X)*H+X*J))-phi (r-1) (2*r-1) (((1-X)*L)*J)
  have EX : phi r (2*r) (X*(((1-X)*L)*J)) = phi (r-1) (2*r-1) (((1-X)*L)*J) := by
    have E := phi_X_mul (r-1) (2*r-1) (((1-X)*L)*J)
    rwa [show r-1+1=r by omega,show 2*r-1+1=2*r by omega] at E
  have EQ : phi r (2*r) ((1-X)*((1-X)*(H*L))) = phi r (r+(r-2)) (H*L) := by
    rw [← show 2*r-1+1=2*r by omega,phi_pascal (by omega),
      ← show r+(r-2)+1=2*r-1 by omega,phi_pascal (by omega)]
  have XA : ((1-X)*L)*(X*J)=X*(((1-X)*L)*J) := by ring
  have QA : ((1-X)*L)*((1-X)*H)=(1-X)*((1-X)*(H*L)) := by ring
  rw [mul_add,phi_add,QA,XA,EX,EQ,add_sub_cancel_right]

theorem j2_branch_dyadic {G : SimpleGraph V} {D : Finset V} {v : V}
    (l : List V) (hl : l.Nodup) (hD : ∀ u∈l,u∈D.erase v)
    (hJ : D.erase v \ l.toFinset=outsideClosed G D v)
    {r d i : ℕ} (hr : 62≤r) (dh : d≤12) (hi : i≤2^d) :
    let L := initialGridPoly d i
    let s := (i:ℚ)/2^d
    ((branchDeletingDomains G (D.erase v) l).map (fun E =>
      atomicQuotaMass (forestH G E (2*r-1:ℤ)) (r-2) r s)).sum =
      j2Measure G D v r 0 L := by
  let S := branchDeletingDomains G (D.erase v) l
  let L := initialGridPoly d i
  let m := (2*r-1:ℤ)
  have E : vertexDifference G D v m=X*(S.map (fun E => forestH G E (m-1))).sum := by
    unfold vertexDifference
    rw [forestH_branch_split G _ _ l hl hD hJ m,add_sub_cancel_left]
  change _ = j2Measure G D v r 0 L
  rw [j2Measure_zero G D v (by omega)]
  change _ = phi (r-1) (2*r-2) (L*vertexDifference G D v m)
  rw [E,show L*(X*(S.map (fun E => forestH G E (m-1))).sum)=
    X*(L*(S.map (fun E => forestH G E (m-1))).sum) by ring,
    show r-1=r-2+1 by omega,show 2*r-2=(2*r-3)+1 by omega,phi_X_mul]
  change (S.map (fun E => atomicQuotaMass (forestH G E m) (r-2) r ((i:ℚ)/2^d))).sum =
    phi (r-2) (2*r-3) (L*(S.map (fun E => forestH G E (m-1))).sum)
  clear E
  clear_value S
  induction S with
  | nil => simp [phi]
  | cons E S ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,phi_add]
    rw [ih,initial_grid_mass_eq_phi _ _ _ hi (by omega) (by omega),forestH_above G E m,
      show ((1-X)*forestH G E (m-1))*L=(1-X)*(L*forestH G E (m-1)) by ring,
      show r-2+r=(2*r-3)+1 by omega,phi_pascal (by omega)]

#print axioms j2_link_dyadic
#print axioms j2_delete_one_dyadic
#print axioms j2_delete_two_dyadic
#print axioms j2_branch_dyadic

end HTTrees.Exterior
